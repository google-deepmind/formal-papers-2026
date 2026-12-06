module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Analysis.HarmonicIdempotentConcentration.BohrRegularity
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.Bohr
import PaperLib.Combinatorics.Additive.BohrAlmostPeriodicity
import PaperLib.Combinatorics.Additive.GeneralizedProgression.BohrProgression
import PaperLib.Combinatorics.Additive.GeneralizedProgression.RuzsaModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Polynomial Bogolyubov-Ruzsa and `2`-Proper Centered GAP Extraction

This module formalizes Step 2 of the critical-point `(1 / 3, 1 / 3)` heavy-line rigidity proof
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and
zero megatheorems:

* `Papers.rank2_umans_wang_refutation.exists_bohrSet_subset_two_sub_two_zmod`: Sanders-type
  quasi-polynomial Bogolyubov-Ruzsa theorem on `ZMod N`, obtained directly from PaperLib's
  `ZMod.exists_regular_bohrSet_threeSetConv_sub_le` applied to
  `(B, V₁, S, U) = (univ, A, A + A, A)`.
* `Papers.rank2_umans_wang_refutation.exists_kProper_centeredProgression_covering_torsionFree`:
  for any nonempty finite subset `U'` of a torsion-free abelian group `G` with small doubling
  `|U' + U'| ≤ K₁ * |U'|`, combines Plunnecke-Ruzsa, Ruzsa's modeling lemma (`s = 6`),
  `exists_bohrSet_subset_two_sub_two_zmod`, PaperLib's `4`-proper Bohr-to-GAP extraction
  (`AddChar.exists_kProper_centeredProgression_subset_bohrFinset`), Ruzsa covering, Freiman
  lifting, and zero-length coordinate pruning to cover a dense subset `U₁ ⊆ U'` (`|U'| ≤ 6 * |U₁|`)
  by `exp(10 ^ 24 * (log (72 * K₁ ^ 12)) ^ 8)` translates of a `2`-proper centered progression `Q`
  in `G` with all side lengths `≥ 1`, dimension `O((log (72 * K₁ ^ 12)) ^ 4)`, and
  `(Q.dilate 2).toFinset ⊆ (U₁ + U₁) - (U₁ + U₁)`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open Finset
open scoped BigOperators Pointwise

/-! ### 1. Quasi-Polynomial Bogolyubov-Ruzsa on `ZMod N` -/

private theorem threeSetConv_univ_add_self_zero {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : A.Nonempty) :
    ZMod.threeSetConv (ZMod.bohrSet N ∅ 1) A (A + A) A 0 = (A.card : ℝ) / (N : ℝ) := by
  have hB : ZMod.bohrSet N ∅ 1 = Finset.univ := ZMod.bohrSet_empty
  have hB_card : ((ZMod.bohrSet N ∅ 1).card : ℝ) = (N : ℝ) := by
    rw [hB, Finset.card_univ, ZMod.card]
  have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [ZMod.threeSetConv_apply, hB_card]
  have hinner : ∀ v₁ ∈ A,
      (∑ z ∈ A + A, if z - v₁ + 0 ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
    intro v₁ hv₁
    simp only [add_zero, Finset.sum_boole]
    congr 1
    refine Finset.card_bij' (fun z _ ↦ z - v₁) (fun u _ ↦ u + v₁) ?_ ?_ ?_ ?_
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · intro u hu
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_add.mpr ⟨u, hu, v₁, hv₁, rfl⟩, by rw [add_sub_cancel_right]; exact hu⟩
    · intro z _; exact sub_add_cancel z v₁
    · intro u _; exact add_sub_cancel_right u v₁
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [hA_ne]

/-- **Quasi-polynomial Bogolyubov-Ruzsa theorem on `ZMod N`**: for every nonempty `A ⊆ ZMod N`
of density `α = #A / N`, there exist a spectrum `Γ' ⊆ ZMod N` and radius `ρ' ∈ (0, 1]` with
`#Γ' ≤ 2 * 10 ^ 12 * (log (4 / α)) ^ 4`, `ρ' ≥ (1 / 2) * exp (-10 ^ 11 * (log (4 / α)) ^ 4)`,
and `ZMod.bohrSet N Γ' ρ' ⊆ (A + A) - (A + A)`. -/
theorem exists_bohrSet_subset_two_sub_two_zmod {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : A.Nonempty) :
    let α : ℝ := (A.card : ℝ) / (N : ℝ)
    ∃ (Γ' : Finset (ZMod N)) (ρ' : ℝ),
      0 < ρ' ∧ ρ' ≤ 1 ∧
      (Γ'.card : ℝ) ≤ 2 * 10 ^ 12 * (Real.log (4 / α)) ^ 4 ∧
      (1 / 2 : ℝ) * Real.exp (-10 ^ 11 * (Real.log (4 / α)) ^ 4) ≤ ρ' ∧
      ZMod.bohrSet N Γ' ρ' ⊆ (A + A) - (A + A) := by
  dsimp only
  set α : ℝ := (A.card : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hα0 : 0 < α := div_pos hA_pos hN_pos
  have hA_le_N : (A.card : ℝ) ≤ (N : ℝ) := by
    have : A.card ≤ Fintype.card (ZMod N) := Finset.card_le_univ A
    simpa only [ZMod.card] using (Nat.cast_le (α := ℝ)).mpr this
  have hα1 : α ≤ 1 := (div_le_one hN_pos).mpr hA_le_N
  have hB_card : ∀ r : ℝ, ((ZMod.bohrSet N ∅ r).card : ℝ) = (N : ℝ) := fun r ↦ by
    rw [ZMod.bohrSet_empty, Finset.card_univ, ZMod.card]
  have hreg₂ : ∀ κ : ℝ, 0 < κ → κ ≤ (1000 * (((∅ : Finset (ZMod N)).card : ℝ) + 1))⁻¹ →
      ((ZMod.bohrSet N ∅ ((1 / 2 : ℝ) * (1 + κ)) \
        ZMod.bohrSet N ∅ ((1 / 2 : ℝ) * (1 - κ))).card : ℝ) ≤
        600 * ((∅ : Finset (ZMod N)).card : ℝ) * κ * ((ZMod.bohrSet N ∅ (1 / 2)).card : ℝ) := by
    intro κ _ _
    simp [ZMod.bohrSet_empty]
  have hV₁_sub : A ⊆ ZMod.bohrSet N ∅ ((1 - 1 / 2) * 1) := by
    rw [ZMod.bohrSet_empty]; exact Finset.subset_univ A
  have hV₁_card : (α / 2) * ((ZMod.bohrSet N ∅ 1).card : ℝ) ≤ (A.card : ℝ) := by
    rw [hB_card 1]
    have hmul : α * (N : ℝ) = (A.card : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
    linarith
  have hS_card : ((A + A).card : ℝ) ≤ ((ZMod.bohrSet N ∅ 1).card : ℝ) := by
    rw [hB_card 1]
    have : (A + A).card ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
    simpa only [ZMod.card] using (Nat.cast_le (α := ℝ)).mpr this
  have hU_card : (A.card : ℝ) ≤ 2 * α * ((ZMod.bohrSet N ∅ 1).card : ℝ) := by
    rw [hB_card 1]
    have hmul : α * (N : ℝ) = (A.card : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
    linarith
  obtain ⟨Γ', ρ', _, hρ'_pos, hρ'_le1, _, hΓ'_card, hρ'_lo, hconv⟩ :=
    ZMod.exists_regular_bohrSet_threeSetConv_sub_le (q := N) (Γ := ∅)
      (ρ := 1) (ρ₁ := 1) (ρ₂ := 1 / 2) (κ₁ := 1 / 2) (α := α) (ρ_cap := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα0 hα1 (by norm_num)
      (by norm_num) hreg₂ hV₁_sub hV₁_card hS_card hU_card
  simp only [Finset.card_empty, Nat.cast_zero, zero_add, div_one] at hΓ'_card hρ'_lo
  have hL₀_nn : 0 ≤ Real.log (4 / α) :=
    Real.log_nonneg ((one_le_div hα0).mpr (by linarith))
  have hexp_le1 : Real.exp (-10 ^ 11 * (Real.log (4 / α)) ^ 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (Real.log (4 / α)) ^ 4 := pow_nonneg hL₀_nn 4
    linarith
  have hρ'_lo' : (1 / 2 : ℝ) * Real.exp (-10 ^ 11 * (Real.log (4 / α)) ^ 4) ≤ ρ' := by
    refine le_trans ?_ hρ'_lo
    exact le_min (by linarith) (by linarith)
  refine ⟨Γ', ρ', hρ'_pos, hρ'_le1, hΓ'_card, hρ'_lo', fun x hx ↦ ?_⟩
  have hx_approx := hconv x hx
  rw [threeSetConv_univ_add_self_zero hA] at hx_approx
  have hx_pos : 0 < ZMod.threeSetConv (ZMod.bohrSet N ∅ 1) A (A + A) A x := by
    have := (abs_le.mp hx_approx).1
    linarith
  rw [ZMod.threeSetConv_apply] at hx_pos
  have hsum_pos : 0 < ∑ v₁ ∈ A, ∑ z ∈ A + A, if z - v₁ + x ∈ A then (1 : ℝ) else 0 := by
    by_contra hle
    push Not at hle
    have hfac : 0 ≤ (A.card : ℝ)⁻¹ * ((ZMod.bohrSet N ∅ 1).card : ℝ)⁻¹ := by positivity
    have := mul_nonpos_of_nonneg_of_nonpos hfac hle
    linarith
  obtain ⟨v₁, hv₁, hinner_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  obtain ⟨z, hz, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hinner_ne
  have hmemA : z - v₁ + x ∈ A := by
    by_contra hnot
    simp [hnot] at hterm_ne
  refine Finset.mem_sub.mpr ⟨(z - v₁ + x) + v₁, Finset.mem_add.mpr ⟨_, hmemA, v₁, hv₁, rfl⟩,
    z, hz, ?_⟩
  abel

/-! ### 2. `ZMod.bohrSet` to `AddChar.bohrFinset` Conversion -/

private noncomputable def zmodStdChar (N : ℕ) [NeZero N] (r : ZMod N) : AddChar (ZMod N) ℂ where
  toFun x := ZMod.stdAddChar (r * x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [mul_add, ZMod.stdAddChar.map_add_eq_mul]

private theorem bohrFinset_image_zmodStdChar {N : ℕ} [NeZero N]
    (Γ : Finset (ZMod N)) (ρ : ℝ) :
    AddChar.bohrFinset (Γ.image (zmodStdChar N)) ρ = ZMod.bohrSet N Γ ρ := by
  classical
  ext x
  simp only [AddChar.mem_bohrFinset_iff, Finset.mem_image, ZMod.mem_bohrSet]
  constructor
  · intro h r hr
    exact h (zmodStdChar N r) ⟨r, hr, rfl⟩
  · rintro h _ ⟨r, hr, rfl⟩
    exact h r hr

/-! ### 3. Freiman `6`-Isomorphism Lifting and Zero-Length Pruning -/

private theorem freimanIso6_eq6 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {U₁ : Finset G} {A : Finset H} {φ : G → H}
    (hiso : IsAddFreimanIso 6 (U₁ : Set G) (A : Set H) φ)
    {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : G}
    (ha₁ : a₁ ∈ U₁) (ha₂ : a₂ ∈ U₁) (ha₃ : a₃ ∈ U₁)
    (ha₄ : a₄ ∈ U₁) (ha₅ : a₅ ∈ U₁) (ha₆ : a₆ ∈ U₁)
    (hb₁ : b₁ ∈ U₁) (hb₂ : b₂ ∈ U₁) (hb₃ : b₃ ∈ U₁)
    (hb₄ : b₄ ∈ U₁) (hb₅ : b₅ ∈ U₁) (hb₆ : b₆ ∈ U₁) :
    φ a₁ + φ a₂ + φ a₃ + φ a₄ + φ a₅ + φ a₆ =
      φ b₁ + φ b₂ + φ b₃ + φ b₄ + φ b₅ + φ b₆ ↔
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ = b₁ + b₂ + b₃ + b₄ + b₅ + b₆ := by
  let s : Multiset G := Multiset.ofList [a₁, a₂, a₃, a₄, a₅, a₆]
  let t : Multiset G := Multiset.ofList [b₁, b₂, b₃, b₄, b₅, b₆]
  have hs : ∀ ⦃x⦄, x ∈ s → x ∈ (U₁ : Set G) := fun x hx ↦ by
    simp only [s, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
  have ht : ∀ ⦃x⦄, x ∈ t → x ∈ (U₁ : Set G) := fun x hx ↦ by
    simp only [t, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
  have h := hiso.map_sum_eq_map_sum hs ht (by rfl : Multiset.card s = 6)
    (by rfl : Multiset.card t = 6)
  simpa only [s, t, Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, add_assoc] using h

private theorem freimanIso6_eq4 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {U₁ : Finset G} {A : Finset H} {φ : G → H}
    (hiso : IsAddFreimanIso 6 (U₁ : Set G) (A : Set H) φ)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : G}
    (ha₁ : a₁ ∈ U₁) (ha₂ : a₂ ∈ U₁) (ha₃ : a₃ ∈ U₁) (ha₄ : a₄ ∈ U₁)
    (hb₁ : b₁ ∈ U₁) (hb₂ : b₂ ∈ U₁) (hb₃ : b₃ ∈ U₁) (hb₄ : b₄ ∈ U₁) :
    φ a₁ + φ a₂ + φ a₃ + φ a₄ = φ b₁ + φ b₂ + φ b₃ + φ b₄ ↔
    a₁ + a₂ + a₃ + a₄ = b₁ + b₂ + b₃ + b₄ := by
  have h := freimanIso6_eq6 hiso ha₁ ha₂ ha₃ ha₄ ha₁ ha₁ hb₁ hb₂ hb₃ hb₄ ha₁ ha₁
  constructor
  · intro heq
    have h6 : φ a₁ + φ a₂ + φ a₃ + φ a₄ + φ a₁ + φ a₁ =
        φ b₁ + φ b₂ + φ b₃ + φ b₄ + φ a₁ + φ a₁ := by rw [heq]
    have h6' := h.mp h6
    exact add_right_cancel (add_right_cancel h6')
  · intro heq
    have h6 : a₁ + a₂ + a₃ + a₄ + a₁ + a₁ = b₁ + b₂ + b₃ + b₄ + a₁ + a₁ := by rw [heq]
    have h6' := h.mpr h6
    exact add_right_cancel (add_right_cancel h6')

private theorem freimanIso6_eq3 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {U₁ : Finset G} {A : Finset H} {φ : G → H}
    (hiso : IsAddFreimanIso 6 (U₁ : Set G) (A : Set H) φ)
    {a₁ a₂ a₃ b₁ b₂ b₃ : G}
    (ha₁ : a₁ ∈ U₁) (ha₂ : a₂ ∈ U₁) (ha₃ : a₃ ∈ U₁)
    (hb₁ : b₁ ∈ U₁) (hb₂ : b₂ ∈ U₁) (hb₃ : b₃ ∈ U₁) :
    φ a₁ + φ a₂ + φ a₃ = φ b₁ + φ b₂ + φ b₃ ↔
    a₁ + a₂ + a₃ = b₁ + b₂ + b₃ := by
  have h := freimanIso6_eq6 hiso ha₁ ha₂ ha₃ ha₁ ha₁ ha₁ hb₁ hb₂ hb₃ ha₁ ha₁ ha₁
  constructor
  · intro heq
    have h6 : φ a₁ + φ a₂ + φ a₃ + φ a₁ + φ a₁ + φ a₁ =
        φ b₁ + φ b₂ + φ b₃ + φ a₁ + φ a₁ + φ a₁ := by rw [heq]
    have h6' := h.mp h6
    exact add_right_cancel (add_right_cancel (add_right_cancel h6'))
  · intro heq
    have h6 : a₁ + a₂ + a₃ + a₁ + a₁ + a₁ = b₁ + b₂ + b₃ + a₁ + a₁ + a₁ := by rw [heq]
    have h6' := h.mpr h6
    exact add_right_cancel (add_right_cancel (add_right_cancel h6'))

private theorem dilate_eval_apply {G : Type*} [AddCommGroup G]
    (P : AddCommGroup.CenteredProgression G) (k : ℕ) (ℓ : Fin P.dim → ℤ) :
    (P.dilate k).eval ℓ = P.eval ℓ :=
  congrFun (P.dilate_eval k) ℓ

private theorem eval_mem_dilate_toFinset {G : Type*} [AddCommGroup G]
    {P : AddCommGroup.CenteredProgression G} {k : ℕ} {ℓ : Fin P.dim → ℤ}
    (hℓ : ∀ j, |ℓ j| ≤ ((k * P.length j : ℕ) : ℤ)) :
    P.eval ℓ ∈ (P.dilate k).toFinset := by
  rw [← dilate_eval_apply P k ℓ]
  exact AddCommGroup.CenteredProgression.eval_mem_toFinset (P := P.dilate k) hℓ

private theorem eval_pi_single_one {G : Type*} [AddCommGroup G]
    (P : AddCommGroup.CenteredProgression G) (j₀ : Fin P.dim) :
    P.eval (Pi.single j₀ (1 : ℤ)) = P.step j₀ := by
  rw [P.eval_def]
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  simp

private theorem lift_centeredProgression_of_freimanIso6
    {G : Type*} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    {U₁ : Finset G} {φ : G → ZMod N}
    (hU₁ : U₁.Nonempty)
    (hiso : IsAddFreimanIso 6 (U₁ : Set G) ((U₁.image φ : Finset (ZMod N)) : Set (ZMod N)) φ)
    (P : AddCommGroup.CenteredProgression (ZMod N))
    (hP_prop : P.IsKProper 4)
    (hP_sub : (P.dilate 4).toFinset ⊆
      ((U₁.image φ) + (U₁.image φ)) - ((U₁.image φ) + (U₁.image φ))) :
    ∃ Q₀ : AddCommGroup.CenteredProgression G,
      Q₀.dim = P.dim ∧
      Q₀.IsKProper 4 ∧
      (Q₀.dilate 4).toFinset ⊆ (U₁ + U₁) - (U₁ + U₁) ∧
      ∀ (u x : G), u ∈ U₁ → x ∈ U₁ →
        φ u - φ x ∈ (P.dilate 2).toFinset → u - x ∈ (Q₀.dilate 2).toFinset := by
  classical
  set A := U₁.image φ
  have hex_rep : ∀ y ∈ (A + A) - (A + A),
      ∃ u₁ ∈ U₁, ∃ u₂ ∈ U₁, ∃ u₃ ∈ U₁, ∃ u₄ ∈ U₁,
        φ u₁ + φ u₂ - (φ u₃ + φ u₄) = y := by
    intro y hy
    rcases Finset.mem_sub.mp hy with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    rcases Finset.mem_add.mp hs₁ with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rcases Finset.mem_add.mp hs₂ with ⟨a₃, ha₃, a₄, ha₄, rfl⟩
    rcases Finset.mem_image.mp ha₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨u₂, hu₂, rfl⟩
    rcases Finset.mem_image.mp ha₃ with ⟨u₃, hu₃, rfl⟩
    rcases Finset.mem_image.mp ha₄ with ⟨u₄, hu₄, rfl⟩
    exact ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, rfl⟩
  let ψ : ZMod N → G := fun y ↦
    if hy : y ∈ (A + A) - (A + A) then
      let h1 := hex_rep y hy
      let u₁ := h1.choose
      let h2 := h1.choose_spec.2
      let u₂ := h2.choose
      let h3 := h2.choose_spec.2
      let u₃ := h3.choose
      let h4 := h3.choose_spec.2
      let u₄ := h4.choose
      u₁ + u₂ - (u₃ + u₄)
    else 0
  have hψ_eq : ∀ {u₁ u₂ u₃ u₄ : G}, u₁ ∈ U₁ → u₂ ∈ U₁ → u₃ ∈ U₁ → u₄ ∈ U₁ →
      ψ (φ u₁ + φ u₂ - (φ u₃ + φ u₄)) = u₁ + u₂ - (u₃ + u₄) := by
    intro u₁ u₂ u₃ u₄ hu₁ hu₂ hu₃ hu₄
    have hmem : φ u₁ + φ u₂ - (φ u₃ + φ u₄) ∈ (A + A) - (A + A) :=
      Finset.mem_sub.mpr ⟨φ u₁ + φ u₂,
        Finset.mem_add.mpr ⟨_, Finset.mem_image_of_mem _ hu₁, _, Finset.mem_image_of_mem _ hu₂,
          rfl⟩,
        φ u₃ + φ u₄,
        Finset.mem_add.mpr ⟨_, Finset.mem_image_of_mem _ hu₃, _, Finset.mem_image_of_mem _ hu₄,
          rfl⟩, rfl⟩
    dsimp only [ψ]
    simp only [hmem, ↓reduceDIte]
    set h1 := hex_rep (φ u₁ + φ u₂ - (φ u₃ + φ u₄)) hmem
    set v₁ := h1.choose
    set hv₁ : v₁ ∈ U₁ := h1.choose_spec.1
    set h2 := h1.choose_spec.2
    set v₂ := h2.choose
    set hv₂ : v₂ ∈ U₁ := h2.choose_spec.1
    set h3 := h2.choose_spec.2
    set v₃ := h3.choose
    set hv₃ : v₃ ∈ U₁ := h3.choose_spec.1
    set h4 := h3.choose_spec.2
    set v₄ := h4.choose
    set hv₄ : v₄ ∈ U₁ := h4.choose_spec.1
    have hfeq : φ v₁ + φ v₂ - (φ v₃ + φ v₄) = φ u₁ + φ u₂ - (φ u₃ + φ u₄) := h4.choose_spec.2
    have hsum_mod : φ v₁ + φ v₂ + φ u₃ + φ u₄ = φ u₁ + φ u₂ + φ v₃ + φ v₄ := by
      have : (φ v₁ + φ v₂ - (φ v₃ + φ v₄)) + (φ v₃ + φ v₄) + (φ u₃ + φ u₄) =
          (φ u₁ + φ u₂ - (φ u₃ + φ u₄)) + (φ v₃ + φ v₄) + (φ u₃ + φ u₄) := by rw [hfeq]
      abel_nf at this ⊢; exact this
    have hsum_G := (freimanIso6_eq4 hiso hv₁ hv₂ hu₃ hu₄ hu₁ hu₂ hv₃ hv₄).mp hsum_mod
    have hgoal : (v₁ + v₂ - (v₃ + v₄)) + (v₃ + v₄ + (u₃ + u₄)) =
        (u₁ + u₂ - (u₃ + u₄)) + (v₃ + v₄ + (u₃ + u₄)) := by
      abel_nf at hsum_G ⊢; rw [hsum_G]
    exact add_right_cancel hgoal
  have hψ_mem : ∀ y ∈ (A + A) - (A + A), ψ y ∈ (U₁ + U₁) - (U₁ + U₁) := by
    intro y hy
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, rfl⟩ := hex_rep y hy
    rw [hψ_eq hu₁ hu₂ hu₃ hu₄]
    exact Finset.mem_sub.mpr ⟨u₁ + u₂, Finset.mem_add.mpr ⟨u₁, hu₁, u₂, hu₂, rfl⟩,
      u₃ + u₄, Finset.mem_add.mpr ⟨u₃, hu₃, u₄, hu₄, rfl⟩, rfl⟩
  have hψ_zero : ψ 0 = 0 := by
    obtain ⟨u₀, hu₀⟩ := hU₁
    have h0 : (0 : ZMod N) = φ u₀ + φ u₀ - (φ u₀ + φ u₀) := by abel
    rw [h0, hψ_eq hu₀ hu₀ hu₀ hu₀]; abel
  have hψ_neg : ∀ y ∈ (A + A) - (A + A), ψ (-y) = -ψ y := by
    intro y hy
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, rfl⟩ := hex_rep y hy
    have hneg : -(φ u₁ + φ u₂ - (φ u₃ + φ u₄)) = φ u₃ + φ u₄ - (φ u₁ + φ u₂) := by abel
    rw [hneg, hψ_eq hu₃ hu₄ hu₁ hu₂, hψ_eq hu₁ hu₂ hu₃ hu₄]; abel
  have hψ_add : ∀ y ∈ (A + A) - (A + A), ∀ z ∈ (A + A) - (A + A),
      y + z ∈ (A + A) - (A + A) → ψ (y + z) = ψ y + ψ z := by
    intro y hy z hz hyz
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, rfl⟩ := hex_rep y hy
    obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, rfl⟩ := hex_rep z hz
    obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, w₄, hw₄, hweq⟩ := hex_rep _ hyz
    rw [← hweq, hψ_eq hw₁ hw₂ hw₃ hw₄, hψ_eq hu₁ hu₂ hu₃ hu₄, hψ_eq hv₁ hv₂ hv₃ hv₄]
    have hsum_mod : φ w₁ + φ w₂ + φ u₃ + φ u₄ + φ v₃ + φ v₄ =
        φ u₁ + φ u₂ + φ v₁ + φ v₂ + φ w₃ + φ w₄ := by
      have : (φ w₁ + φ w₂ - (φ w₃ + φ w₄)) + (φ w₃ + φ w₄) + (φ u₃ + φ u₄) + (φ v₃ + φ v₄) =
          ((φ u₁ + φ u₂ - (φ u₃ + φ u₄)) + (φ v₁ + φ v₂ - (φ v₃ + φ v₄))) +
            (φ w₃ + φ w₄) + (φ u₃ + φ u₄) + (φ v₃ + φ v₄) := by rw [hweq]
      abel_nf at this ⊢; exact this
    have hsum_G :=
      (freimanIso6_eq6 hiso hw₁ hw₂ hu₃ hu₄ hv₃ hv₄ hu₁ hu₂ hv₁ hv₂ hw₃ hw₄).mp hsum_mod
    have hgoal : (w₁ + w₂ - (w₃ + w₄)) + (w₃ + w₄ + (u₃ + u₄) + (v₃ + v₄)) =
        (u₁ + u₂ - (u₃ + u₄) + (v₁ + v₂ - (v₃ + v₄))) + (w₃ + w₄ + (u₃ + u₄) + (v₃ + v₄)) := by
      abel_nf at hsum_G ⊢; rw [hsum_G]
    exact add_right_cancel hgoal
  have hψ_inj : Set.InjOn ψ (((A + A) - (A + A) : Finset (ZMod N)) : Set (ZMod N)) := by
    intro y hy z hz hψeq
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, rfl⟩ := hex_rep y (Finset.mem_coe.mp hy)
    obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, rfl⟩ := hex_rep z (Finset.mem_coe.mp hz)
    rw [hψ_eq hu₁ hu₂ hu₃ hu₄, hψ_eq hv₁ hv₂ hv₃ hv₄] at hψeq
    have hsum_G : u₁ + u₂ + v₃ + v₄ = v₁ + v₂ + u₃ + u₄ := by
      have : (u₁ + u₂ - (u₃ + u₄)) + (u₃ + u₄) + (v₃ + v₄) =
          (v₁ + v₂ - (v₃ + v₄)) + (u₃ + u₄) + (v₃ + v₄) := by rw [hψeq]
      abel_nf at this ⊢; exact this
    have hsum_mod := (freimanIso6_eq4 hiso hu₁ hu₂ hv₃ hv₄ hv₁ hv₂ hu₃ hu₄).mpr hsum_G
    have hgoal : (φ u₁ + φ u₂ - (φ u₃ + φ u₄)) + (φ u₃ + φ u₄ + (φ v₃ + φ v₄)) =
        (φ v₁ + φ v₂ - (φ v₃ + φ v₄)) + (φ u₃ + φ u₄ + (φ v₃ + φ v₄)) := by
      abel_nf at hsum_mod ⊢; rw [hsum_mod]
    exact add_right_cancel hgoal
  let Q₀ : AddCommGroup.CenteredProgression G :=
    ⟨P.dim, fun j ↦ if P.length j = 0 then 0 else ψ (P.step j), P.length⟩
  have hQ₀_eval : ∀ ℓ : Fin P.dim → ℤ, (∀ j, |ℓ j| ≤ ((4 * P.length j : ℕ) : ℤ)) →
      Q₀.eval ℓ = ψ (P.eval ℓ) := by
    intro ℓ hℓ
    suffices h : ∀ n : ℕ, ∀ m : Fin P.dim → ℤ,
        (∑ j : Fin P.dim, (m j).natAbs) = n →
        (∀ j, |m j| ≤ ((4 * P.length j : ℕ) : ℤ)) → Q₀.eval m = ψ (P.eval m) from
      h (∑ j : Fin P.dim, (ℓ j).natAbs) ℓ rfl hℓ
    intro n
    induction n with
    | zero =>
        intro m hsum _
        have hm0 : m = 0 := by
          ext j
          have := Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j)
          exact Int.natAbs_eq_zero.mp this
        subst hm0
        rw [Q₀.eval_zero, P.eval_zero, hψ_zero]
    | succ n ih =>
        intro m hsum hm
        have hex : ∃ j : Fin P.dim, m j ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ j : Fin P.dim, (m j).natAbs = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
          omega
        obtain ⟨j₀, hj₀⟩ := hex
        have hlen_pos : P.length j₀ ≠ 0 := by
          intro h0
          have := hm j₀
          rw [h0, mul_zero, Nat.cast_zero] at this
          have := abs_nonpos_iff.mp this
          exact hj₀ this
        have hstep_mem : P.step j₀ ∈ (A + A) - (A + A) := by
          apply hP_sub
          rw [AddCommGroup.CenteredProgression.mem_toFinset]
          refine ⟨Pi.single j₀ 1, fun j ↦ ?_, ?_⟩
          · by_cases hj : j = j₀
            · subst hj
              have hlen1 : 1 ≤ P.length j := Nat.pos_of_ne_zero hlen_pos
              simp only [Pi.single_eq_same, abs_one]
              exact_mod_cast (show 1 ≤ 4 * P.length j by omega)
            · simp [Pi.single_eq_of_ne hj]
          · exact (dilate_eval_apply P 4 (Pi.single j₀ 1)).trans (eval_pi_single_one P j₀)
        have hm_mem : P.eval m ∈ (A + A) - (A + A) := hP_sub (eval_mem_dilate_toFinset hm)
        by_cases hpos : 0 < m j₀
        · let m' : Fin P.dim → ℤ := m - Pi.single j₀ 1
          have hm'_bd : ∀ j, |m' j| ≤ ((4 * P.length j : ℕ) : ℤ) := fun j ↦ by
            have := hm j
            by_cases hj : j = j₀
            · subst hj
              simp only [m', Pi.sub_apply, Pi.single_eq_same]
              rw [abs_le] at this ⊢; omega
            · simp only [m', Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
              exact this
          have hm'_sum : ∑ j : Fin P.dim, (m' j).natAbs = n := by
            have h1 : (m' j₀).natAbs + 1 = (m j₀).natAbs := by
              simp only [m', Pi.sub_apply, Pi.single_eq_same]; omega
            have h2 : ∑ j : Fin P.dim, (m' j).natAbs + 1 = ∑ j : Fin P.dim, (m j).natAbs := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              have hrest : ∑ j ∈ Finset.univ.erase j₀, (m' j).natAbs =
                  ∑ j ∈ Finset.univ.erase j₀, (m j).natAbs :=
                Finset.sum_congr rfl fun j hj ↦ by
                  simp [m', Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
              rw [hrest]; omega
            omega
          have hm_eq : m = m' + Pi.single j₀ 1 := by ext j; simp [m']
          have hm'_mem : P.eval m' ∈ (A + A) - (A + A) := hP_sub (eval_mem_dilate_toFinset hm'_bd)
          have hP_split : P.eval m = P.eval m' + P.step j₀ := by
            rw [hm_eq, P.eval_add, eval_pi_single_one]
          have hQ_split : Q₀.eval m = Q₀.eval m' + ψ (P.step j₀) := by
            rw [hm_eq, Q₀.eval_add, eval_pi_single_one]
            simp [Q₀, hlen_pos]
          rw [hQ_split, ih m' hm'_sum hm'_bd, hP_split,
            hψ_add _ hm'_mem _ hstep_mem (hP_split ▸ hm_mem)]
        · have hneg : m j₀ < 0 := by omega
          let m' : Fin P.dim → ℤ := m + Pi.single j₀ 1
          have hm'_bd : ∀ j, |m' j| ≤ ((4 * P.length j : ℕ) : ℤ) := fun j ↦ by
            have := hm j
            by_cases hj : j = j₀
            · subst hj
              simp only [m', Pi.add_apply, Pi.single_eq_same]
              rw [abs_le] at this ⊢; omega
            · simp only [m', Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
              exact this
          have hm'_sum : ∑ j : Fin P.dim, (m' j).natAbs = n := by
            have h1 : (m' j₀).natAbs + 1 = (m j₀).natAbs := by
              simp only [m', Pi.add_apply, Pi.single_eq_same]; omega
            have h2 : ∑ j : Fin P.dim, (m' j).natAbs + 1 = ∑ j : Fin P.dim, (m j).natAbs := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              have hrest : ∑ j ∈ Finset.univ.erase j₀, (m' j).natAbs =
                  ∑ j ∈ Finset.univ.erase j₀, (m j).natAbs :=
                Finset.sum_congr rfl fun j hj ↦ by
                  simp [m', Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
              rw [hrest]; omega
            omega
          have hm_eq : m = m' - Pi.single j₀ 1 := by ext j; simp [m']
          have hm'_mem : P.eval m' ∈ (A + A) - (A + A) := hP_sub (eval_mem_dilate_toFinset hm'_bd)
          have hneg_step_mem : -P.step j₀ ∈ (A + A) - (A + A) := by
            obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, hst⟩ := hex_rep _ hstep_mem
            rw [← hst]
            have hneg_eq : -(φ u₁ + φ u₂ - (φ u₃ + φ u₄)) = φ u₃ + φ u₄ - (φ u₁ + φ u₂) := by abel
            rw [hneg_eq]
            exact Finset.mem_sub.mpr
              ⟨φ u₃ + φ u₄, Finset.mem_add.mpr
                ⟨_, Finset.mem_image_of_mem _ hu₃, _, Finset.mem_image_of_mem _ hu₄, rfl⟩,
               φ u₁ + φ u₂, Finset.mem_add.mpr
                ⟨_, Finset.mem_image_of_mem _ hu₁, _, Finset.mem_image_of_mem _ hu₂, rfl⟩, rfl⟩
          have hP_split : P.eval m = P.eval m' + (-P.step j₀) := by
            rw [hm_eq, P.eval_sub, sub_eq_add_neg, eval_pi_single_one]
          have hQ_split : Q₀.eval m = Q₀.eval m' + (-ψ (P.step j₀)) := by
            rw [hm_eq, Q₀.eval_sub, sub_eq_add_neg, eval_pi_single_one]
            simp [Q₀, hlen_pos]
          rw [hQ_split, ih m' hm'_sum hm'_bd, ← hψ_neg _ hstep_mem, hP_split,
            hψ_add _ hm'_mem _ hneg_step_mem (hP_split ▸ hm_mem)]
  refine ⟨Q₀, rfl, ?_, ?_, ?_⟩
  · rw [AddCommGroup.CenteredProgression.isKProper_def,
      AddCommGroup.CenteredProgression.isProper_def]
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    have h1 := AddCommGroup.CenteredProgression.mem_box.mp (Finset.mem_coe.mp hℓ₁)
    have h2 := AddCommGroup.CenteredProgression.mem_box.mp (Finset.mem_coe.mp hℓ₂)
    dsimp only [Q₀, AddCommGroup.CenteredProgression.dilate] at h1 h2
    change Fin P.dim → ℤ at ℓ₁ ℓ₂
    rw [dilate_eval_apply Q₀ 4 ℓ₁, dilate_eval_apply Q₀ 4 ℓ₂] at heq
    have heq' : ψ (P.eval ℓ₁) = ψ (P.eval ℓ₂) := by
      rw [← hQ₀_eval ℓ₁ h1, ← hQ₀_eval ℓ₂ h2]; exact heq
    have hm1 : P.eval ℓ₁ ∈ (A + A) - (A + A) := hP_sub (eval_mem_dilate_toFinset h1)
    have hm2 : P.eval ℓ₂ ∈ (A + A) - (A + A) := hP_sub (eval_mem_dilate_toFinset h2)
    have hPeq : P.eval ℓ₁ = P.eval ℓ₂ :=
      hψ_inj (Finset.mem_coe.mpr hm1) (Finset.mem_coe.mpr hm2) heq'
    rw [AddCommGroup.CenteredProgression.isKProper_def,
      AddCommGroup.CenteredProgression.isProper_def] at hP_prop
    exact hP_prop (Finset.mem_coe.mpr (AddCommGroup.CenteredProgression.mem_box.mpr h1))
      (Finset.mem_coe.mpr (AddCommGroup.CenteredProgression.mem_box.mpr h2))
      ((dilate_eval_apply P 4 ℓ₁).trans (hPeq.trans (dilate_eval_apply P 4 ℓ₂).symm))
  · intro g hg
    rcases AddCommGroup.CenteredProgression.mem_toFinset.mp hg with ⟨ℓ, hℓ, rfl⟩
    dsimp only [Q₀, AddCommGroup.CenteredProgression.dilate] at hℓ
    rw [dilate_eval_apply Q₀ 4 ℓ, hQ₀_eval ℓ hℓ]
    exact hψ_mem _ (hP_sub (eval_mem_dilate_toFinset hℓ))
  · intro u x hu hx hdiff
    rcases AddCommGroup.CenteredProgression.mem_toFinset.mp hdiff with ⟨ℓ, hℓ, heq⟩
    dsimp only [AddCommGroup.CenteredProgression.dilate] at hℓ
    rw [dilate_eval_apply P 2 ℓ] at heq
    have hℓ4 : ∀ j, |ℓ j| ≤ ((4 * P.length j : ℕ) : ℤ) := fun j ↦ by
      have := hℓ j; omega
    have hmem : P.eval ℓ ∈ (A + A) - (A + A) := hP_sub (eval_mem_dilate_toFinset hℓ4)
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, hrep⟩ := hex_rep _ hmem
    have hmod : φ u + φ u₃ + φ u₄ = φ x + φ u₁ + φ u₂ := by
      have h1 : φ u - φ x = φ u₁ + φ u₂ - (φ u₃ + φ u₄) := heq.symm.trans hrep.symm
      have h2 : (φ u - φ x) + φ x + (φ u₃ + φ u₄) =
          (φ u₁ + φ u₂ - (φ u₃ + φ u₄)) + φ x + (φ u₃ + φ u₄) := by rw [h1]
      abel_nf at h2 ⊢; exact h2
    have hG := (freimanIso6_eq3 hiso hu hu₃ hu₄ hx hu₁ hu₂).mp hmod
    have hux : u - x = Q₀.eval ℓ := by
      rw [hQ₀_eval ℓ hℓ4, ← hrep, hψ_eq hu₁ hu₂ hu₃ hu₄]
      have : (u - x) + (x + (u₃ + u₄)) = (u₁ + u₂ - (u₃ + u₄)) + (x + (u₃ + u₄)) := by
        abel_nf at hG ⊢; rw [hG]
      exact add_right_cancel this
    rw [hux]
    exact eval_mem_dilate_toFinset hℓ

private theorem prune_zero_lengths_centeredProgression {G : Type*} [AddCommGroup G]
    (Q : AddCommGroup.CenteredProgression G) (hQ : Q.IsKProper 2) :
    ∃ Q' : AddCommGroup.CenteredProgression G,
      Q'.dim ≤ Q.dim ∧
      (∀ j : Fin Q'.dim, 1 ≤ Q'.length j) ∧
      Q'.IsKProper 2 ∧
      Q'.toFinset = Q.toFinset ∧
      (Q'.dilate 2).toFinset = (Q.dilate 2).toFinset := by
  classical
  let I : Finset (Fin Q.dim) := Finset.univ.filter fun j ↦ 1 ≤ Q.length j
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let Q' : AddCommGroup.CenteredProgression G :=
    ⟨I.card, fun j ↦ Q.step (e j).1, fun j ↦ Q.length (e j).1⟩
  have hdim_le : Q'.dim ≤ Q.dim := by
    change I.card ≤ Q.dim
    have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin Q.dim)) fun j ↦ 1 ≤ Q.length j
    simpa only [Finset.card_univ, Fintype.card_fin] using h1
  have hpos : ∀ j : Fin Q'.dim, 1 ≤ Q'.length j := fun j ↦ (Finset.mem_filter.mp (e j).2).2
  let extCoord : (Fin Q'.dim → ℤ) → (Fin Q.dim → ℤ) := fun ℓ i ↦
    if hi : i ∈ I then ℓ (e.symm ⟨i, hi⟩) else 0
  have hext_eval : ∀ ℓ : Fin Q'.dim → ℤ, Q.eval (extCoord ℓ) = Q'.eval ℓ := by
    intro ℓ
    rw [Q.eval_def, Q'.eval_def]
    have hsub : ∑ i : Fin Q.dim, extCoord ℓ i • Q.step i =
        ∑ i ∈ I, extCoord ℓ i • Q.step i := by
      refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_).symm
      simp [extCoord, hi]
    rw [hsub]
    refine (Finset.sum_bij (fun (j : Fin Q'.dim) _ ↦ (e j).1) (fun j _ ↦ (e j).2)
      (fun j₁ _ j₂ _ h ↦ e.injective (Subtype.ext h))
      (fun i hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
      (fun j _ ↦ ?_)).symm
    have hmem : (e j).1 ∈ I := (e j).2
    have hval : extCoord ℓ (e j).1 = ℓ j := by
      dsimp only [extCoord]
      simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    rw [hval]
  have hext_bd : ∀ (k : ℕ) (ℓ : Fin Q'.dim → ℤ),
      (∀ j, |ℓ j| ≤ ((k * Q'.length j : ℕ) : ℤ)) →
      ∀ i, |extCoord ℓ i| ≤ ((k * Q.length i : ℕ) : ℤ) := by
    intro k ℓ hℓ i
    dsimp only [extCoord]
    split_ifs with hi
    · have h := hℓ (e.symm ⟨i, hi⟩)
      have hlen : Q'.length (e.symm ⟨i, hi⟩) = Q.length i := by
        dsimp only [Q']; rw [e.apply_symm_apply]
      rwa [hlen] at h
    · simp only [abs_zero]; exact Nat.cast_nonneg _
  have hfinset_eq : ∀ k : ℕ, (Q'.dilate k).toFinset = (Q.dilate k).toFinset := by
    intro k
    ext g
    simp only [AddCommGroup.CenteredProgression.mem_toFinset]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      change Fin Q'.dim → ℤ at ℓ
      refine ⟨extCoord ℓ, hext_bd k ℓ hℓ, ?_⟩
      exact (dilate_eval_apply Q k (extCoord ℓ)).trans
        ((hext_eval ℓ).trans (dilate_eval_apply Q' k ℓ).symm)
    · rintro ⟨ℓ, hℓ, rfl⟩
      change Fin Q.dim → ℤ at ℓ
      refine ⟨fun j ↦ ℓ (e j).1, fun j ↦ hℓ (e j).1, ?_⟩
      refine (dilate_eval_apply Q' k (fun j ↦ ℓ (e j).1)).trans ?_
      rw [← hext_eval, dilate_eval_apply Q k ℓ]
      congr 1; ext i
      dsimp only [extCoord]
      split_ifs with hi
      · have : (e (e.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
        rw [this]
      · have h0 : Q.length i = 0 := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
        have hli := hℓ i
        dsimp only [AddCommGroup.CenteredProgression.dilate] at hli
        rw [h0, mul_zero, Nat.cast_zero] at hli
        exact (abs_nonpos_iff.mp hli).symm
  refine ⟨Q', hdim_le, hpos, ?_, ?_, hfinset_eq 2⟩
  · rw [AddCommGroup.CenteredProgression.isKProper_def,
      AddCommGroup.CenteredProgression.isProper_def]
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    have h1 := AddCommGroup.CenteredProgression.mem_box.mp (Finset.mem_coe.mp hℓ₁)
    have h2 := AddCommGroup.CenteredProgression.mem_box.mp (Finset.mem_coe.mp hℓ₂)
    change Fin I.card → ℤ at ℓ₁ ℓ₂
    rw [dilate_eval_apply Q' 2 ℓ₁, dilate_eval_apply Q' 2 ℓ₂] at heq
    have hQeq : Q.eval (extCoord ℓ₁) = Q.eval (extCoord ℓ₂) := by
      rw [hext_eval ℓ₁, hext_eval ℓ₂]; exact heq
    rw [AddCommGroup.CenteredProgression.isKProper_def,
      AddCommGroup.CenteredProgression.isProper_def] at hQ
    have hext_eq : extCoord ℓ₁ = extCoord ℓ₂ :=
      hQ (Finset.mem_coe.mpr (AddCommGroup.CenteredProgression.mem_box.mpr (hext_bd 2 ℓ₁ h1)))
        (Finset.mem_coe.mpr (AddCommGroup.CenteredProgression.mem_box.mpr (hext_bd 2 ℓ₂ h2)))
        ((dilate_eval_apply Q 2 (extCoord ℓ₁)).trans
          (hQeq.trans (dilate_eval_apply Q 2 (extCoord ℓ₂)).symm))
    ext j
    have hj := congrFun hext_eq (e j).1
    have hmem : (e j).1 ∈ I := (e j).2
    dsimp only [extCoord] at hj
    simp only [hmem, ↓reduceDIte, Subtype.coe_eta] at hj
    simpa only [Equiv.symm_apply_apply] using hj
  · simpa only [AddCommGroup.CenteredProgression.dilate_one] using hfinset_eq 1

/-! ### 4. Main Quasi-Polynomial `2`-Proper Centered GAP Covering Theorem -/

private theorem log_cover_factor_bound {L r : ℝ} (hL : 4 ≤ L) (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * 10 ^ 12 * L ^ 4) :
    (12 * (r + 1)) * (max (12 * (r + 1))
        (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4))) ^ r ≤
      Real.exp (10 ^ 24 * L ^ 8) := by
  have hL4 : (256 : ℝ) ≤ L ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hL 4
    norm_num at this; exact this
  have hr1 : r + 1 ≤ 3 * 10 ^ 12 * L ^ 4 := by linarith
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (10 ^ 11 * L ^ 4) :=
    Real.one_le_exp (by positivity)
  have h12_le : 12 * (r + 1) ≤ 16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : 12 * (r + 1) ≤ 16 * Real.pi * (r + 1) := by nlinarith
    have h2 : 16 * Real.pi * (r + 1) ≤ 16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4) :=
      le_mul_of_one_le_right (by positivity) hexp_ge1
    exact h1.trans h2
  have hpoly_le : 64 * (3 * 10 ^ 12 * L ^ 4) ≤ Real.exp (10 ^ 11 * L ^ 4) := by
    have h1 : (10 ^ 11 * L ^ 4) ^ 2 / 2 ≤ Real.exp (10 ^ 11 * L ^ 4) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 ^ 11 * L ^ 4 by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith
    have h2 : 64 * (3 * 10 ^ 12 * L ^ 4) ≤ (10 ^ 11 * L ^ 4) ^ 2 / 2 := by
      have : (10 ^ 11 * L ^ 4) ^ 2 / 2 = (5 * 10 ^ 21 * L ^ 4) * L ^ 4 := by ring
      nlinarith
    exact h2.trans h1
  have hbase_le : max (12 * (r + 1)) (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4)) ≤
      Real.exp (2 * 10 ^ 11 * L ^ 4) := by
    rw [max_eq_right h12_le]
    have h1 : 16 * Real.pi * (r + 1) ≤ 64 * (3 * 10 ^ 12 * L ^ 4) := by
      have h16 : 16 * Real.pi ≤ 64 := by linarith
      exact mul_le_mul h16 hr1 (by positivity) (by positivity)
    calc 16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4)
        ≤ Real.exp (10 ^ 11 * L ^ 4) * Real.exp (10 ^ 11 * L ^ 4) :=
          mul_le_mul_of_nonneg_right (h1.trans hpoly_le) (Real.exp_pos _).le
      _ = Real.exp (2 * 10 ^ 11 * L ^ 4) := by rw [← Real.exp_add]; congr 1; ring
  have hleft_le : 12 * (r + 1) ≤ Real.exp (2 * 10 ^ 11 * L ^ 4) :=
    (le_max_left _ _).trans hbase_le
  have hrpow : (max (12 * (r + 1))
        (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4))) ^ r ≤
      Real.exp (2 * 10 ^ 11 * L ^ 4 * r) := by
    calc (max (12 * (r + 1)) (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4))) ^ r
        ≤ (Real.exp (2 * 10 ^ 11 * L ^ 4)) ^ r :=
          Real.rpow_le_rpow (by positivity) hbase_le hr0
      _ = Real.exp (2 * 10 ^ 11 * L ^ 4 * r) := (Real.exp_mul _ _).symm
  calc (12 * (r + 1)) * (max (12 * (r + 1))
        (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4))) ^ r
      ≤ Real.exp (2 * 10 ^ 11 * L ^ 4) * Real.exp (2 * 10 ^ 11 * L ^ 4 * r) :=
        mul_le_mul hleft_le hrpow (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 * 10 ^ 11 * L ^ 4 * (r + 1)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (10 ^ 24 * L ^ 8) := Real.exp_le_exp.mpr (by
        have hmul : 2 * 10 ^ 11 * L ^ 4 * (r + 1) ≤
            2 * 10 ^ 11 * L ^ 4 * (3 * 10 ^ 12 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        have : 2 * 10 ^ 11 * L ^ 4 * (3 * 10 ^ 12 * L ^ 4) = 6 * 10 ^ 23 * L ^ 8 := by ring
        have hL8 : 0 ≤ L ^ 8 := by positivity
        linarith)

/-- **Quasi-polynomial `2`-proper centered GAP covering in torsion-free abelian groups**:
for any nonempty finite subset `U'` of a torsion-free abelian group `G` with doubling
`(#(U' + U') : ℝ) ≤ K₁ * (#U' : ℝ)` (`1 ≤ K₁`), there exist a dense subset `U₁ ⊆ U'`
(`#U' ≤ 6 * #U₁`), a `2`-proper centered progression `Q` in `G` with positive side lengths
`∀ j, 1 ≤ Q.length j`, dimension `O((log (72 * K₁ ^ 12)) ^ 4)`, `(Q.dilate 2).toFinset ⊆
(U₁ + U₁) - (U₁ + U₁)`, `#Q.toFinset ≤ K₁ ^ 4 * #U'`, and a translate set `X_U ⊆ U₁` with
`U₁ ⊆ X_U + Q.toFinset` and `#X_U ≤ exp (10 ^ 24 * (log (72 * K₁ ^ 12)) ^ 8)`. -/
theorem exists_kProper_centeredProgression_covering_torsionFree
    {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    {U' : Finset G} (hU'_ne : U'.Nonempty) {K₁ : ℝ} (hK₁ : 1 ≤ K₁)
    (hdoub : ((U' + U').card : ℝ) ≤ K₁ * (U'.card : ℝ)) :
    ∃ (U₁ : Finset G) (Q : AddCommGroup.CenteredProgression G) (X_U : Finset G),
      U₁ ⊆ U' ∧
      U'.card ≤ 6 * U₁.card ∧
      Q.IsKProper 2 ∧
      (∀ j : Fin Q.dim, 1 ≤ Q.length j) ∧
      (Q.dilate 2).toFinset ⊆ (U₁ + U₁) - (U₁ + U₁) ∧
      (Q.toFinset.card : ℝ) ≤ K₁ ^ 4 * (U'.card : ℝ) ∧
      (Q.dim : ℝ) ≤ 2 * 10 ^ 12 * (Real.log (72 * K₁ ^ 12)) ^ 4 + 1 ∧
      X_U ⊆ U₁ ∧
      U₁ ⊆ X_U + Q.toFinset ∧
      (X_U.card : ℝ) ≤ Real.exp (10 ^ 24 * (Real.log (72 * K₁ ^ 12)) ^ 8) := by
  classical
  have hU'_pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hU'_ne.card_pos
  have hPR : ∀ m n : ℕ, (((m • U' - n • U').card : ℕ) : ℝ) ≤ K₁ ^ (m + n) * (U'.card : ℝ) := by
    intro m n
    have hq : ((m • U' - n • U').card : ℝ) ≤
        (((U' + U').card : ℝ) / (U'.card : ℝ)) ^ (m + n) * (U'.card : ℝ) := by
      have hrat := (NNRat.cast_le (K := ℝ)).mpr
        (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hU'_ne U' m n)
      push_cast at hrat
      exact hrat
    have hratio : ((U' + U').card : ℝ) / (U'.card : ℝ) ≤ K₁ := (div_le_iff₀ hU'_pos).mpr hdoub
    exact hq.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hratio (m + n)) hU'_pos.le)
  set N : ℕ := 2 * (6 • U' - 6 • U').card + 1
  have : NeZero N := ⟨by dsimp only [N]; omega⟩
  have hN_le : (N : ℝ) ≤ 3 * K₁ ^ 12 * (U'.card : ℝ) := by
    have h66 : ((6 • U' - 6 • U').card : ℝ) ≤ K₁ ^ 12 * (U'.card : ℝ) := by
      simpa only [show 6 + 6 = 12 by decide] using hPR 6 6
    have h1_le : (1 : ℝ) ≤ K₁ ^ 12 * (U'.card : ℝ) := by
      have hU1 : (1 : ℝ) ≤ (U'.card : ℝ) := by exact_mod_cast hU'_ne.card_pos
      have hK12 : (1 : ℝ) ≤ K₁ ^ 12 := one_le_pow₀ hK₁
      nlinarith
    dsimp only [N]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  obtain ⟨U₁, φ, hU₁_sub, hU₁_card, hiso⟩ :=
    Finset.exists_isAddFreimanIso_zmod hU'_ne (s := 6) (by decide) (N := N)
      (by dsimp only [N]; omega)
  have hU₁_ne : U₁.Nonempty := Finset.card_pos.mp (by have := hU'_ne.card_pos; omega)
  set A : Finset (ZMod N) := U₁.image φ
  have hA_card : A.card = U₁.card := Finset.card_image_of_injOn hiso.bijOn.injOn
  have hA_ne : A.Nonempty := hU₁_ne.image φ
  set α : ℝ := (A.card : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hα_pos : 0 < α := div_pos hA_pos hN_pos
  have h4α_le : 4 / α ≤ 72 * K₁ ^ 12 := by
    have hU₁_r : (U'.card : ℝ) ≤ 6 * (A.card : ℝ) := by
      rw [hA_card]; exact_mod_cast hU₁_card
    have h4N : 4 * (N : ℝ) ≤ 72 * K₁ ^ 12 * (A.card : ℝ) := by
      calc 4 * (N : ℝ) ≤ 4 * (3 * K₁ ^ 12 * (U'.card : ℝ)) := by linarith
        _ = 12 * K₁ ^ 12 * (U'.card : ℝ) := by ring
        _ ≤ 12 * K₁ ^ 12 * (6 * (A.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hU₁_r (by positivity)
        _ = 72 * K₁ ^ 12 * (A.card : ℝ) := by ring
    dsimp only [α]
    rw [div_div_eq_mul_div, div_le_iff₀ hA_pos]
    exact h4N
  set L : ℝ := Real.log (72 * K₁ ^ 12)
  have hL_ge4 : 4 ≤ L := by
    have h72 : (72 : ℝ) ≤ 72 * K₁ ^ 12 := by
      have : (1 : ℝ) ≤ K₁ ^ 12 := one_le_pow₀ hK₁
      linarith
    have he4 : Real.exp 4 < 72 := by
      have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h4 : (Real.exp 1) ^ (4 : ℕ) < (2.72 : ℝ) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      linarith
    exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr he4).le.trans
      (Real.log_le_log (by norm_num) h72)
  have hL₀_le : Real.log (4 / α) ≤ L := Real.log_le_log (by positivity) h4α_le
  have hL₀_nn : 0 ≤ Real.log (4 / α) := by
    have hA_le_N : (A.card : ℝ) ≤ (N : ℝ) := by
      have : A.card ≤ Fintype.card (ZMod N) := Finset.card_le_univ A
      simpa only [ZMod.card] using (Nat.cast_le (α := ℝ)).mpr this
    have hα_le1 : α ≤ 1 := (div_le_one hN_pos).mpr hA_le_N
    exact Real.log_nonneg ((one_le_div hα_pos).mpr (by linarith))
  obtain ⟨Γ', ρ', hρ'_pos, _, hΓ'_card, hρ'_lo, hbohr_sub⟩ :=
    exists_bohrSet_subset_two_sub_two_zmod hA_ne
  change (Γ'.card : ℝ) ≤ 2 * 10 ^ 12 * (Real.log (4 / α)) ^ 4 at hΓ'_card
  change (1 / 2 : ℝ) * Real.exp (-10 ^ 11 * (Real.log (4 / α)) ^ 4) ≤ ρ' at hρ'_lo
  set Γ_char : Finset (AddChar (ZMod N) ℂ) := Γ'.image (zmodStdChar N)
  have hΓc_le : (Γ_char.card : ℝ) ≤ 2 * 10 ^ 12 * L ^ 4 := by
    have h1 : (Γ_char.card : ℝ) ≤ (Γ'.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hpow : (Real.log (4 / α)) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hL₀_nn hL₀_le 4
    linarith
  have hρ'_lo_L : (1 / 2 : ℝ) * Real.exp (-10 ^ 11 * L ^ 4) ≤ ρ' := by
    have hpow : (Real.log (4 / α)) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hL₀_nn hL₀_le 4
    have hexp : Real.exp (-10 ^ 11 * L ^ 4) ≤ Real.exp (-10 ^ 11 * (Real.log (4 / α)) ^ 4) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  obtain ⟨P, hP_dim, hP_prop, hP_bohr, _, hP_card⟩ :=
    AddChar.exists_kProper_centeredProgression_subset_bohrFinset Γ_char hρ'_pos (k := 4)
      (by decide)
  rw [bohrFinset_image_zmodStdChar] at hP_bohr
  have hP_sub : (P.dilate 4).toFinset ⊆ (A + A) - (A + A) := hP_bohr.trans hbohr_sub
  -- Ruzsa covering in ZMod N: A ⊆ X + (P - P) = X + (P.dilate 2).toFinset.
  have hP_pos : (0 : ℝ) < (P.toFinset.card : ℝ) := Nat.cast_pos.mpr P.toFinset_nonempty.card_pos
  have hAP_le : ((A + P.toFinset).card : ℝ) ≤
      ((N : ℝ) / (P.toFinset.card : ℝ)) * (P.toFinset.card : ℝ) := by
    rw [div_mul_cancel₀ _ hP_pos.ne']
    have : (A + P.toFinset).card ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
    simpa only [ZMod.card] using (Nat.cast_le (α := ℝ)).mpr this
  obtain ⟨X, hXA, hX_card, hA_cov⟩ := Finset.ruzsa_covering_add P.toFinset_nonempty hAP_le
  rw [AddCommGroup.CenteredProgression.toFinset_sub_toFinset] at hA_cov
  -- Bound #X ≤ N / #P ≤ exp(10^24 * L^8).
  have hX_exp : (X.card : ℝ) ≤ Real.exp (10 ^ 24 * L ^ 8) := by
    set r : ℝ := (Γ_char.card : ℝ)
    set δ : ℝ := 1 / (12 * (r + 1))
    set η_b : ℝ := min δ (ρ' / (8 * Real.pi * (r + 1)))
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hδ_pos : 0 < δ := by positivity
    have hη_pos : 0 < η_b := lt_min hδ_pos (by positivity)
    have hP_card' : (N : ℝ) * δ * η_b ^ Γ_char.card ≤ (P.toFinset.card : ℝ) := by
      have h34 : (3 : ℝ) * ((4 : ℕ) : ℝ) * (r + 1) = 12 * (r + 1) := by push_cast; ring
      have h24 : 2 * Real.pi * ((4 : ℕ) : ℝ) * (r + 1) = 8 * Real.pi * (r + 1) := by push_cast; ring
      simpa only [δ, η_b, r, h34, h24] using hP_card
    have hinv_δ : δ⁻¹ = 12 * (r + 1) := by dsimp only [δ]; rw [one_div, inv_inv]
    have hinv_η : η_b⁻¹ ≤ max (12 * (r + 1))
        (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4)) := by
      rcases le_total δ (ρ' / (8 * Real.pi * (r + 1))) with hle | hle
      · rw [show η_b = δ from min_eq_left hle, hinv_δ]; exact le_max_left _ _
      · rw [show η_b = ρ' / (8 * Real.pi * (r + 1)) from min_eq_right hle, inv_div]
        refine le_trans ?_ (le_max_right _ _)
        rw [div_le_iff₀ hρ'_pos]
        have hexp1 : Real.exp (10 ^ 11 * L ^ 4) * Real.exp (-10 ^ 11 * L ^ 4) = 1 := by
          rw [← Real.exp_add]; simp
        have h1 : 8 * Real.pi * (r + 1) =
            (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4)) *
              ((1 / 2 : ℝ) * Real.exp (-10 ^ 11 * L ^ 4)) := by
          calc 8 * Real.pi * (r + 1)
              = 8 * Real.pi * (r + 1) *
                  (Real.exp (10 ^ 11 * L ^ 4) * Real.exp (-10 ^ 11 * L ^ 4)) := by
                rw [hexp1, mul_one]
            _ = (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4)) *
                  ((1 / 2 : ℝ) * Real.exp (-10 ^ 11 * L ^ 4)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hρ'_lo_L (by positivity)
    have hN_div_P : (N : ℝ) / (P.toFinset.card : ℝ) ≤ δ⁻¹ * (η_b⁻¹) ^ Γ_char.card := by
      rw [div_le_iff₀ hP_pos]
      calc (N : ℝ) = ((N : ℝ) * δ * η_b ^ Γ_char.card) * (δ⁻¹ * (η_b⁻¹) ^ Γ_char.card) := by
            have hη1 : η_b ^ Γ_char.card * (η_b⁻¹) ^ Γ_char.card = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hη_pos.ne', one_pow]
            have hδ1 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ_pos.ne'
            calc (N : ℝ) = (N : ℝ) * (δ * δ⁻¹) * (η_b ^ Γ_char.card * (η_b⁻¹) ^ Γ_char.card) := by
                  rw [hδ1, hη1, mul_one, mul_one]
              _ = ((N : ℝ) * δ * η_b ^ Γ_char.card) * (δ⁻¹ * (η_b⁻¹) ^ Γ_char.card) := by ring
        _ ≤ (P.toFinset.card : ℝ) * (δ⁻¹ * (η_b⁻¹) ^ Γ_char.card) :=
            mul_le_mul_of_nonneg_right hP_card' (by positivity)
        _ = δ⁻¹ * (η_b⁻¹) ^ Γ_char.card * (P.toFinset.card : ℝ) := mul_comm _ _
    have hpow_le : (η_b⁻¹) ^ Γ_char.card ≤
        (max (12 * (r + 1)) (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4))) ^ r := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hinv_η hr0
    calc (X.card : ℝ) ≤ (N : ℝ) / (P.toFinset.card : ℝ) := hX_card
      _ ≤ δ⁻¹ * (η_b⁻¹) ^ Γ_char.card := hN_div_P
      _ ≤ (12 * (r + 1)) * (max (12 * (r + 1))
            (16 * Real.pi * (r + 1) * Real.exp (10 ^ 11 * L ^ 4))) ^ r := by
          rw [hinv_δ]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ Real.exp (10 ^ 24 * L ^ 8) := log_cover_factor_bound hL_ge4 hr0 hΓc_le
  -- Lift P to Q₀ in G, dilate by 2, and prune zero-length coordinates.
  obtain ⟨Q₀, hQ₀_dim, hQ₀_prop, hQ₀_sub, hQ₀_lift⟩ :=
    lift_centeredProgression_of_freimanIso6 hU₁_ne hiso P hP_prop hP_sub
  let Q₂ : AddCommGroup.CenteredProgression G := Q₀.dilate 2
  have hQ₂_dil2 : Q₂.dilate 2 = Q₀.dilate 4 := by
    cases Q₀; simp only [Q₂, AddCommGroup.CenteredProgression.dilate, ← mul_assoc]; rfl
  have hQ₂_prop : Q₂.IsKProper 2 := by
    rw [AddCommGroup.CenteredProgression.isKProper_def, hQ₂_dil2,
      ← AddCommGroup.CenteredProgression.isKProper_def]
    exact hQ₀_prop
  obtain ⟨Q, hQ_dim_le, hQ_pos, hQ_prop, hQ_fin, hQ_dil2⟩ :=
    prune_zero_lengths_centeredProgression Q₂ hQ₂_prop
  -- Pull back the covering set X ⊆ A = U₁.image φ to X_U ⊆ U₁.
  let X_U : Finset G := U₁.filter fun u ↦ φ u ∈ X
  have hXU_sub : X_U ⊆ U₁ := Finset.filter_subset _ U₁
  have hXU_card : X_U.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn φ
      (fun u hu ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp hu).2) ?_
    intro u₁ hu₁ u₂ hu₂ heq
    exact hiso.bijOn.injOn (Finset.mem_coe.mpr (Finset.mem_filter.mp hu₁).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hu₂).1) heq
  have hU₁_cov : U₁ ⊆ X_U + Q.toFinset := by
    intro u hu
    have hφu : φ u ∈ X + (P.dilate 2).toFinset := hA_cov (Finset.mem_image_of_mem φ hu)
    rcases Finset.mem_add.mp hφu with ⟨x_mod, hx_mod, y_mod, hy_mod, hsum⟩
    rcases Finset.mem_image.mp (hXA hx_mod) with ⟨x, hxU₁, rfl⟩
    have hdiff : φ u - φ x ∈ (P.dilate 2).toFinset := by
      have : φ u - φ x = y_mod := by rw [← hsum, add_sub_cancel_left]
      rwa [this]
    have hux : u - x ∈ Q.toFinset := by
      rw [hQ_fin]; exact hQ₀_lift u x hu hxU₁ hdiff
    exact Finset.mem_add.mpr ⟨x, Finset.mem_filter.mpr ⟨hxU₁, hx_mod⟩, u - x, hux,
      add_sub_cancel x u⟩
  have hQ_sub2 : (Q.dilate 2).toFinset ⊆ (U₁ + U₁) - (U₁ + U₁) := by
    rw [hQ_dil2, hQ₂_dil2]; exact hQ₀_sub
  have hQ_card_le : (Q.toFinset.card : ℝ) ≤ K₁ ^ 4 * (U'.card : ℝ) := by
    have hsub1 : Q.toFinset ⊆ (Q.dilate 2).toFinset := by
      have h := Q.toFinset_dilate_mono (by decide : 1 ≤ 2)
      rwa [AddCommGroup.CenteredProgression.dilate_one] at h
    have hsub2 : (U₁ + U₁) - (U₁ + U₁) ⊆ (2 • U') - (2 • U') := by
      have h2 : 2 • U' = U' + U' := two_nsmul U'
      rw [h2]
      exact Finset.sub_subset_sub (Finset.add_subset_add hU₁_sub hU₁_sub)
        (Finset.add_subset_add hU₁_sub hU₁_sub)
    have hnat : Q.toFinset.card ≤ (2 • U' - 2 • U').card :=
      Finset.card_le_card (hsub1.trans (hQ_sub2.trans hsub2))
    exact (Nat.cast_le.mpr hnat).trans (hPR 2 2)
  have hQ_dim_bd : (Q.dim : ℝ) ≤ 2 * 10 ^ 12 * L ^ 4 + 1 := by
    have h1 : (Q.dim : ℝ) ≤ (Q₂.dim : ℝ) := by exact_mod_cast hQ_dim_le
    have h2 : Q₂.dim = Γ_char.card + 1 := by
      dsimp only [Q₂]; rw [AddCommGroup.CenteredProgression.dilate_dim, hQ₀_dim, hP_dim]
    rw [h2, Nat.cast_add, Nat.cast_one] at h1
    linarith
  exact ⟨U₁, Q, X_U, hU₁_sub, hU₁_card, hQ_prop, hQ_pos, hQ_sub2, hQ_card_le, hQ_dim_bd,
    hXU_sub, hU₁_cov, (Nat.cast_le.mpr hXU_card).trans hX_exp⟩

end Papers.rank2_umans_wang_refutation

end
