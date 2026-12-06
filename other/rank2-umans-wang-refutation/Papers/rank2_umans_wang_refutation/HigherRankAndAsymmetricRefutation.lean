module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Papers.rank2_umans_wang_refutation.AsymmetricRank2Refutation
public import Papers.rank2_umans_wang_refutation.Rank2UmansWangRefutation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Papers.rank2_umans_wang_refutation.PrimeBandRosser
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Rank Partial-Linear-Space and Asymmetric Rank-2 Refutations of Umans-Wang

This module establishes unconditional refutations strictly beyond both Chebyshev's
`2 * β < 1 - α` barrier (`arXiv:2511.10851`) and He-Sahai's one-dimensional progression refutation
(`arXiv:2608.06681`), proved end-to-end under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` and zero megatheorems:

1. **Finite Partial-Linear-Space Bounded-Degree Lemma**
   (`partialLinearSpace_weighted_ineq`, `partialLinearSpace_maxDeg_lower_bound`):
   for any finite partial linear space `(P, B)` with max vertex degree `≤ R₀` and max block size
   `≤ K`, the pair-coverage count `E = ∑ b ∈ B, choose(|pts b|, 2)` satisfies
   `4 * E ^ 2 ≤ 2 * |P| * K * E + |P| ^ 3 * R₀ ^ 2`, and hence `E ^ 2 ≤ 2 * |P| ^ 3 * R₀ ^ 2`
   whenever `2 * |P| * K ≤ E`.
2. **Arbitrary-Rank Unbalanced GAP Refutation of `(1/3, 1/3)`**
   (`gapFiberCount_eq_one_of_rank1`, `eventually_unbalanced_gap_prodSize_ge`,
   `not_unbalanced_gap_strongDivisorConjecture`, `not_unbalanced_gap_one_third_one_third`):
   for arbitrary-rank `S, T : GeneralizedAP` with fiber count
   `gapFiberCount S T ≤ c * n ^ (1 / 2 - α)` (`0 ≤ c < 1 / 3`, non-vacuous for `0 < c < 1 / 3`
   since rank-1 progressions satisfy `gapFiberCount = 1`), no strong divisor pair exists for
   infinitely many `n` whenever `0 < α < 1 / 2` and `2 * β < max (1 - α) (3 / 4)` (yielding
   `β < 3 / 8` and refuting `(1 / 3, 1 / 3)`).
3. **Arbitrary-Rank Reduced-Step-Ratio Refutation of `(1/3, 1/3)`**
   (`gapReducedStepSpan_unit_step`, `eventually_reducedStepSpan_ge`,
   `not_reducedStep_gap_strongDivisorConjecture`, `not_reducedStep_gap_one_third_one_third`):
   embedding `S - T` into a 1D progression of step `g = gapStepGcd S T` and span
   `gapReducedStepSpan S T` (non-vacuous for `0 < c < √(8 / 27)`, including arbitrary-rank
   unit-step progressions) yields the sharp He-Sahai constant `√(8 / 27) * n ^ (3 / 4) / √(log n)`
   unconditionally for all `0 < α < 1 / 2` and all `β`.
4. **Sharp Asymmetric-Band Zero-Bounded-Scale Rank-2 Upgrade and Parabolic Barrier**
   (publicly re-exported from `Papers.rank2_umans_wang_refutation.AsymmetricRank2Refutation`):
   `parabolic_barrier_identity`, `parabolic_barrier_rank2_cover`,
   `rank2_asymmetric_semiprime_cover_lower_bound`,
   `not_boundedRankStrongDivisorConjecture_two_asymmetric`, and
   `not_boundedRankStrongDivisorConjecture_two_one_third`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### 1. Finite Partial-Linear-Space Bounded-Degree Lemma -/

private theorem two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases n <;> simp_all; linarith

/-- Sharp weighted Cauchy-Schwarz inequality for finite partial linear spaces: if `(P, B)` with
block-point map `pts : β → Finset α` satisfies `pts b ⊆ P`, `|pts b₁ ∩ pts b₂| ≤ 1` for
`b₁ ≠ b₂`, max vertex degree `≤ R₀`, and max block size `≤ K`, then
`4 * E ^ 2 ≤ 2 * |P| * K * E + |P| ^ 3 * R₀ ^ 2` where `E = ∑ b ∈ B, choose(|pts b|, 2)`. -/
theorem partialLinearSpace_weighted_ineq {α β : Type*} [DecidableEq α]
    {P : Finset α} {B : Finset β} (pts : β → Finset α) {R₀ K : ℕ}
    (hsub : ∀ b ∈ B, pts b ⊆ P)
    (hpls : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → (pts b₁ ∩ pts b₂).card ≤ 1)
    (hdeg : ∀ p ∈ P, (B.filter fun b ↦ p ∈ pts b).card ≤ R₀)
    (hcap : ∀ b ∈ B, (pts b).card ≤ K) :
    let E := ∑ b ∈ B, (pts b).card.choose 2
    4 * E ^ 2 ≤ 2 * P.card * K * E + P.card ^ 3 * R₀ ^ 2 := by
  classical
  dsimp only
  set E := ∑ b ∈ B, (pts b).card.choose 2
  let w : β → ℕ := fun b ↦ (pts b).card - 1
  let S : α → ℕ := fun p ↦ ∑ b ∈ B.filter (fun b ↦ p ∈ pts b), w b
  have hsumS : ∑ p ∈ P, S p = 2 * E := by
    simp only [S, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ b ∈ B,
        (∑ p ∈ P, if p ∈ pts b then w b else 0) = 2 * (pts b).card.choose 2 := fun b hb ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        show P.filter (fun p ↦ p ∈ pts b) = pts b from
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (hsub b hb)),
        two_mul_choose_two]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hcs : (∑ p ∈ P, S p) ^ 2 ≤ P.card * ∑ p ∈ P, (S p) ^ 2 := by
    have hZ : (∑ p ∈ P, (S p : ℤ)) ^ 2 ≤ (P.card : ℤ) * ∑ p ∈ P, (S p : ℤ) ^ 2 :=
      _root_.sq_sum_le_card_mul_sum_sq
    exact_mod_cast hZ
  have hexpand : ∑ p ∈ P, (S p) ^ 2 =
      ∑ b₁ ∈ B, ∑ b₂ ∈ B, (pts b₁ ∩ pts b₂).card * (w b₁ * w b₂) := by
    have hpt : ∀ p ∈ P, (S p) ^ 2 =
        ∑ b₁ ∈ B, ∑ b₂ ∈ B, if p ∈ pts b₁ ∧ p ∈ pts b₂ then w b₁ * w b₂ else 0 := fun p _ ↦ by
      rw [sq, show S p = ∑ b ∈ B, if p ∈ pts b then w b else 0 from Finset.sum_filter ..,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 2; ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hsub b₁ hb₁ h1, h1, h2⟩⟩
  have hterm_le : ∀ b₁ ∈ B, ∀ b₂ ∈ B,
      (pts b₁ ∩ pts b₂).card * (w b₁ * w b₂) ≤
        (if b₁ = b₂ then 2 * (pts b₁).card.choose 2 * K else 0) + w b₁ * w b₂ := by
    intro b₁ hb₁ b₂ hb₂
    by_cases hEq : b₁ = b₂
    · subst hEq
      simp only [Finset.inter_self, ↓reduceIte]
      have hwK : w b₁ ≤ K := (Nat.sub_le _ 1).trans (hcap b₁ hb₁)
      have h1 : (pts b₁).card * (w b₁ * w b₁) ≤ (pts b₁).card * w b₁ * K := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwK)
      dsimp only [w] at h1 ⊢; rw [two_mul_choose_two]; omega
    · simp only [hEq, ↓reduceIte, zero_add]
      exact (Nat.mul_le_mul_right _ (hpls b₁ hb₁ b₂ hb₂ hEq)).trans_eq (one_mul _)
  have hsq_le : ∑ p ∈ P, (S p) ^ 2 ≤ 2 * K * E + (P.card * R₀) ^ 2 := by
    rw [hexpand]
    have hsum_le := Finset.sum_le_sum fun b₁ hb₁ ↦
      Finset.sum_le_sum fun b₂ hb₂ ↦ hterm_le b₁ hb₁ b₂ hb₂
    have hsplit :
        (∑ b₁ ∈ B, ∑ b₂ ∈ B,
          ((if b₁ = b₂ then 2 * (pts b₁).card.choose 2 * K else 0) + w b₁ * w b₂)) =
          2 * K * E + (∑ b ∈ B, w b) ^ 2 := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · have hd : ∀ b₁ ∈ B,
            (∑ b₂ ∈ B, if b₁ = b₂ then 2 * (pts b₁).card.choose 2 * K else 0) =
              2 * (pts b₁).card.choose 2 * K := fun b₁ hb₁ ↦ by
          rw [Finset.sum_ite_eq B b₁]; simp [hb₁]
        rw [Finset.sum_congr rfl hd, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      · rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b₁ _ ↦ (Finset.mul_sum ..).symm
    have hw_sum : ∑ b ∈ B, w b ≤ P.card * R₀ := by
      have h1 : ∑ b ∈ B, w b ≤ ∑ b ∈ B, (pts b).card :=
        Finset.sum_le_sum fun b _ ↦ Nat.sub_le _ 1
      have h2 : ∑ b ∈ B, (pts b).card = ∑ p ∈ P, (B.filter fun b ↦ p ∈ pts b).card := by
        have hEq : ∀ b ∈ B, (pts b).card = ∑ p ∈ P, if p ∈ pts b then 1 else 0 := fun b hb ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; exact (Finset.filter_mem_eq_inter.trans
            (Finset.inter_eq_right.mpr (hsub b hb))).symm
        rw [Finset.sum_congr rfl hEq, Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_filter, Finset.sum_const]; simp
      have h3 : ∑ p ∈ P, (B.filter fun b ↦ p ∈ pts b).card ≤ P.card * R₀ :=
        (Finset.sum_le_sum fun p hp ↦ hdeg p hp).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
      exact h1.trans (h2.trans_le h3)
    have hw_sq : (∑ b ∈ B, w b) ^ 2 ≤ (P.card * R₀) ^ 2 := Nat.pow_le_pow_left hw_sum 2
    linarith
  have h4E : 4 * E ^ 2 = (∑ p ∈ P, S p) ^ 2 := by rw [hsumS]; ring
  have hmul := Nat.mul_le_mul_left P.card hsq_le
  have hring : P.card * (2 * K * E + (P.card * R₀) ^ 2) =
      2 * P.card * K * E + P.card ^ 3 * R₀ ^ 2 := by ring
  linarith

/-- Finite partial-linear-space bounded-degree lemma: for any finite partial linear space
`(P, B)` with max vertex degree `≤ R₀`, max block size `≤ K`, and covered pairs
`E = ∑ b ∈ B, choose(|pts b|, 2) ≥ 2 * |P| * K`, we have `E ^ 2 ≤ 2 * |P| ^ 3 * R₀ ^ 2`. -/
theorem partialLinearSpace_maxDeg_lower_bound {α β : Type*} [DecidableEq α]
    {P : Finset α} {B : Finset β} (pts : β → Finset α) {R₀ K : ℕ}
    (hsub : ∀ b ∈ B, pts b ⊆ P)
    (hpls : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → (pts b₁ ∩ pts b₂).card ≤ 1)
    (hdeg : ∀ p ∈ P, (B.filter fun b ↦ p ∈ pts b).card ≤ R₀)
    (hcap : ∀ b ∈ B, (pts b).card ≤ K)
    (hE : 2 * P.card * K ≤ ∑ b ∈ B, (pts b).card.choose 2) :
    (∑ b ∈ B, (pts b).card.choose 2) ^ 2 ≤ 2 * P.card ^ 3 * R₀ ^ 2 := by
  have h := partialLinearSpace_weighted_ineq pts hsub hpls hdeg hcap
  dsimp only at h
  set E := ∑ b ∈ B, (pts b).card.choose 2
  have hmul : 2 * P.card * K * E ≤ E ^ 2 := by nlinarith
  nlinarith

/-! ### 2. GeneralizedAP Fiber and Reduced-Step-Span Decompositions -/

/-- Maximum single-axis length `max_{p ∈ S ++ T} (p.bound + 1)` across all component arithmetic
progressions of `S` and `T`. -/
@[expose] def gapMaxAxisLength (S T : GeneralizedAP) : ℕ :=
  ((S.components ++ T.components).map fun p ↦ p.bound + 1).foldr max 1

/-- Number of parallel 1D fibers `(S.prodSize * T.prodSize) / gapMaxAxisLength S T` obtained by
fixing all coordinates of `S - T` except a single longest axis. Equals `1` whenever at most one
component across `S` and `T` is nontrivial (in particular for rank-1 difference progressions). -/
@[expose] def gapFiberCount (S T : GeneralizedAP) : ℕ :=
  (S.prodSize * T.prodSize) / gapMaxAxisLength S T

/-- Combined step greatest common divisor `gcd_{p ∈ S ++ T} p.step` across all components of
`S` and `T`. -/
@[expose] def gapStepGcd (S T : GeneralizedAP) : ℕ :=
  ((S.components ++ T.components).map ArithProg.step).foldr Nat.gcd 0

/-- Reduced step span `∑_{p ∈ S ++ T} (p.step / g) * p.bound` relative to the combined step gcd
`g = gapStepGcd S T`. -/
@[expose] def gapReducedStepSpan (S T : GeneralizedAP) : ℕ :=
  let g := gapStepGcd S T
  ((S.components ++ T.components).map fun p ↦ (p.step / g) * p.bound).sum

/-- Non-vacuity of `UnbalancedGAPStrongDivisorConjecture`: any rank-1 difference progression
(`S = [p₁]`, `T = [p₂]` with `p₂.bound = 0`) has fiber count `gapFiberCount S T = 1`, so for every
`c > 0` and `α < 1 / 2` the condition `gapFiberCount S T ≤ c * n ^ (1 / 2 - α)` holds for all
sufficiently large `n`. -/
theorem gapFiberCount_eq_one_of_rank1 (p₁ p₂ : ArithProg) (h₂ : p₂.bound = 0) :
    gapFiberCount (GeneralizedAP.mk [p₁]) (GeneralizedAP.mk [p₂]) = 1 := by
  unfold gapFiberCount gapMaxAxisLength
  simp [h₂, Nat.div_self (Nat.succ_pos p₁.bound)]

/-- Non-vacuity of `ReducedStepGAPStrongDivisorConjecture`: for any nonempty progressions `S, T`
whose components all have unit step `p.step = 1`, the combined step gcd is `gapStepGcd S T = 1`
and the reduced step span equals `((S.components ++ T.components).map ArithProg.bound).sum`. -/
theorem gapReducedStepSpan_unit_step {S T : GeneralizedAP}
    (hST : S.components ≠ [] ∨ T.components ≠ [])
    (hunit : ∀ p ∈ S.components ++ T.components, p.step = 1) :
    gapStepGcd S T = 1 ∧
      gapReducedStepSpan S T = ((S.components ++ T.components).map ArithProg.bound).sum := by
  have hgcd : gapStepGcd S T = 1 := by
    unfold gapStepGcd
    rcases hcs : S.components ++ T.components with _ | ⟨p, ps⟩
    · have hnil := List.append_eq_nil_iff.mp hcs
      exact (hST.elim (· hnil.1) (· hnil.2)).elim
    · have hp1 : p.step = 1 := hunit p (by rw [hcs]; exact List.mem_cons_self ..)
      simp [hp1]
  refine ⟨hgcd, ?_⟩
  unfold gapReducedStepSpan
  rw [hgcd]; dsimp only
  congr 1
  exact List.map_congr_left fun p hp ↦ by simp [hunit p hp]

private theorem list_foldr_max_mem {l : List ℕ} (hl : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    l.foldr max 1 ∈ l := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      have ha : 1 ≤ a := hpos a (List.mem_cons_self ..)
      simp [max_eq_left ha]
    | cons b t' =>
      have hmem := ih (List.cons_ne_nil b t') (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
      have hstep : (a :: b :: t').foldr max 1 = max a ((b :: t').foldr max 1) := rfl
      rw [hstep]
      by_cases hle : a ≤ (b :: t').foldr max 1
      · rw [max_eq_right hle]; exact List.mem_cons_of_mem a hmem
      · rw [max_eq_left (by omega)]; exact List.mem_cons_self ..

private theorem mem_toFinset_append {l₁ l₂ : List ArithProg} {x : ℕ} :
    x ∈ (GeneralizedAP.mk (l₁ ++ l₂)).toFinset ↔
      ∃ u ∈ (GeneralizedAP.mk l₁).toFinset, ∃ v ∈ (GeneralizedAP.mk l₂).toFinset, u + v = x := by
  induction l₁ generalizing x with
  | nil => simp
  | cons p l₁ ih =>
    rw [List.cons_append, GeneralizedAP.mem_toFinset_cons]
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := ih.mp hy
      exact ⟨a + u, GeneralizedAP.mem_toFinset_cons.mpr ⟨a, ha, u, hu, rfl⟩, v, hv, by omega⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, ha, u', hu', rfl⟩ := GeneralizedAP.mem_toFinset_cons.mp hu
      exact ⟨a, ha, u' + v, ih.mpr ⟨u', hu', v, hv, rfl⟩, by omega⟩

private theorem exists_remove_component (g : GeneralizedAP) {p : ArithProg}
    (hp : p ∈ g.components) :
    ∃ g' : GeneralizedAP,
      (p.bound + 1) * g'.prodSize = g.prodSize ∧
      (∀ x ∈ g.toFinset, ∃ y ∈ g'.toFinset, ∃ j ≤ p.bound, x = y + p.start + j * p.step) ∧
      (∀ y ∈ g'.toFinset, ∀ j ≤ p.bound, y + p.start + j * p.step ∈ g.toFinset) := by
  rcases g with ⟨cs⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
  refine ⟨GeneralizedAP.mk (l₁ ++ l₂), ?_, ?_, ?_⟩
  · simp only [GeneralizedAP.prodSize_append, GeneralizedAP.prodSize_cons]; ring
  · intro x hx
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_toFinset_append.mp hx
    obtain ⟨w, hw, v, hv, rfl⟩ := GeneralizedAP.mem_toFinset_cons.mp hz
    obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hw
    exact ⟨u + v, mem_toFinset_append.mpr ⟨u, hu, v, hv, rfl⟩, j, hj, by omega⟩
  · intro y hy j hj
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_toFinset_append.mp hy
    refine mem_toFinset_append.mpr ⟨u, hu, (p.start + j * p.step) + v, ?_, by omega⟩
    exact GeneralizedAP.mem_toFinset_cons.mpr
      ⟨p.start + j * p.step, ArithProg.mem_toFinset.mpr ⟨j, hj, rfl⟩, v, hv, rfl⟩

private theorem gap_fiber_decomposition {n H : ℕ} {α β δ : ℝ} {S T : GeneralizedAP}
    (hpair : IsStrongDivisorPair n α β δ S T)
    (hH : ∀ s ∈ S.toFinset, s ≤ H)
    (hHstep : ∀ p ∈ S.components ++ T.components, p.step ≤ H) :
    ∃ F : Finset ℤ, ∃ d : ℤ,
      1 ≤ F.card ∧ F.card ≤ gapFiberCount S T ∧
      gapFiberCount S T * gapMaxAxisLength S T = S.prodSize * T.prodSize ∧
      1 ≤ gapMaxAxisLength S T ∧
      d ≠ 0 ∧ d.natAbs ≤ H ∧
      (∀ c ∈ F, ∀ j < gapMaxAxisLength S T, 0 < c + (j : ℤ) * d ∧ c + (j : ℤ) * d ≤ H) ∧
      (∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
        ∃ c ∈ F, ∃ j < gapMaxAxisLength S T, (s : ℤ) - (t : ℤ) = c + (j : ℤ) * d) := by
  rcases hpair with ⟨hSne, _, _, _, hSp, hTp, _, _, _, _, hdiv⟩
  set cs := S.components ++ T.components
  have hcs_ne : cs ≠ [] := by
    intro h0; exact hSne (List.append_eq_nil_iff.mp h0).1
  have hmap_ne : (cs.map fun p ↦ p.bound + 1) ≠ [] := by simp [hcs_ne]
  have hmem_max : gapMaxAxisLength S T ∈ cs.map fun p ↦ p.bound + 1 :=
    list_foldr_max_mem hmap_ne (fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega)
  obtain ⟨p, hp_cs, hp_len⟩ := List.mem_map.mp hmem_max
  have hL_pos : 1 ≤ gapMaxAxisLength S T := by omega
  have hp_step_pos : 0 < p.step := by
    rcases List.mem_append.mp hp_cs with hS | hT
    · exact (hSp p hS).1
    · exact (hTp p hT).1
  have hp_step_le : p.step ≤ H := hHstep p hp_cs
  rcases List.mem_append.mp hp_cs with hpS | hpT
  · obtain ⟨S', hprod', hmem_fwd, hmem_bwd⟩ := exists_remove_component S hpS
    have hfib_eq : S'.prodSize * T.prodSize = gapFiberCount S T := by
      have hmul : gapMaxAxisLength S T * (S'.prodSize * T.prodSize) = S.prodSize * T.prodSize := by
        rw [← hp_len, ← mul_assoc, hprod']
      unfold gapFiberCount
      rw [← hmul, Nat.mul_div_right _ hL_pos]
    have hmul_tot : gapFiberCount S T * gapMaxAxisLength S T = S.prodSize * T.prodSize := by
      rw [← hfib_eq, ← hp_len]
      calc S'.prodSize * T.prodSize * (p.bound + 1)
          = (p.bound + 1) * S'.prodSize * T.prodSize := by ring
        _ = S.prodSize * T.prodSize := by rw [hprod']
    set F : Finset ℤ :=
      (S'.toFinset ×ˢ T.toFinset).image fun st ↦ (st.1 : ℤ) + (p.start : ℤ) - (st.2 : ℤ)
    have hF_ne : F.Nonempty := (S'.toFinset_nonempty.product T.toFinset_nonempty).image _
    have hF_le : F.card ≤ gapFiberCount S T := by
      rw [← hfib_eq]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul S'.card_toFinset_le_prodSize T.card_toFinset_le_prodSize
    refine ⟨F, (p.step : ℤ), Finset.card_pos.mpr hF_ne, hF_le, hmul_tot, hL_pos,
      by omega, by simpa using hp_step_le, ?_, ?_⟩
    · intro c hc j hj
      rcases Finset.mem_image.mp hc with ⟨⟨s', t⟩, hst, rfl⟩
      rcases Finset.mem_product.mp hst with ⟨hs', ht⟩
      set s := s' + p.start + j * p.step
      have hs : s ∈ S.toFinset := hmem_bwd s' hs' j (by omega)
      have heq : ((s' : ℤ) + (p.start : ℤ) - (t : ℤ)) + (j : ℤ) * (p.step : ℤ) =
          (s : ℤ) - (t : ℤ) := by dsimp only [s]; push_cast; ring
      rw [heq]
      have hpos := hdiv.1 _ ⟨s, hs, t, ht, rfl⟩
      have hle := hH s hs
      exact ⟨hpos, by omega⟩
    · intro s hs t ht
      obtain ⟨s', hs', j, hj, rfl⟩ := hmem_fwd s hs
      refine ⟨(s' : ℤ) + (p.start : ℤ) - (t : ℤ),
        Finset.mem_image.mpr ⟨(s', t), Finset.mem_product.mpr ⟨hs', ht⟩, rfl⟩,
        j, by omega, by push_cast; ring⟩
  · obtain ⟨T', hprod', hmem_fwd, hmem_bwd⟩ := exists_remove_component T hpT
    have hfib_eq : S.prodSize * T'.prodSize = gapFiberCount S T := by
      have hmul : gapMaxAxisLength S T * (S.prodSize * T'.prodSize) = S.prodSize * T.prodSize := by
        rw [← hp_len, mul_left_comm, hprod']
      unfold gapFiberCount
      rw [← hmul, Nat.mul_div_right _ hL_pos]
    have hmul_tot : gapFiberCount S T * gapMaxAxisLength S T = S.prodSize * T.prodSize := by
      rw [← hfib_eq, ← hp_len]
      calc S.prodSize * T'.prodSize * (p.bound + 1)
          = S.prodSize * ((p.bound + 1) * T'.prodSize) := by ring
        _ = S.prodSize * T.prodSize := by rw [hprod']
    set F : Finset ℤ :=
      (S.toFinset ×ˢ T'.toFinset).image fun st ↦ (st.1 : ℤ) - (st.2 : ℤ) - (p.start : ℤ)
    have hF_ne : F.Nonempty := (S.toFinset_nonempty.product T'.toFinset_nonempty).image _
    have hF_le : F.card ≤ gapFiberCount S T := by
      rw [← hfib_eq]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul S.card_toFinset_le_prodSize T'.card_toFinset_le_prodSize
    refine ⟨F, -(p.step : ℤ), Finset.card_pos.mpr hF_ne, hF_le, hmul_tot, hL_pos,
      by omega, by simpa using hp_step_le, ?_, ?_⟩
    · intro c hc j hj
      rcases Finset.mem_image.mp hc with ⟨⟨s, t'⟩, hst, rfl⟩
      rcases Finset.mem_product.mp hst with ⟨hs, ht'⟩
      set t := t' + p.start + j * p.step
      have ht : t ∈ T.toFinset := hmem_bwd t' ht' j (by omega)
      have heq : ((s : ℤ) - (t' : ℤ) - (p.start : ℤ)) + (j : ℤ) * -(p.step : ℤ) =
          (s : ℤ) - (t : ℤ) := by dsimp only [t]; push_cast; ring
      rw [heq]
      have hpos := hdiv.1 _ ⟨s, hs, t, ht, rfl⟩
      have hle := hH s hs
      exact ⟨hpos, by omega⟩
    · intro s hs t ht
      obtain ⟨t', ht', j, hj, rfl⟩ := hmem_fwd t ht
      refine ⟨(s : ℤ) - (t' : ℤ) - (p.start : ℤ),
        Finset.mem_image.mpr ⟨(s, t'), Finset.mem_product.mpr ⟨hs, ht'⟩, rfl⟩,
        j, by omega, by push_cast; ring⟩

private theorem list_foldr_gcd_dvd {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    l.foldr Nat.gcd 0 ∣ x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Nat.gcd_dvd_left ..
    · exact dvd_trans (Nat.gcd_dvd_right ..) (ih hxt)

private theorem gap_step_embed_aux {g : ℕ} (cs : List ArithProg)
    (hdvd : ∀ p ∈ cs, g ∣ p.step) :
    let sMin := (cs.map ArithProg.start).sum
    let sMax := (cs.map fun p ↦ p.start + p.bound * p.step).sum
    let span := (cs.map fun p ↦ (p.step / g) * p.bound).sum
    sMax ∈ (GeneralizedAP.mk cs).toFinset ∧
    sMax = sMin + g * span ∧
    ∀ x ∈ (GeneralizedAP.mk cs).toFinset, ∃ k ≤ span, x = sMin + g * k := by
  dsimp only
  induction cs with
  | nil =>
    refine ⟨by simp, by simp, fun x hx ↦ ⟨0, le_rfl, by simpa using hx⟩⟩
  | cons p cs ih =>
    have hp_dvd : g ∣ p.step := hdvd p (List.mem_cons_self ..)
    have hcs_dvd : ∀ q ∈ cs, g ∣ q.step := fun q hq ↦ hdvd q (List.mem_cons_of_mem p hq)
    obtain ⟨hmax_mem, hmax_eq, hstep_mem⟩ := ih hcs_dvd
    have hp_mul : g * (p.step / g) = p.step := Nat.mul_div_cancel' hp_dvd
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact GeneralizedAP.mem_toFinset_cons.mpr ⟨_, p.end_mem_toFinset, _, hmax_mem, rfl⟩
    · simp only [List.map_cons, List.sum_cons]
      rw [hmax_eq, mul_add, show g * ((p.step / g) * p.bound) = p.bound * p.step by
        rw [← mul_assoc, hp_mul, mul_comm]]
      omega
    · intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := GeneralizedAP.mem_toFinset_cons.mp hx
      obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hu
      obtain ⟨k, hk, rfl⟩ := hstep_mem v hv
      refine ⟨(p.step / g) * j + k, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        have := Nat.mul_le_mul_left (p.step / g) hj; omega
      · simp only [List.map_cons, List.sum_cons]
        rw [mul_add, show g * ((p.step / g) * j) = j * p.step by
          rw [← mul_assoc, hp_mul, mul_comm]]
        omega

private theorem gap_reducedStep_embedding {n H : ℕ} {α β δ : ℝ} {S T : GeneralizedAP}
    (hpair : IsStrongDivisorPair n α β δ S T)
    (hH : ∀ s ∈ S.toFinset, s ≤ H)
    (hHstep : ∀ p ∈ S.components ++ T.components, p.step ≤ H) :
    ∃ c₀ : ℤ,
      0 < gapStepGcd S T ∧ gapStepGcd S T ≤ H ∧
      (∀ j < gapReducedStepSpan S T + 1,
        0 < c₀ + (j : ℤ) * (gapStepGcd S T : ℤ) ∧ c₀ + (j : ℤ) * (gapStepGcd S T : ℤ) ≤ H) ∧
      (∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
        ∃ j < gapReducedStepSpan S T + 1,
          (s : ℤ) - (t : ℤ) = c₀ + (j : ℤ) * (gapStepGcd S T : ℤ)) := by
  rcases hpair with ⟨hSne, _, _, _, hSp, _, _, _, _, _, hdiv⟩
  set g := gapStepGcd S T
  have hdvd_all : ∀ p ∈ S.components ++ T.components, g ∣ p.step := fun p hp ↦
    list_foldr_gcd_dvd (List.mem_map_of_mem hp)
  rcases hS_cons : S.components with _ | ⟨p₀, cs₀⟩
  · exact (hSne hS_cons).elim
  have hp₀_mem : p₀ ∈ S.components := by rw [hS_cons]; exact List.mem_cons_self ..
  have hp₀_pos : 0 < p₀.step := (hSp p₀ hp₀_mem).1
  have hg_dvd0 : g ∣ p₀.step := hdvd_all p₀ (List.mem_append_left _ hp₀_mem)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd0 hp₀_pos
  have hg_le : g ≤ H := (Nat.le_of_dvd hp₀_pos hg_dvd0).trans
    (hHstep p₀ (List.mem_append_left _ hp₀_mem))
  obtain ⟨hsMax_mem, hsMax_eq, hs_rep⟩ :=
    gap_step_embed_aux S.components (fun p hp ↦ hdvd_all p (List.mem_append_left _ hp))
  obtain ⟨htMax_mem, htMax_eq, ht_rep⟩ :=
    gap_step_embed_aux T.components (fun p hp ↦ hdvd_all p (List.mem_append_right _ hp))
  set sMin := (S.components.map ArithProg.start).sum
  set tMin := (T.components.map ArithProg.start).sum
  set sMax := (S.components.map fun p ↦ p.start + p.bound * p.step).sum
  set tMax := (T.components.map fun p ↦ p.start + p.bound * p.step).sum
  set spanS := (S.components.map fun p ↦ (p.step / g) * p.bound).sum
  set spanT := (T.components.map fun p ↦ (p.step / g) * p.bound).sum
  have hspan_eq : spanS + spanT = gapReducedStepSpan S T := by
    unfold gapReducedStepSpan; simp [spanS, spanT, g]
  set c₀ : ℤ := (sMin : ℤ) - (tMax : ℤ)
  refine ⟨c₀, hg_pos, hg_le, ?_, ?_⟩
  · intro j hj
    have hc₀_pos : 0 < c₀ := hdiv.1 _ ⟨sMin, S.sum_start_mem_toFinset, tMax, htMax_mem, rfl⟩
    have hhi : c₀ + ((spanS + spanT : ℕ) : ℤ) * (g : ℤ) = (sMax : ℤ) - (tMin : ℤ) := by
      dsimp only [c₀]
      have hsZ : (sMax : ℤ) = (sMin : ℤ) + (g : ℤ) * (spanS : ℤ) := by exact_mod_cast hsMax_eq
      have htZ : (tMax : ℤ) = (tMin : ℤ) + (g : ℤ) * (spanT : ℤ) := by exact_mod_cast htMax_eq
      push_cast; linarith
    have hsMax_le : sMax ≤ H := hH sMax hsMax_mem
    have hmono : (j : ℤ) * (g : ℤ) ≤ ((spanS + spanT : ℕ) : ℤ) * (g : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ spanS + spanT))
        (by positivity)
    exact ⟨by nlinarith, by linarith [show (sMax : ℤ) - (tMin : ℤ) ≤ (H : ℤ) by omega]⟩
  · intro s hs t ht
    obtain ⟨k₁, hk₁, rfl⟩ := hs_rep s hs
    obtain ⟨k₂, hk₂, rfl⟩ := ht_rep t ht
    refine ⟨k₁ + (spanT - k₂), by omega, ?_⟩
    dsimp only [c₀]
    have htZ : (tMax : ℤ) = (tMin : ℤ) + (g : ℤ) * (spanT : ℤ) := by exact_mod_cast htMax_eq
    have hsubZ : ((spanT - k₂ : ℕ) : ℤ) = (spanT : ℤ) - (k₂ : ℤ) := Int.ofNat_sub hk₂
    push_cast; rw [hsubZ]; linarith

/-! ### 3. Unified Finite and Asymptotic Fiber-AP Lower Bounds -/

private theorem card_ap_multiples_le {L p p_min : ℕ} {c d : ℤ}
    (hp : Nat.Prime p) (hp_ge : p_min ≤ p) (hp_min_pos : 0 < p_min) (hndvd : ¬ (p : ℤ) ∣ d) :
    ((Finset.range L).filter fun (j : ℕ) ↦ (p : ℤ) ∣ c + (j : ℤ) * d).card ≤ L / p_min + 1 := by
  set S := (Finset.range L).filter fun (j : ℕ) ↦ (p : ℤ) ∣ c + (j : ℤ) * d
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq_sub : S.image (fun j ↦ j / p) ⊆ Finset.range (L / p + 1) := fun _ hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj_lt.le))
  have hq_inj : Set.InjOn (fun j ↦ j / p) (S : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have hdiff : (p : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * d := by
      rw [show ((j₁ : ℤ) - (j₂ : ℤ)) * d = (c + (j₁ : ℤ) * d) - (c + (j₂ : ℤ) * d) by ring]
      exact dvd_sub (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
    have hmod : j₁ % p = j₂ % p := by
      exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd ((hp_primeZ.dvd_or_dvd hdiff).resolve_right hndvd))
    have h1 := Nat.div_add_mod j₁ p; have h2 := Nat.div_add_mod j₂ p
    have hdiv : j₁ / p = j₂ / p := heq; rw [hdiv, hmod] at h1; omega
  exact ((Finset.card_image_of_injOn hq_inj).symm.trans_le
    ((Finset.card_le_card hq_sub).trans_eq (Finset.card_range _))).trans
    (Nat.add_le_add_right (Nat.div_le_div_left hp_ge hp_min_pos) 1)

private theorem fiberAP_pairCover_bound {M L p_min H K : ℕ} {F : Finset ℤ} {d : ℤ}
    {P : Finset ℕ}
    (hF_le : F.card ≤ M) (hp_min_pos : 0 < p_min) (hd_ne : d ≠ 0) (hd_le : d.natAbs ≤ H)
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_ge : ∀ p ∈ P, p_min ≤ p)
    (hval : ∀ c ∈ F, ∀ j < L, 0 < c + (j : ℤ) * d ∧ c + (j : ℤ) * d ≤ H)
    (hcap : ∀ m : ℕ, 0 < m → m ≤ H → (P.filter fun p ↦ p ∣ m).card ≤ K)
    (hcov : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ∃ c ∈ F, ∃ j < L, (p : ℤ) ∣ c + (j : ℤ) * d ∧ (q : ℤ) ∣ c + (j : ℤ) * d) :
    (P.card - K - 1 - K * M) * p_min ≤ K * (M * L) := by
  classical
  set P_bad := P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ d
  have hbad_le : P_bad.card ≤ K :=
    (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1, Int.ofNat_dvd_left.mp (Finset.mem_filter.mp hp).2⟩).trans
      (hcap d.natAbs (Int.natAbs_pos.mpr hd_ne) hd_le)
  set P_good := P \ P_bad
  have hgood_card : P.card - K ≤ P_good.card := by
    have : P_good.card + P_bad.card = P.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P)
    omega
  by_cases hV : P_good.card ≤ 1
  · simp [show P.card - K - 1 - K * M = 0 by omega]
  set B := F ×ˢ Finset.range L
  let degB : ℤ × ℕ → ℕ :=
    fun cj ↦ (P_good.filter fun (p : ℕ) ↦ (p : ℤ) ∣ cj.1 + (cj.2 : ℤ) * d).card
  have hcap_B : ∀ cj ∈ B, degB cj ≤ K := fun cj hcj ↦ by
    rcases Finset.mem_product.mp hcj with ⟨hc, hj⟩
    have hv := hval cj.1 hc cj.2 (Finset.mem_range.mp hj)
    refine (Finset.card_le_card (t := P.filter fun p ↦ p ∣ (cj.1 + (cj.2 : ℤ) * d).natAbs)
      fun p hp ↦ ?_).trans (hcap _ (by omega) (by omega))
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1,
      Int.ofNat_dvd_left.mp (Finset.mem_filter.mp hp).2⟩
  have hdeg_p : ∀ p ∈ P_good,
      (B.filter fun cj ↦ (p : ℤ) ∣ cj.1 + (cj.2 : ℤ) * d).card ≤ M * (L / p_min + 1) := by
    intro p hp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hndvd : ¬ (p : ℤ) ∣ d := fun h ↦
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpP, h⟩)
    have hcard_eq : (B.filter fun cj ↦ (p : ℤ) ∣ cj.1 + (cj.2 : ℤ) * d).card =
        ∑ c ∈ F, ((Finset.range L).filter fun (j : ℕ) ↦ (p : ℤ) ∣ c + (j : ℤ) * d).card := by
      simp only [B, Finset.card_filter, Finset.sum_product]
    rw [hcard_eq]
    exact ((Finset.sum_le_sum fun c _ ↦
      card_ap_multiples_le (hP_prime p hpP) (hP_ge p hpP) hp_min_pos hndvd).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])).trans (Nat.mul_le_mul_right _ hF_le)
  have hsub : P_good.offDiag ⊆ B.biUnion fun cj ↦
      (P_good.filter fun (p : ℕ) ↦ (p : ℤ) ∣ cj.1 + (cj.2 : ℤ) * d).offDiag := by
    intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
    obtain ⟨c, hc, j, hj, hpj, hqj⟩ := hcov pq.1 (Finset.mem_sdiff.mp hp).1
      pq.2 (Finset.mem_sdiff.mp hq).1 hne
    exact Finset.mem_biUnion.mpr ⟨(c, j), Finset.mem_product.mpr ⟨hc, Finset.mem_range.mpr hj⟩,
      Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hp, hpj⟩,
        Finset.mem_filter.mpr ⟨hq, hqj⟩, hne⟩⟩
  have hpairs : P_good.card * (P_good.card - 1) ≤ ∑ cj ∈ B, degB cj * (degB cj - 1) := by
    rw [show P_good.card * (P_good.card - 1) = P_good.offDiag.card by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hsum_deg : ∑ cj ∈ B, degB cj ≤ P_good.card * (M * (L / p_min + 1)) := by
    rw [show ∑ cj ∈ B, degB cj =
        ∑ p ∈ P_good, (B.filter fun cj ↦ (p : ℤ) ∣ cj.1 + (cj.2 : ℤ) * d).card by
      simp only [degB, Finset.card_filter]; exact Finset.sum_comm]
    exact (Finset.sum_le_sum fun p hp ↦ hdeg_p p hp).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hupper : ∑ cj ∈ B, degB cj * (degB cj - 1) ≤ K * ∑ cj ∈ B, degB cj := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun cj hcj ↦
      (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans (Nat.mul_le_mul_right _ (hcap_B cj hcj))
  have hsub_le : P_good.card - 1 ≤ K * (M * (L / p_min + 1)) :=
    Nat.le_of_mul_le_mul_left (hpairs.trans (hupper.trans
      ((Nat.mul_le_mul_left K hsum_deg).trans_eq (by ring)))) (by omega)
  have hexp : K * (M * (L / p_min + 1)) = K * (M * (L / p_min)) + K * M := by ring
  exact (Nat.mul_le_mul_right p_min
    (by omega : P.card - K - 1 - K * M ≤ K * (M * (L / p_min)))).trans
    ((show K * (M * (L / p_min)) * p_min = K * (M * ((L / p_min) * p_min)) by ring).trans_le
      (Nat.mul_le_mul_left K (Nat.mul_le_mul_left M (Nat.div_mul_le_self L p_min))))

private theorem fiberAP_partialLinearSpace_bound {M L p_min H K : ℕ} {F : Finset ℤ} {d : ℤ}
    {P : Finset ℕ}
    (hF_pos : 1 ≤ F.card) (hF_le : F.card ≤ M) (hp_min_pos : 0 < p_min)
    (hd_ne : d ≠ 0) (hd_le : d.natAbs ≤ H)
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_ge : ∀ p ∈ P, p_min ≤ p)
    (hval : ∀ c ∈ F, ∀ j < L, 0 < c + (j : ℤ) * d ∧ c + (j : ℤ) * d ≤ H)
    (hcap : ∀ m : ℕ, 0 < m → m ≤ H → (P.filter fun p ↦ p ∣ m).card ≤ K)
    (hcov : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ∃ c ∈ F, ∃ j < L, (p : ℤ) ∣ c + (j : ℤ) * d ∧ (q : ℤ) ∣ c + (j : ℤ) * d) :
    p_min ^ 2 < L ∨
      ∃ V' E : ℕ, P.card - K ≤ V' ∧ V' ≤ P.card ∧
        V'.choose 2 ≤ M * E ∧
        4 * E ^ 2 ≤ 2 * V' * K * E + V' ^ 3 * (L / p_min + 1) ^ 2 := by
  classical
  by_cases hLbig : p_min ^ 2 < L
  · exact Or.inl hLbig
  right
  set P_bad := P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ d
  have hbad_le : P_bad.card ≤ K :=
    (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1, Int.ofNat_dvd_left.mp (Finset.mem_filter.mp hp).2⟩).trans
      (hcap d.natAbs (Int.natAbs_pos.mpr hd_ne) hd_le)
  set P_good := P \ P_bad
  have hgood_lo : P.card - K ≤ P_good.card := by
    have : P_good.card + P_bad.card = P.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P)
    omega
  have hgood_hi : P_good.card ≤ P.card := Finset.card_le_card Finset.sdiff_subset
  let pts : ℤ → ℕ → Finset ℕ := fun c j ↦ P_good.filter fun (p : ℕ) ↦ (p : ℤ) ∣ c + (j : ℤ) * d
  let Ef : ℤ → ℕ := fun c ↦ ∑ j ∈ Finset.range L, (pts c j).card.choose 2
  have hsum_Ef : P_good.card.choose 2 ≤ ∑ c ∈ F, Ef c := by
    have hsub : P_good.offDiag ⊆
        (F ×ˢ Finset.range L).biUnion fun cj ↦ (pts cj.1 cj.2).offDiag := fun pq hpq ↦ by
      rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
      obtain ⟨c, hc, j, hj, hpj, hqj⟩ := hcov pq.1 (Finset.mem_sdiff.mp hp).1
        pq.2 (Finset.mem_sdiff.mp hq).1 hne
      exact Finset.mem_biUnion.mpr ⟨(c, j), Finset.mem_product.mpr ⟨hc, Finset.mem_range.mpr hj⟩,
        Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hp, hpj⟩,
          Finset.mem_filter.mpr ⟨hq, hqj⟩, hne⟩⟩
    have h2 : 2 * P_good.card.choose 2 ≤ 2 * ∑ c ∈ F, Ef c := by
      calc 2 * P_good.card.choose 2 = P_good.offDiag.card := by
            rw [Finset.offDiag_card, two_mul_choose_two, Nat.mul_sub_left_distrib, mul_one]
        _ ≤ ∑ cj ∈ F ×ˢ Finset.range L, (pts cj.1 cj.2).offDiag.card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = ∑ c ∈ F, ∑ j ∈ Finset.range L, 2 * (pts c j).card.choose 2 := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.offDiag_card, two_mul_choose_two, Nat.mul_sub_left_distrib, mul_one]
        _ = 2 * ∑ c ∈ F, Ef c := by
            simp only [Ef, ← Finset.mul_sum]
    omega
  obtain ⟨c, hcF, hc_max⟩ := Finset.exists_max_image F Ef (Finset.card_pos.mp hF_pos)
  have hME : P_good.card.choose 2 ≤ M * Ef c :=
    hsum_Ef.trans ((Finset.sum_le_sum fun c' hc' ↦ hc_max c' hc').trans
      (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hF_le))
  have hpls : ∀ j₁ ∈ Finset.range L, ∀ j₂ ∈ Finset.range L, j₁ ≠ j₂ →
      (pts c j₁ ∩ pts c j₂).card ≤ 1 := by
    intro j₁ hj₁ j₂ hj₂ hne
    by_contra hgt
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (pts c j₁ ∩ pts c j₂).card)
    have hdiv_diff : ∀ r ∈ pts c j₁ ∩ pts c j₂, r ∈ P ∧ r ∣ ((j₁ : ℤ) - (j₂ : ℤ)).natAbs := by
      intro r hr
      have hr1 := Finset.mem_filter.mp (Finset.mem_inter.mp hr).1
      have hr2 := Finset.mem_filter.mp (Finset.mem_inter.mp hr).2
      have hrP := (Finset.mem_sdiff.mp hr1.1).1
      have hr_ndvd : ¬ (r : ℤ) ∣ d := fun h ↦
        (Finset.mem_sdiff.mp hr1.1).2 (Finset.mem_filter.mpr ⟨hrP, h⟩)
      have hdiff : (r : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * d := by
        rw [show ((j₁ : ℤ) - (j₂ : ℤ)) * d = (c + (j₁ : ℤ) * d) - (c + (j₂ : ℤ) * d) by ring]
        exact dvd_sub hr1.2 hr2.2
      exact ⟨hrP, Int.ofNat_dvd_left.mp
        (((Nat.prime_iff_prime_int.mp (hP_prime r hrP)).dvd_or_dvd hdiff).resolve_right hr_ndvd)⟩
    obtain ⟨hpP, hp_dvd⟩ := hdiv_diff p hp; obtain ⟨hqP, hq_dvd⟩ := hdiv_diff q hq
    have hcop := (Nat.coprime_primes (hP_prime p hpP) (hP_prime q hqP)).mpr hpq
    have hpq_le : p * q ≤ ((j₁ : ℤ) - (j₂ : ℤ)).natAbs :=
      Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd)
    have hlt_L : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs < L := by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
    have hpq_ge : p_min ^ 2 ≤ p * q := by rw [sq]; exact Nat.mul_le_mul (hP_ge p hpP) (hP_ge q hqP)
    omega
  have hdeg : ∀ p ∈ P_good, ((Finset.range L).filter fun j ↦ p ∈ pts c j).card ≤ L / p_min + 1 := by
    intro p hp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hndvd : ¬ (p : ℤ) ∣ d := fun h ↦
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpP, h⟩)
    have hEq : ((Finset.range L).filter fun j ↦ p ∈ pts c j) =
        ((Finset.range L).filter fun (j : ℕ) ↦ (p : ℤ) ∣ c + (j : ℤ) * d) := by
      ext j; simp only [pts, Finset.mem_filter]; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, hp, h2⟩⟩
    rw [hEq]
    exact card_ap_multiples_le (hP_prime p hpP) (hP_ge p hpP) hp_min_pos hndvd
  have hcap_pts : ∀ j ∈ Finset.range L, (pts c j).card ≤ K := fun j hj ↦ by
    have hv := hval c hcF j (Finset.mem_range.mp hj)
    refine (Finset.card_le_card (t := P.filter fun p ↦ p ∣ (c + (j : ℤ) * d).natAbs)
      fun p hp ↦ ?_).trans (hcap _ (by omega) (by omega))
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1,
      Int.ofNat_dvd_left.mp (Finset.mem_filter.mp hp).2⟩
  exact ⟨P_good.card, Ef c, hgood_lo, hgood_hi, hME,
    partialLinearSpace_weighted_ineq (pts c) (fun _ _ ↦ Finset.filter_subset _ P_good)
      hpls hdeg hcap_pts⟩

private theorem pls_elim_real {M L p_min K V' E : ℕ} {η : ℝ}
    (hM1 : 1 ≤ M) (hV2 : 2 ≤ V') (hη1 : η < 1)
    (hMK : (M : ℝ) * (K : ℝ) ≤ η * ((V' : ℝ) - 1))
    (hME : V'.choose 2 ≤ M * E)
    (hpls : 4 * E ^ 2 ≤ 2 * V' * K * E + V' ^ 3 * (L / p_min + 1) ^ 2) :
    (Real.sqrt (1 - η) * (((V' : ℝ) - 1) / Real.sqrt (V' : ℝ)) - (M : ℝ)) * (p_min : ℝ) ≤
      (M : ℝ) * (L : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hV_pos : (0 : ℝ) < (V' : ℝ) := by exact_mod_cast (by omega : 0 < V')
  have h2V : (2 : ℝ) ≤ (V' : ℝ) := by exact_mod_cast hV2
  have hME_real : (V' : ℝ) * ((V' : ℝ) - 1) ≤ 2 * (M : ℝ) * (E : ℝ) := by
    have h2 : V' * (V' - 1) ≤ 2 * (M * E) := by
      rw [← two_mul_choose_two]; exact Nat.mul_le_mul_left 2 hME
    have h2R : (V' : ℝ) * ((V' - 1 : ℕ) : ℝ) ≤ 2 * ((M : ℝ) * (E : ℝ)) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega : 1 ≤ V'), Nat.cast_one] at h2R; linarith
  have hpls_real : 4 * (E : ℝ) ^ 2 ≤
      2 * (V' : ℝ) * (K : ℝ) * (E : ℝ) + (V' : ℝ) ^ 3 * (((L / p_min : ℕ) : ℝ) + 1) ^ 2 := by
    exact_mod_cast hpls
  have h2VK_le : 2 * (V' : ℝ) * (K : ℝ) ≤ 4 * η * (E : ℝ) := by
    have h1 : 2 * (V' : ℝ) * ((M : ℝ) * (K : ℝ)) ≤ 2 * η * ((V' : ℝ) * ((V' : ℝ) - 1)) := by
      have := mul_le_mul_of_nonneg_left hMK (by positivity : (0 : ℝ) ≤ 2 * (V' : ℝ)); linarith
    have h2 : 2 * (V' : ℝ) * ((M : ℝ) * (K : ℝ)) ≤ 2 * η * (2 * (M : ℝ) * (E : ℝ)) := by
      have hη0 : 0 ≤ η := by
        by_contra hneg; push Not at hneg
        have : (M : ℝ) * (K : ℝ) < 0 := hMK.trans_lt (mul_neg_of_neg_of_pos hneg (by linarith))
        linarith [show (0 : ℝ) ≤ (M : ℝ) * (K : ℝ) by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_left hME_real (by positivity))
    exact le_of_mul_le_mul_left (show (M : ℝ) * (2 * (V' : ℝ) * (K : ℝ)) ≤
      (M : ℝ) * (4 * η * (E : ℝ)) by linarith) hM_pos
  have h41 : 4 * (1 - η) * (E : ℝ) ^ 2 ≤ (V' : ℝ) ^ 3 * (((L / p_min : ℕ) : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2VK_le (Nat.cast_nonneg E); linarith
  have hsq : (1 - η) * ((V' : ℝ) - 1) ^ 2 ≤
      (V' : ℝ) * ((M : ℝ) * (((L / p_min : ℕ) : ℝ) + 1)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by nlinarith) hME_real 2)
      (by linarith : 0 ≤ 1 - η)
    have h3 : (1 - η) * ((V' : ℝ) * ((V' : ℝ) - 1)) ^ 2 ≤
        (M : ℝ) ^ 2 * ((V' : ℝ) ^ 3 * (((L / p_min : ℕ) : ℝ) + 1) ^ 2) :=
      h1.trans ((by ring : (1 - η) * (2 * (M : ℝ) * (E : ℝ)) ^ 2 =
        (M : ℝ) ^ 2 * (4 * (1 - η) * (E : ℝ) ^ 2)).trans_le
        (mul_le_mul_of_nonneg_left h41 (by positivity)))
    exact le_of_mul_le_mul_left (show (V' : ℝ) ^ 2 * ((1 - η) * ((V' : ℝ) - 1) ^ 2) ≤
      (V' : ℝ) ^ 2 * ((V' : ℝ) * ((M : ℝ) * (((L / p_min : ℕ) : ℝ) + 1)) ^ 2) by linarith)
      (by positivity : (0 : ℝ) < (V' : ℝ) ^ 2)
  have hsqrt : Real.sqrt (1 - η) * ((V' : ℝ) - 1) ≤
      Real.sqrt (V' : ℝ) * ((M : ℝ) * (((L / p_min : ℕ) : ℝ) + 1)) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (by linarith : 0 ≤ 1 - η), Real.sqrt_sq (by linarith),
      Real.sqrt_mul hV_pos.le, Real.sqrt_sq (by positivity)] at h1
  have hdiv : Real.sqrt (1 - η) * (((V' : ℝ) - 1) / Real.sqrt (V' : ℝ)) ≤
      (M : ℝ) * (((L / p_min : ℕ) : ℝ) + 1) := by
    rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hV_pos)]; linarith
  have hdiv_le : ((L / p_min : ℕ) : ℝ) * (p_min : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self L p_min
  have hmul_p := mul_le_mul_of_nonneg_right (show
    Real.sqrt (1 - η) * (((V' : ℝ) - 1) / Real.sqrt (V' : ℝ)) - (M : ℝ) ≤
      (M : ℝ) * ((L / p_min : ℕ) : ℝ) by linarith) (Nat.cast_nonneg p_min)
  exact hmul_p.trans ((by ring : (M : ℝ) * ((L / p_min : ℕ) : ℝ) * (p_min : ℝ) =
    (M : ℝ) * (((L / p_min : ℕ) : ℝ) * (p_min : ℝ))).trans_le
    (mul_le_mul_of_nonneg_left hdiv_le hM_pos.le))

private theorem sqrt_rpow_eq {x e : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ e) = x ^ (e / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; ring_nf

private theorem fiberAP_pairCover_real_step {n V K M L p_min : ℕ} {α c C_K : ℝ}
    (hn : 4 ≤ n) (hc : c < 1 / 3) (hCK : 0 < C_K)
    (hpmin : (2 : ℝ) / 3 * Real.sqrt (n : ℝ) < (p_min : ℝ))
    (hK_le : (K : ℝ) ≤ C_K * (n : ℝ) ^ α / Real.log (n : ℝ))
    (hgap : ((1 - 3 * c) / 12) * C_K * (3 / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤
      (V : ℝ) - (K : ℝ) - 1 - (K : ℝ) * (M : ℝ))
    (hpc : (V - K - 1 - K * M) * p_min ≤ K * (M * L)) :
    ((1 - 3 * c) / 12) * (n : ℝ) ^ (1 - α) ≤ (M : ℝ) * (L : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h13c_pos : 0 < 1 - 3 * c := by linarith
  have hpc_real : ((V - K - 1 - K * M : ℕ) : ℝ) * (p_min : ℝ) ≤
      (K : ℝ) * ((M : ℝ) * (L : ℝ)) := by exact_mod_cast hpc
  have hsub_nn : 0 ≤ (V : ℝ) - (K : ℝ) - 1 - (K : ℝ) * (M : ℝ) := le_trans (by positivity) hgap
  have hsub_cast : (V : ℝ) - (K : ℝ) - 1 - (K : ℝ) * (M : ℝ) =
      ((V - K - 1 - K * M : ℕ) : ℝ) := by
    have hle_nat : K + 1 + K * M ≤ V := by
      have : (K : ℝ) + 1 + (K : ℝ) * (M : ℝ) ≤ (V : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_mul, Nat.cast_one]
  have hLHS : ((1 - 3 * c) / 12) * C_K * ((n : ℝ) / Real.log (n : ℝ)) ≤
      ((V - K - 1 - K * M : ℕ) : ℝ) * (p_min : ℝ) := by
    rw [← hsub_cast]
    have h1 := mul_le_mul hgap hpmin.le (by positivity) hsub_nn
    rw [show ((1 - 3 * c) / 12) * C_K * (3 / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) *
        ((2 : ℝ) / 3 * Real.sqrt (n : ℝ)) =
        ((1 - 3 * c) / 12) * C_K *
          ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / Real.log (n : ℝ)) by ring,
      Real.mul_self_sqrt hn_pos.le] at h1
    exact h1
  have hRHS : (K : ℝ) * ((M : ℝ) * (L : ℝ)) ≤
      C_K * ((n : ℝ) ^ α / Real.log (n : ℝ)) * ((M : ℝ) * (L : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith [show C_K * (n : ℝ) ^ α / Real.log (n : ℝ) =
      C_K * ((n : ℝ) ^ α / Real.log (n : ℝ)) by ring]) (by positivity)
  have hmul := mul_le_mul_of_nonneg_right (hLHS.trans (hpc_real.trans hRHS)) hlogn_pos.le
  rw [show ((1 - 3 * c) / 12) * C_K * ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
      C_K * (((1 - 3 * c) / 12) * (n : ℝ)) by field_simp,
    show C_K * ((n : ℝ) ^ α / Real.log (n : ℝ)) * ((M : ℝ) * (L : ℝ)) * Real.log (n : ℝ) =
      C_K * ((n : ℝ) ^ α * ((M : ℝ) * (L : ℝ))) by field_simp] at hmul
  have hcancel := le_of_mul_le_mul_left hmul hCK
  rw [Real.rpow_sub hn_pos, Real.rpow_one, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos hn_pos α)]
  linarith

private theorem fiberAP_pls_real_step {n M L p_min K V' E : ℕ} {η s κ κ' : ℝ}
    (hn : 4 ≤ n) (hM1 : 1 ≤ M) (hV2 : 2 ≤ V') (hη1 : η < 1) (hs : 0 < s)
    (hκ'_eq : κ' = Real.sqrt ((1 - η) * s * (4 / 9)))
    (hpmin_gt : (2 : ℝ) / 3 * Real.sqrt (n : ℝ) < (p_min : ℝ))
    (hVm2_ge : s * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (V' : ℝ) - 2)
    (hMK_eta : (M : ℝ) * (K : ℝ) ≤ η * ((V' : ℝ) - 1))
    (hME : V'.choose 2 ≤ M * E)
    (hpls : 4 * E ^ 2 ≤ 2 * V' * K * E + V' ^ 3 * (L / p_min + 1) ^ 2)
    (hMp_le : (M : ℝ) * (p_min : ℝ) ≤
      (κ' - κ) * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ))) :
    κ * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) ≤ (M : ℝ) * (L : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1mη_pos : 0 < 1 - η := by linarith
  have h2V : (2 : ℝ) ≤ (V' : ℝ) := by exact_mod_cast hV2
  have helim := pls_elim_real hM1 hV2 hη1 hMK_eta hME hpls
  have hVm2_le : Real.sqrt ((V' : ℝ) - 2) ≤ ((V' : ℝ) - 1) / Real.sqrt (V' : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)), ← Real.sqrt_mul (by linarith)]
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have hsqV : Real.sqrt (s * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) ≤
      ((V' : ℝ) - 1) / Real.sqrt (V' : ℝ) :=
    (Real.sqrt_le_sqrt hVm2_ge).trans hVm2_le
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsqV (Real.sqrt_nonneg (1 - η)))
    hpmin_gt.le (by positivity) (mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (by linarith) (Real.sqrt_nonneg _)))
  have hsimp : Real.sqrt (1 - η) *
      Real.sqrt (s * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) * ((2 : ℝ) / 3 * Real.sqrt (n : ℝ)) =
      κ' * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) := by
    rw [hκ'_eq, Real.sqrt_div (by positivity), Real.sqrt_mul hs.le,
      Real.sqrt_mul (by positivity : 0 ≤ (1 - η) * s), Real.sqrt_mul h1mη_pos.le,
      show Real.sqrt (4 / 9) = (2 : ℝ) / 3 by
        rw [show (4 / 9 : ℝ) = ((2 : ℝ) / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hpow34 : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      norm_num
    calc Real.sqrt (1 - η) * (Real.sqrt s * Real.sqrt (Real.sqrt (n : ℝ)) /
          Real.sqrt (Real.log (n : ℝ))) * ((2 : ℝ) / 3 * Real.sqrt (n : ℝ))
        = Real.sqrt (1 - η) * Real.sqrt s * ((2 : ℝ) / 3) *
          (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) /
          Real.sqrt (Real.log (n : ℝ)) := by ring
      _ = Real.sqrt (1 - η) * Real.sqrt s * ((2 : ℝ) / 3) *
          (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) := by rw [hpow34]
  have hterm1 : κ' * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) ≤
      Real.sqrt (1 - η) * (((V' : ℝ) - 1) / Real.sqrt (V' : ℝ)) * (p_min : ℝ) := by linarith
  have hdiff : κ' * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) -
      (κ' - κ) * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) =
      κ * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) := by ring
  linarith

private theorem fiberAP_master_pointwise {n M L : ℕ} {F : Finset ℤ} {d : ℤ}
    {α c γ C_K η t κ κ' : ℝ}
    (hn16 : 16 ≤ n) (hc₀ : 0 ≤ c) (hc : c < 1 / 3) (hCK_pos : 0 < C_K)
    (hη_pos : 0 < η) (hη_lt1 : η < 1) (ht_pos : 0 < t) (h2γt_pos : 0 < 2 * γ - t)
    (hκ₀ : 0 < κ) (hκ'_eq : κ' = Real.sqrt ((1 - η) * (2 * γ - t) * (4 / 9)))
    (hmargin1 : 0 < η * (2 * γ) - c * C_K)
    (hpc_exact : 0 < (2 * γ - c * C_K) - ((1 - 3 * c) / 12) * C_K * (3 / 2))
    (hV_band : γ * Real.sqrt (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) ≤
      ((scaledPrimeBand (2 / 3) (Real.sqrt (n : ℝ))).card : ℝ))
    (hcap_n : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
      ((scaledPrimeBand (2 / 3) ((n : ℝ) ^ ((1 : ℝ) / 2))).filter fun p ↦ p ∣ m).card ≤
        ⌊C_K * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊)
    (hKs_t : (n : ℝ) ^ α < (t / (2 * C_K)) * (n : ℝ) ^ ((1 : ℝ) / 2))
    (hKs_m : (n : ℝ) ^ α < ((η * (2 * γ) - c * C_K) / (2 * η * C_K + 1)) * (n : ℝ) ^ ((1 : ℝ) / 2))
    (hKs_pc : (n : ℝ) ^ α <
      (((2 * γ - c * C_K) - ((1 - 3 * c) / 12) * C_K * (3 / 2)) / (2 * C_K)) *
        (n : ℝ) ^ ((1 : ℝ) / 2))
    (hlogs_t : Real.log (n : ℝ) ≤ (t / 4) * Real.sqrt (n : ℝ))
    (hlogs_m : Real.log (n : ℝ) ≤ ((η * (2 * γ) - c * C_K) / (4 * η + 1)) * Real.sqrt (n : ℝ))
    (hlogs_pc : Real.log (n : ℝ) ≤
      (((2 * γ - c * C_K) - ((1 - 3 * c) / 12) * C_K * (3 / 2)) / 4) * Real.sqrt (n : ℝ))
    (hL2 : (n : ℝ) ^ ((3 : ℝ) / 4) < ((4 / 9) / (κ + 1)) * (n : ℝ) ^ (1 : ℝ))
    (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hlogpc : κ / ((1 - 3 * c) / 12) ≤ Real.sqrt (Real.log (n : ℝ)))
    (hMvV : 1 / 4 < α →
      c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) * Real.sqrt (Real.log (n : ℝ)) ≤
        (κ' - κ) * (n : ℝ) ^ ((1 : ℝ) / 4))
    (hF_pos : 1 ≤ F.card) (hF_le : F.card ≤ M)
    (hM_le : (M : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 2 - α))
    (hd_ne : d ≠ 0) (hd_le : (d.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α))
    (hval : ∀ b ∈ F, ∀ j < L, 0 < b + (j : ℤ) * d ∧
      ((b + (j : ℤ) * d : ℤ) : ℝ) ≤ Real.exp ((n : ℝ) ^ α))
    (hcov_all : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ b ∈ F, ∃ j < L, (m : ℤ) ∣ b + (j : ℤ) * d) :
    ((1 - 3 * c) / 12) * (n : ℝ) ^ (1 - α) ≤ (M : ℝ) * (L : ℝ) ∧
    κ * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) ≤ (M : ℝ) * (L : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hM_pos : 1 ≤ M := le_trans hF_pos hF_le
  have h13c_pos : 0 < 1 - 3 * c := by linarith
  set P := scaledPrimeBand (2 / 3) (Real.sqrt (n : ℝ))
  set p_min := ⌊(2 : ℝ) / 3 * Real.sqrt (n : ℝ)⌋₊ + 1
  set H := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  set K := ⌊C_K * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  have hp_min_gt : (2 : ℝ) / 3 * Real.sqrt (n : ℝ) < (p_min : ℝ) := by
    dsimp only [p_min]; exact_mod_cast Nat.lt_floor_add_one _
  have hp_min_pos : 0 < p_min := Nat.succ_pos _
  have hP_ge : ∀ p ∈ P, p_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hV_ge : 2 * γ * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (P.card : ℝ) := by
    rw [Real.log_sqrt hn_pos.le] at hV_band
    have : γ * Real.sqrt (n : ℝ) / (Real.log (n : ℝ) / 2) =
        2 * γ * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith
  have hK_le : (K : ℝ) ≤ C_K * (n : ℝ) ^ α / Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hd_leH : d.natAbs ≤ H := Nat.le_floor hd_le
  have hvalH : ∀ b ∈ F, ∀ j < L, 0 < b + (j : ℤ) * d ∧ b + (j : ℤ) * d ≤ H := fun b hb j hj ↦ by
    obtain ⟨hp, hle⟩ := hval b hb j hj
    have hnat : (b + (j : ℤ) * d).natAbs ≤ H := Nat.le_floor (by
      have hcast : ((b + (j : ℤ) * d).natAbs : ℝ) = ((b + (j : ℤ) * d : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp.le]
      rw [hcast]; exact hle)
    exact ⟨hp, by omega⟩
  have hcapH : ∀ m : ℕ, 0 < m → m ≤ H → (P.filter fun p ↦ p ∣ m).card ≤ K := fun m hm1 hmH ↦ by
    have hm_le : (m : ℝ) ≤ Real.exp ((n : ℝ) ^ α) :=
      (Nat.cast_le.mpr hmH).trans (Nat.floor_le (Real.exp_nonneg _))
    simpa only [P, Real.sqrt_eq_rpow] using hcap_n m hm1 hm_le
  have hcovP : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ∃ b ∈ F, ∃ j < L, (p : ℤ) ∣ b + (j : ℤ) * d ∧ (q : ℤ) ∣ b + (j : ℤ) * d :=
    fun p hp q hq _ ↦ by
      have hp_pr := mem_scaledPrimeBand_prime hp; have hq_pr := mem_scaledPrimeBand_prime hq
      have hpq_le : p * q ≤ n := by
        exact_mod_cast (show ((p * q : ℕ) : ℝ) ≤ (n : ℝ) by
          rw [Nat.cast_mul]
          exact (mul_le_mul (mem_scaledPrimeBand_le (Real.sqrt_nonneg _) hp)
            (mem_scaledPrimeBand_le (Real.sqrt_nonneg _) hq) (Nat.cast_nonneg _)
            (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn_pos.le))
      obtain ⟨b, hb, j, hj, hdvd⟩ := hcov_all (p * q) (Nat.mul_pos hp_pr.pos hq_pr.pos) hpq_le
      exact ⟨b, hb, j, hj, dvd_trans (by exact_mod_cast dvd_mul_right p q) hdvd,
        dvd_trans (by exact_mod_cast dvd_mul_left q p) hdvd⟩
  have hKM_bd : (M : ℝ) * (K : ℝ) ≤ c * C_K * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
    have h1 := mul_le_mul hM_le hK_le (Nat.cast_nonneg K) (by positivity)
    have h2 : c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) * (C_K * (n : ℝ) ^ α / Real.log (n : ℝ)) =
        c * C_K * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
      calc c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) * (C_K * (n : ℝ) ^ α / Real.log (n : ℝ))
          = c * C_K * ((n : ℝ) ^ ((1 : ℝ) / 2 - α) * (n : ℝ) ^ α) / Real.log (n : ℝ) := by ring
        _ = c * C_K * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
            rw [← Real.rpow_add hn_pos, sub_add_cancel, ← Real.sqrt_eq_rpow]
    linarith
  have hPC_bound : ((1 - 3 * c) / 12) * (n : ℝ) ^ (1 - α) ≤ (M : ℝ) * (L : ℝ) := by
    have hpc := fiberAP_pairCover_bound hF_le hp_min_pos hd_ne hd_leH
      (fun _ hp ↦ mem_scaledPrimeBand_prime hp) hP_ge hvalH hcapH hcovP
    set Δ := (2 * γ - c * C_K) - ((1 - 3 * c) / 12) * C_K * (3 / 2)
    have hK_bd : (K : ℝ) ≤ (Δ / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
      rw [← Real.sqrt_eq_rpow] at hKs_pc
      have h2 := mul_lt_mul_of_pos_left hKs_pc hCK_pos
      rw [show C_K * (Δ / (2 * C_K) * Real.sqrt (n : ℝ)) = (Δ / 2) * Real.sqrt (n : ℝ) by
        field_simp] at h2
      exact hK_le.trans (div_le_div_of_nonneg_right h2.le hlogn_pos.le)
    have h1_bd : (1 : ℝ) ≤ (Δ / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) :=
      (le_div_iff₀ hlogn_pos).mpr (by linarith)
    have hrem : 0 ≤ (Δ / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by positivity
    have hgap_pc : ((1 - 3 * c) / 12) * C_K * (3 / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤
        (P.card : ℝ) - (K : ℝ) - 1 - (K : ℝ) * (M : ℝ) := by
      have hid : 2 * γ * Real.sqrt (n : ℝ) / Real.log (n : ℝ) -
          c * C_K * Real.sqrt (n : ℝ) / Real.log (n : ℝ) -
          (Δ / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) -
          (Δ / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) =
          ((1 - 3 * c) / 12) * C_K * (3 / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) +
          (Δ / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by dsimp only [Δ]; ring
      linarith
    exact fiberAP_pairCover_real_step (by omega) hc hCK_pos hp_min_gt hK_le hgap_pc hpc
  refine ⟨hPC_bound, ?_⟩
  by_cases hα4 : α ≤ 1 / 4
  · refine le_trans ?_ hPC_bound
    have hpow_le : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (n : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hlogn_pos)]
    have h1 := mul_le_mul_of_nonneg_left hlogpc (by positivity : 0 ≤ (1 - 3 * c) / 12)
    rw [mul_div_cancel₀ _ (by positivity : (1 - 3 * c) / 12 ≠ 0)] at h1
    linarith [mul_le_mul hpow_le h1 (by positivity) (by positivity)]
  · have hα_gt : 1 / 4 < α := by linarith
    rcases fiberAP_partialLinearSpace_bound hF_pos hF_le hp_min_pos hd_ne hd_leH
      (fun _ hp ↦ mem_scaledPrimeBand_prime hp) hP_ge hvalH hcapH hcovP with hLbig | hPLS
    · have hML_ge : (4 / 9 : ℝ) * (n : ℝ) ≤ (M : ℝ) * (L : ℝ) := by
        have h1 : (p_min : ℝ) ^ 2 < (L : ℝ) := by exact_mod_cast hLbig
        have h2 : (4 / 9 : ℝ) * (n : ℝ) < (p_min : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ hp_min_gt (by positivity) (by decide : 2 ≠ 0)
          rw [mul_pow, Real.sq_sqrt hn_pos.le] at this; linarith only [this]
        have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        exact (h2.le.trans h1.le).trans (le_mul_of_one_le_left (Nat.cast_nonneg L) hM1R)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1
      have hdiv_le : κ * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) ≤
          κ * (n : ℝ) ^ ((3 : ℝ) / 4) := div_le_self (by positivity) hsq1
      have h2 := mul_lt_mul_of_pos_left hL2 (by positivity : (0 : ℝ) < κ + 1)
      rw [Real.rpow_one, show (κ + 1) * ((4 / 9) / (κ + 1) * (n : ℝ)) =
        (4 / 9 : ℝ) * (n : ℝ) by field_simp] at h2
      have h3 : κ * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (κ + 1) * (n : ℝ) ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (by linarith only) (Real.rpow_nonneg hn_pos.le ((3 : ℝ) / 4))
      linarith only [hdiv_le, h3, h2, hML_ge]
    · obtain ⟨V', E, hV'_lo, _, hME, hpls_ineq⟩ := hPLS
      have hK_bd_t : (K : ℝ) ≤ (t / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
        rw [← Real.sqrt_eq_rpow] at hKs_t
        have h2 := mul_lt_mul_of_pos_left hKs_t hCK_pos
        rw [show C_K * (t / (2 * C_K) * Real.sqrt (n : ℝ)) = (t / 2) * Real.sqrt (n : ℝ) by
          field_simp] at h2
        exact hK_le.trans (div_le_div_of_nonneg_right h2.le hlogn_pos.le)
      have h1_bd_t : (1 : ℝ) ≤ (t / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) :=
        (le_div_iff₀ hlogn_pos).mpr (by linarith)
      have hV'_ge : (P.card : ℝ) - (K : ℝ) ≤ (V' : ℝ) := by
        by_cases hPK : K ≤ P.card
        · have h1 : ((P.card - K : ℕ) : ℝ) ≤ (V' : ℝ) := by exact_mod_cast hV'_lo
          rw [Nat.cast_sub hPK] at h1; exact h1
        · have : t / 2 < 2 * γ := by linarith
          have hKP : (K : ℝ) < (P.card : ℝ) := by
            have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this
              (Real.sqrt_pos.mpr hn_pos)) hlogn_pos
            linarith
          exact (hPK (by exact_mod_cast hKP.le)).elim
      have hVm2_ge : (2 * γ - t) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (V' : ℝ) - 2 := by
        have : (2 * γ - t) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) =
            2 * γ * Real.sqrt (n : ℝ) / Real.log (n : ℝ) -
            (t / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) -
            2 * ((t / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) := by ring
        linarith
      have hV2 : 2 ≤ V' := by
        have : 0 ≤ (2 * γ - t) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by positivity
        exact_mod_cast (show (2 : ℝ) ≤ (V' : ℝ) by linarith)
      have hMK_eta : (M : ℝ) * (K : ℝ) ≤ η * ((V' : ℝ) - 1) := by
        set Δm := η * (2 * γ) - c * C_K
        have hK_m : η * (K : ℝ) ≤ (Δm / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
          rw [← Real.sqrt_eq_rpow] at hKs_m
          have h3 : (η * C_K) * (Δm / (2 * η * C_K + 1)) ≤ Δm / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hmargin1]
          have h4 : η * C_K * (n : ℝ) ^ α ≤ (Δm / 2) * Real.sqrt (n : ℝ) := by
            have ha := (mul_lt_mul_of_pos_left hKs_m (by positivity : 0 < η * C_K)).le
            rw [← mul_assoc] at ha; exact ha.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
          refine (mul_le_mul_of_nonneg_left hK_le hη_pos.le).trans ?_
          rw [show η * (C_K * (n : ℝ) ^ α / Real.log (n : ℝ)) =
            (η * C_K * (n : ℝ) ^ α) / Real.log (n : ℝ) by ring]
          exact div_le_div_of_nonneg_right h4 hlogn_pos.le
        have h1_m : η ≤ (Δm / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
          have h4 : η * (Δm / (4 * η + 1)) ≤ Δm / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hmargin1]
          have ha := mul_le_mul_of_nonneg_left hlogs_m hη_pos.le
          rw [← mul_assoc] at ha
          exact (le_div_iff₀ hlogn_pos).mpr
            (ha.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
        have hrem : 0 ≤ (Δm / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by positivity
        have hid : η * (2 * γ * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) -
            (Δm / 2) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) -
            (Δm / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) =
            c * C_K * Real.sqrt (n : ℝ) / Real.log (n : ℝ) +
            (Δm / 4) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by dsimp only [Δm]; ring
        have hηV := mul_le_mul_of_nonneg_left hV_ge hη_pos.le
        have hηV' : η * ((P.card : ℝ) - (K : ℝ) - 1) ≤ η * ((V' : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
        linarith
      have hMp_le : (M : ℝ) * (p_min : ℝ) ≤
          (κ' - κ) * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) := by
        have hp_le : (p_min : ℝ) ≤ Real.sqrt (n : ℝ) := by
          have hp_lt : (p_min : ℝ) ≤ (2 : ℝ) / 3 * Real.sqrt (n : ℝ) + 1 := by
            dsimp only [p_min]
            have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) / 3 * Real.sqrt (n : ℝ))
            push_cast; linarith
          have hsq4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            rw [show (4 : ℝ) = Real.sqrt 16 by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by exact_mod_cast hn16)
          linarith
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hlogn_pos)]
        have h1 : (M : ℝ) * (p_min : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
            c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (n : ℝ) := by
          have := mul_le_mul hM_le hp_le (Nat.cast_nonneg p_min) (by positivity)
          linarith [mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg (Real.log (n : ℝ)))]
        have h2 := mul_le_mul_of_nonneg_right (hMvV hα_gt) (Real.sqrt_nonneg (n : ℝ))
        have h3 : (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
        rw [mul_assoc (κ' - κ), h3] at h2
        exact h1.trans h2
      exact fiberAP_pls_real_step (by omega) hM_pos hV2 hη_lt1 h2γt_pos hκ'_eq hp_min_gt
        hVm2_ge hMK_eta hME hpls_ineq hMp_le

/-- Master asymptotic lower bound for parallel 1D fiber families covering all semiprimes up to `n`:
for any `0 < α < 1 / 2`, `0 ≤ c < 1 / 3`, and `0 < κ` with `κ ^ 2 < (1 - 3 * c) * (8 / 27)`,
eventually as `n → ∞`, every fiber family `(F, L, d)` with `1 ≤ |F| ≤ M ≤ c * n ^ (1 / 2 - α)`
whose terms lie in `(0, exp(n^α)]` and cover all semiprimes `≤ n` satisfies both
`((1 - 3 * c) / 12) * n ^ (1 - α) ≤ M * L` and `κ * n ^ (3 / 4) / √(log n) ≤ M * L`. -/
private theorem eventually_fiberAP_master_lower_bound {α c κ : ℝ}
    (hα₀ : 0 < α) (hα_half : α < 1 / 2) (hc₀ : 0 ≤ c) (hc : c < 1 / 3)
    (hκ₀ : 0 < κ) (hκ : κ ^ 2 < (1 - 3 * c) * (8 / 27)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (M L : ℕ) (F : Finset ℤ) (d : ℤ),
        1 ≤ F.card → F.card ≤ M → 1 ≤ L →
        (M : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) →
        d ≠ 0 → (d.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        (∀ b ∈ F, ∀ j < L, 0 < b + (j : ℤ) * d ∧
          ((b + (j : ℤ) * d : ℤ) : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) →
        (∀ m : ℕ, 1 ≤ m → m ≤ n →
          ∃ b ∈ F, ∃ j < L, (m : ℤ) ∣ b + (j : ℤ) * d) →
        ((1 - 3 * c) / 12) * (n : ℝ) ^ (1 - α) ≤ (M : ℝ) * (L : ℝ) ∧
        κ * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) ≤ (M : ℝ) * (L : ℝ) := by
  have h13c_pos : 0 < 1 - 3 * c := by linarith
  set η_hi : ℝ := 1 - 27 * κ ^ 2 / 8
  have h3c_lt_hi : 3 * c < η_hi := by dsimp only [η_hi]; linarith
  set η : ℝ := (3 * c + η_hi) / 2
  have hη_gt : 3 * c < η := by dsimp only [η]; linarith
  have hη_pos : 0 < η := by linarith
  have hη_lt_hi : η < η_hi := by dsimp only [η]; linarith
  have hη_lt1 : η < 1 := by dsimp only [η, η_hi]; nlinarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have hκ_lt_eta : κ ^ 2 < (1 - η) * (8 / 27) := by dsimp only [η_hi] at hη_lt_hi; linarith
  set gap₁ : ℝ := (2 / 3) * η - 2 * c
  have hgap₁ : 0 < gap₁ := by dsimp only [gap₁]; linarith
  set gap₂ : ℝ := (2 / 3) - (9 / 4) * κ ^ 2 / (1 - η)
  have hgap₂ : 0 < gap₂ := by
    dsimp only [gap₂]; rw [sub_pos, div_lt_iff₀ h1mη_pos]; linarith
  set t : ℝ := min (1 / 12) (min (gap₁ / (2 * (η + c + 1))) (gap₂ / 4))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht_le12 : t ≤ 1 / 12 := min_le_left _ _
  have ht_le1 : t ≤ gap₁ / (2 * (η + c + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le2 : t ≤ gap₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set γ : ℝ := 1 / 3 - t / 2
  set C_K : ℝ := 2 + t
  have hγ_lt : γ < 1 - 2 / 3 := by dsimp only [γ]; linarith
  have h2γ_eq : 2 * γ = 2 / 3 - t := by dsimp only [γ]; ring
  have hCK_gt : 1 / ((1 : ℝ) / 2) < C_K := by dsimp only [C_K]; linarith
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; linarith
  have hmargin1 : 0 < η * (2 * γ) - c * C_K := by
    have hmul : (η + c + 1) * t ≤ gap₁ / 2 := by
      have := (le_div_iff₀ (by linarith : 0 < 2 * (η + c + 1))).mp ht_le1; linarith
    dsimp only [C_K, gap₁] at hmul ⊢; rw [h2γ_eq]; nlinarith
  set κ' : ℝ := Real.sqrt ((1 - η) * (2 * γ - t) * (4 / 9))
  have h2γt_pos : 0 < 2 * γ - t := by rw [h2γ_eq]; linarith
  have hκ_lt_κ' : κ < κ' := by
    have hsq : κ ^ 2 < (1 - η) * (2 * γ - t) * (4 / 9) := by
      rw [h2γ_eq]
      have h1 : (9 / 4) * κ ^ 2 / (1 - η) < 2 / 3 - 2 * t := by
        dsimp only [gap₂] at ht_le2; linarith
      linarith [(div_lt_iff₀ h1mη_pos).mp h1]
    have := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq hκ₀.le] at this
  have hpc_exact : 0 < (2 * γ - c * C_K) - ((1 - 3 * c) / 12) * C_K * (3 / 2) := by
    have hsub : 2 * γ - c * C_K = (2 / 3) * (1 - 3 * c) - (1 + c) * t := by
      rw [h2γ_eq]; dsimp only [C_K]; ring
    have h1 : (1 + c) * t ≤ (1 / 3) * (1 - 3 * c) := by
      have hgap_le : gap₁ ≤ (2 / 3) * (1 - 3 * c) := by dsimp only [gap₁]; linarith
      have hmul : (η + c + 1) * t ≤ gap₁ / 2 := by
        have := (le_div_iff₀ (by linarith : 0 < 2 * (η + c + 1))).mp ht_le1; linarith
      have : (1 + c) * t ≤ (η + c + 1) * t := by nlinarith
      linarith
    have h2 : ((1 - 3 * c) / 12) * C_K * (3 / 2) ≤ (25 / 96) * (1 - 3 * c) := by
      have : C_K ≤ 25 / 12 := by dsimp only [C_K]; linarith
      nlinarith
    linarith
  have hband := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_card_scaledPrimeBand_ge (lam := 2 / 3) (c := γ) (by norm_num) (by norm_num) hγ_lt)
  have hdiv_cap := eventually_card_scaledPrimeBand_divisors_le
    (lam := 2 / 3) (θ := 1 / 2) (α := α) (C := C_K) (by norm_num) (by norm_num) hCK_gt
  have hKs_t := eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := 1 / 2)
    (c := t / (2 * C_K)) (by positivity) hα_half
  have hKs_m := eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := 1 / 2)
    (c := (η * (2 * γ) - c * C_K) / (2 * η * C_K + 1)) (by positivity) hα_half
  have hKs_pc := eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := 1 / 2)
    (c := ((2 * γ - c * C_K) - ((1 - 3 * c) / 12) * C_K * (3 / 2)) / (2 * C_K))
    (by positivity) hα_half
  have hlog_ev : ∀ r : ℝ, 0 < r →
      ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ r * Real.sqrt (n : ℝ) := fun r hr ↦ by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (c := r) hr
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), tendsto_natCast_atTop_atTop.eventually h]
      with n hn hln
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Real.sqrt_eq_rpow] at hln
    exact hln
  have hlogs_t := hlog_ev (t / 4) (by positivity)
  have hlogs_m := hlog_ev ((η * (2 * γ) - c * C_K) / (4 * η + 1)) (by positivity)
  have hlogs_pc := hlog_ev (((2 * γ - c * C_K) - ((1 - 3 * c) / 12) * C_K * (3 / 2)) / 4)
    (by positivity)
  have hbigL_2 := eventually_rpow_lt_const_mul_rpow (γ₁ := 3 / 4) (γ₂ := 1)
    (c := (4 / 9) / (κ + 1)) (by positivity) (by norm_num)
  have hlog_ge_1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hlog_pc : ∀ᶠ n : ℕ in Filter.atTop,
      κ / ((1 - 3 * c) / 12) ≤ Real.sqrt (Real.log (n : ℝ)) :=
    (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  have hM_vs_V : ∀ᶠ n : ℕ in Filter.atTop,
      1 / 4 < α →
        c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) * Real.sqrt (Real.log (n : ℝ)) ≤
          (κ' - κ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    by_cases hα4 : 1 / 4 < α
    · have hlog_o := (isLittleO_log_rpow_atTop (by linarith : 0 < α - 1 / 4)).bound (c := 1)
        (by norm_num)
      have hpow_o := eventually_rpow_lt_const_mul_rpow (γ₁ := 1 / 2 - α)
        (γ₂ := 1 / 4 - (α - 1 / 4) / 2) (c := (κ' - κ) / (c + 1)) (by positivity) (by linarith)
      filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
        tendsto_natCast_atTop_atTop.eventually hlog_o, hpow_o] with n hn hln hpo _
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        one_mul] at hln
      have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ ((α - 1 / 4) / 2) :=
        (Real.sqrt_le_sqrt hln).trans_eq (sqrt_rpow_eq hn_pos.le)
      have hmul := mul_le_mul hpo.le hsq (Real.sqrt_nonneg _) (by positivity)
      rw [mul_assoc, ← Real.rpow_add hn_pos,
        show (1 / 4 - (α - 1 / 4) / 2) + (α - 1 / 4) / 2 = (1 : ℝ) / 4 by ring] at hmul
      have h3 : c * ((κ' - κ) / (c + 1)) ≤ κ' - κ := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      calc c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) * Real.sqrt (Real.log (n : ℝ))
          = c * ((n : ℝ) ^ ((1 : ℝ) / 2 - α) * Real.sqrt (Real.log (n : ℝ))) := by ring
        _ ≤ c * ((κ' - κ) / (c + 1) * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hmul hc₀
        _ = c * ((κ' - κ) / (c + 1)) * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ (κ' - κ) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
    · filter_upwards with _ h; exact (hα4 h).elim
  filter_upwards [Filter.eventually_ge_atTop (16 : ℕ), hband, hdiv_cap, hKs_t, hKs_m, hKs_pc,
    hlogs_t, hlogs_m, hlogs_pc, hbigL_2, hlog_ge_1, hlog_pc, hM_vs_V] with
    n hn16 hVb hcapn hKt hKm hKpc hlt hlm hlpc hL2 hlog1 hlogpc hMvV
  intro M L F d hF_pos hF_le _ hM_le hd_ne hd_le hval hcov_all
  exact fiberAP_master_pointwise hn16 hc₀ hc hCK_pos hη_pos hη_lt1 ht_pos h2γt_pos hκ₀
    rfl hmargin1 hpc_exact hVb hcapn hKt hKm hKpc hlt hlm hlpc hL2 hlog1 hlogpc hMvV
    hF_pos hF_le hM_le hd_ne hd_le hval hcov_all

private theorem apply_master_to_gap_pair {n : ℕ} {α β δ c κ : ℝ} {S T : GeneralizedAP}
    (hfib : (gapFiberCount S T : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 2 - α))
    (hpair : IsStrongDivisorPair n α β δ S T)
    (hn : ∀ (M L : ℕ) (F : Finset ℤ) (d : ℤ),
      1 ≤ F.card → F.card ≤ M → 1 ≤ L →
      (M : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) →
      d ≠ 0 → (d.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
      (∀ b ∈ F, ∀ j < L, 0 < b + (j : ℤ) * d ∧
        ((b + (j : ℤ) * d : ℤ) : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) →
      (∀ m : ℕ, 1 ≤ m → m ≤ n → ∃ b ∈ F, ∃ j < L, (m : ℤ) ∣ b + (j : ℤ) * d) →
      ((1 - 3 * c) / 12) * (n : ℝ) ^ (1 - α) ≤ (M : ℝ) * (L : ℝ) ∧
      κ * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) ≤ (M : ℝ) * (L : ℝ)) :
    ((1 - 3 * c) / 12) * (n : ℝ) ^ (1 - α) ≤ ((S.prodSize * T.prodSize : ℕ) : ℝ) ∧
    κ * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) ≤
      ((S.prodSize * T.prodSize : ℕ) : ℝ) := by
  set H := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  have hH : ∀ s ∈ S.toFinset, s ≤ H := fun s hs ↦ Nat.le_floor (hpair.2.2.2.2.2.2.1 s hs).2
  have hHstep : ∀ p ∈ S.components ++ T.components, p.step ≤ H := fun p hp ↦ by
    rcases List.mem_append.mp hp with hS | hT
    · exact Nat.le_floor (hpair.2.2.2.2.1 p hS).2.2
    · exact Nat.le_floor (hpair.2.2.2.2.2.1 p hT).2.2
  obtain ⟨F, d, hF_pos, hF_le, hmul_tot, hL_pos, hd_ne, hd_le, hval, hrep⟩ :=
    gap_fiber_decomposition hpair hH hHstep
  have hbounds := hn (gapFiberCount S T) (gapMaxAxisLength S T) F d hF_pos hF_le hL_pos hfib
    hd_ne ((Nat.cast_le.mpr hd_le).trans (Nat.floor_le (Real.exp_nonneg _)))
    (fun b hb j hj ↦ ⟨(hval b hb j hj).1,
      (by exact_mod_cast (hval b hb j hj).2 : ((b + (j : ℤ) * d : ℤ) : ℝ) ≤ (H : ℝ)).trans
        (Nat.floor_le (Real.exp_nonneg _))⟩)
    (fun m hm1 hmn ↦ by
      obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hdvd⟩ := hpair.2.2.2.2.2.2.2.2.2.2.2 m hm1 hmn
      obtain ⟨b, hb, j, hj, heq⟩ := hrep s hs t ht
      exact ⟨b, hb, j, hj, heq ▸ hdvd⟩)
  have hcast : ((S.prodSize * T.prodSize : ℕ) : ℝ) =
      (gapFiberCount S T : ℝ) * (gapMaxAxisLength S T : ℝ) := by rw [← hmul_tot, Nat.cast_mul]
  rw [hcast]; exact hbounds

/-! ### 4. Arbitrary-Rank Unbalanced GAP Refutation of `(1/3, 1/3)` -/

/-- Unbalanced-GAP specialization of Umans and Wang's `StrongDivisorConjecture`: infinitely many
`n` admit an `(n, α, β, o(1))`-strong divisor pair `(S, T)` of arbitrary rank whose parallel fiber
count satisfies `gapFiberCount S T ≤ c * n ^ (1 / 2 - α)`. (Includes rank-1 progressions, where
`gapFiberCount S T = 1`, as a special case.) -/
@[expose] def UnbalancedGAPStrongDivisorConjecture (c α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ S T : GeneralizedAP,
      (gapFiberCount S T : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) ∧
      IsStrongDivisorPair n α β (o n) S T

/-- Quantitative product-size lower bound for arbitrary-rank unbalanced GAP strong divisor pairs:
for every `0 < α < 1 / 2` and `0 ≤ c < 1 / 4`, eventually every `(n, α, β, δ)`-strong divisor pair
`(S, T)` with `gapFiberCount S T ≤ c * n ^ (1 / 2 - α)` satisfies
`S.prodSize * T.prodSize ≥ (1 / (3 * √3)) * n ^ (3 / 4) / √(log n)`. -/
theorem eventually_unbalanced_gap_prodSize_ge {α c : ℝ}
    (hα₀ : 0 < α) (hα_half : α < 1 / 2) (hc₀ : 0 ≤ c) (hc : c < 1 / 4) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (β δ : ℝ) (S T : GeneralizedAP),
      (gapFiberCount S T : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 2 - α) →
      IsStrongDivisorPair n α β δ S T →
      (1 / (3 * Real.sqrt 3)) * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) ≤
        ((S.prodSize * T.prodSize : ℕ) : ℝ) := by
  have hκ₀ : 0 < 1 / (3 * Real.sqrt 3) := by positivity
  have hκ : (1 / (3 * Real.sqrt 3)) ^ 2 < (1 - 3 * c) * (8 / 27) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  filter_upwards [eventually_fiberAP_master_lower_bound hα₀ hα_half hc₀ (by linarith) hκ₀ hκ]
    with n hn β δ S T hfib hpair
  exact (apply_master_to_gap_pair hfib hpair hn).2

/-- Complete unconditional refutation of `UnbalancedGAPStrongDivisorConjecture c α β` for ALL
`0 ≤ c < 1 / 3`, `0 < α < 1 / 2`, and `2 * β < max (1 - α) (3 / 4)` (in particular for all
`0 < α < 1 / 2` and all `β < 3 / 8`). -/
theorem not_unbalanced_gap_strongDivisorConjecture
    (c α β : ℝ) (hc₀ : 0 ≤ c) (hc : c < 1 / 3)
    (hα₀ : 0 < α) (hα_half : α < 1 / 2)
    (hβ : 2 * β < max (1 - α) (3 / 4)) :
    ¬ UnbalancedGAPStrongDivisorConjecture c α β := by
  set κ := Real.sqrt ((1 - 3 * c) * (4 / 27))
  have hκ₀ : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have hκ : κ ^ 2 < (1 - 3 * c) * (8 / 27) := by
    rw [Real.sq_sqrt (by nlinarith)]; linarith
  have hmaster := eventually_fiberAP_master_lower_bound hα₀ hα_half hc₀ hc hκ₀ hκ
  have hcontra : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (2 * β) < ((1 - 3 * c) / 12) * (n : ℝ) ^ (1 - α) ∨
      (n : ℝ) ^ (2 * β) < κ * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) := by
    rcases lt_max_iff.mp hβ with h1 | h2
    · filter_upwards [eventually_rpow_lt_const_mul_rpow (c := (1 - 3 * c) / 12)
        (by linarith) h1] with n hn
      exact Or.inl hn
    · set δ := (3 / 4 - 2 * β) / 2
      have hlog_o := (isLittleO_log_rpow_atTop (by dsimp only [δ]; linarith : 0 < 2 * δ)).bound
        (c := 1) (by norm_num)
      have hpow_o := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β) (γ₂ := 3 / 4 - δ)
        (c := κ) hκ₀ (by dsimp only [δ]; linarith)
      filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
        tendsto_natCast_atTop_atTop.eventually hlog_o, hpow_o] with n hn4 hln hpo
      right
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        one_mul] at hln
      have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ δ :=
        (Real.sqrt_le_sqrt hln).trans_eq (by
          rw [sqrt_rpow_eq hn_pos.le, show 2 * δ / 2 = δ by ring])
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
      calc (n : ℝ) ^ (2 * β) * Real.sqrt (Real.log (n : ℝ))
          ≤ (n : ℝ) ^ (2 * β) * (n : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hn_pos.le _)
        _ < κ * (n : ℝ) ^ (3 / 4 - δ) * (n : ℝ) ^ δ :=
            mul_lt_mul_of_pos_right hpo (Real.rpow_pos_of_pos hn_pos δ)
        _ = κ * (n : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos, sub_add_cancel]
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop (4 : ℕ)).and (hmaster.and hcontra))
  rintro ⟨_, _, _, hconj⟩
  obtain ⟨n, hn, S, T, hfib, hpair⟩ := hconj N₀
  obtain ⟨hn4, hn_m, hlt⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbounds := apply_master_to_gap_pair hfib hpair hn_m
  have hML_le : ((S.prodSize * T.prodSize : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hpair.2.2.2.2.2.2.2.2.1 hpair.2.2.2.2.2.2.2.2.2.1 (Nat.cast_nonneg _)
      (Real.rpow_nonneg hn_pos.le _)).trans_eq (by rw [← Real.rpow_add hn_pos, ← two_mul])
  rcases hlt with h1 | h2 <;> linarith [hbounds.1, hbounds.2]

/-- Explicit refutation of Umans and Wang's target point `(α, β) = (1 / 3, 1 / 3)` for
arbitrary-rank unbalanced generalized arithmetic progressions across the strictly non-vacuous
range `0 < c < 1 / 3`. -/
theorem not_unbalanced_gap_one_third_one_third (c : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 3) :
    ¬ UnbalancedGAPStrongDivisorConjecture c (1 / 3) (1 / 3) :=
  not_unbalanced_gap_strongDivisorConjecture c (1 / 3) (1 / 3) hc₀.le hc
    (by norm_num) (by norm_num) (by norm_num)

/-! ### 5. Arbitrary-Rank Reduced-Step-Ratio Refutation of `(1/3, 1/3)` -/

/-- Reduced-step-span specialization of Umans and Wang's `StrongDivisorConjecture`: infinitely many
`n` admit an `(n, α, β, o(1))`-strong divisor pair `(S, T)` of arbitrary rank whose reduced step
span satisfies `gapReducedStepSpan S T ≤ c * n ^ (3 / 4) / √(log n)`. -/
@[expose] def ReducedStepGAPStrongDivisorConjecture (c α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ S T : GeneralizedAP,
      (gapReducedStepSpan S T : ℝ) ≤
        c * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) ∧
      IsStrongDivisorPair n α β (o n) S T

/-- Sharp He-Sahai-constant lower bound for the reduced step span of ANY arbitrary-rank strong
divisor pair: for every `0 < α < 1 / 2` and every `0 ≤ c < √(8 / 27)`, eventually every
`(n, α, β, δ)`-strong divisor pair `(S, T)` satisfies
`c * n ^ (3 / 4) / √(log n) < gapReducedStepSpan S T`. -/
theorem eventually_reducedStepSpan_ge {α c : ℝ}
    (hα₀ : 0 < α) (hα_half : α < 1 / 2) (hc₀ : 0 ≤ c) (hc : c < Real.sqrt (8 / 27)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (β δ : ℝ) (S T : GeneralizedAP),
      IsStrongDivisorPair n α β δ S T →
      c * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) <
        (gapReducedStepSpan S T : ℝ) := by
  set κ := (c + Real.sqrt (8 / 27)) / 2
  have hκ_gt : c < κ := by dsimp only [κ]; linarith
  have hκ_lt : κ < Real.sqrt (8 / 27) := by dsimp only [κ]; linarith
  have hκ_pos : 0 < κ := by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8 / 27); dsimp only [κ]; linarith
  have hκ_sq : κ ^ 2 < 8 / 27 := by
    have := pow_lt_pow_left₀ hκ_lt hκ_pos.le (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num)] at this
  set c_fib : ℝ := (1 - 27 * κ ^ 2 / 8) / 6
  have hcf_pos : 0 < c_fib := by dsimp only [c_fib]; linarith
  have hcf_lt : c_fib < 1 / 3 := by dsimp only [c_fib]; nlinarith
  have hκ_fib : κ ^ 2 < (1 - 3 * c_fib) * (8 / 27) := by dsimp only [c_fib]; linarith
  have h1_le_cf : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ c_fib * (n : ℝ) ^ ((1 : ℝ) / 2 - α) := by
    have ht := (tendsto_rpow_atTop (by linarith : 0 < (1 : ℝ) / 2 - α)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop c_fib⁻¹] with n hn
    have := mul_le_mul_of_nonneg_left hn hcf_pos.le
    rwa [mul_inv_cancel₀ hcf_pos.ne'] at this
  have hslack : ∀ᶠ n : ℕ in Filter.atTop,
      1 < (κ - c) * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) := by
    have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (c := 1)
      (by norm_num)
    have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
      tendsto_natCast_atTop_atTop.eventually hlog,
      hpow.eventually_gt_atTop ((κ - c)⁻¹)] with n hn4 hln hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      one_mul] at hln
    have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      (Real.sqrt_le_sqrt hln).trans_eq (by rw [sqrt_rpow_eq hn_pos.le]; norm_num)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hlog_pos), one_mul]
    have h1 : 1 < (κ - c) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have := mul_lt_mul_of_pos_left hgt (by linarith : 0 < κ - c)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 4))
    rw [one_mul, mul_assoc, ← Real.rpow_add hn_pos, show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num]
      at h2
    linarith
  filter_upwards [eventually_fiberAP_master_lower_bound hα₀ hα_half hcf_pos.le hcf_lt hκ_pos hκ_fib,
    h1_le_cf, hslack, Filter.eventually_ge_atTop (4 : ℕ)] with n hn h1cf hsl hn4 β δ S T hpair
  set H := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  have hH : ∀ s ∈ S.toFinset, s ≤ H := fun s hs ↦ Nat.le_floor (hpair.2.2.2.2.2.2.1 s hs).2
  have hHstep : ∀ p ∈ S.components ++ T.components, p.step ≤ H := fun p hp ↦ by
    rcases List.mem_append.mp hp with hS | hT
    · exact Nat.le_floor (hpair.2.2.2.2.1 p hS).2.2
    · exact Nat.le_floor (hpair.2.2.2.2.2.1 p hT).2.2
  obtain ⟨c₀, hg_pos, hg_le, hval, hrep⟩ := gap_reducedStep_embedding hpair hH hHstep
  have hbound := (hn 1 (gapReducedStepSpan S T + 1) {c₀} (gapStepGcd S T : ℤ)
    (by simp) (by simp) (Nat.succ_pos _) (by simpa using h1cf)
    (by omega) (by simpa using (Nat.cast_le.mpr hg_le).trans (Nat.floor_le (Real.exp_nonneg _)))
    (fun b hb j hj ↦ by
      rw [Finset.mem_singleton.mp hb]
      have hjH : ((c₀ + (j : ℤ) * (gapStepGcd S T : ℤ) : ℤ) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast (hval j hj).2
      exact ⟨(hval j hj).1, hjH.trans (Nat.floor_le (Real.exp_nonneg _))⟩)
    (fun m hm1 hmn ↦ by
      obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hdvd⟩ := hpair.2.2.2.2.2.2.2.2.2.2.2 m hm1 hmn
      obtain ⟨j, hj, heq⟩ := hrep s hs t ht
      exact ⟨c₀, Finset.mem_singleton_self _, j, hj, heq ▸ hdvd⟩)).2
  simp only [Nat.cast_one, one_mul, Nat.cast_add] at hbound
  have hdiff : κ * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) -
      c * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) =
      (κ - c) * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.sqrt (Real.log (n : ℝ)) := by ring
  linarith

/-- Complete unconditional refutation of `ReducedStepGAPStrongDivisorConjecture c α β` for ALL
`0 ≤ c < √(8 / 27)`, ALL `0 < α < 1 / 2`, and ALL `β : ℝ` (including all `β < 3 / 8` and
`(1 / 3, 1 / 3)`). -/
theorem not_reducedStep_gap_strongDivisorConjecture
    (c α β : ℝ) (hc₀ : 0 ≤ c) (hc : c < Real.sqrt (8 / 27)) (hα₀ : 0 < α) (hα_half : α < 1 / 2) :
    ¬ ReducedStepGAPStrongDivisorConjecture c α β := by
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (eventually_reducedStepSpan_ge hα₀ hα_half hc₀ hc)
  rintro ⟨_, _, _, hconj⟩
  obtain ⟨n, hn, S, T, hspan, hpair⟩ := hconj N₀
  linarith [hN₀ n hn β _ S T hpair]

/-- Explicit refutation of `(α, β) = (1 / 3, 1 / 3)` for arbitrary-rank GAPs with reduced step span
below the sharp He-Sahai threshold `√(8 / 27) * n ^ (3 / 4) / √(log n)` across the strictly
non-vacuous range `0 < c < √(8 / 27)`. -/
theorem not_reducedStep_gap_one_third_one_third
    (c : ℝ) (hc₀ : 0 < c) (hc : c < Real.sqrt (8 / 27)) :
    ¬ ReducedStepGAPStrongDivisorConjecture c (1 / 3) (1 / 3) :=
  not_reducedStep_gap_strongDivisorConjecture c (1 / 3) (1 / 3) hc₀.le hc
    (by norm_num) (by norm_num)

end Papers.rank2_umans_wang_refutation

end
