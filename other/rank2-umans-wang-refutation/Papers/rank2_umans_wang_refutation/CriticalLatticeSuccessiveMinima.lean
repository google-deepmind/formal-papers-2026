module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import Papers.rank2_umans_wang_refutation.CriticalAdditiveEnergyBSG
public import Papers.rank2_umans_wang_refutation.HeavyLineRigidityAndBalancedBarrier

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GeometryOfNumbers.LatticeCounting
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Successive-Minima Lattice Dichotomy and Rich-Line Bounds on Proper GAP Slices

This module formalizes Step 3 of the unconditional refutation of
`NonHeavyRank2StrongDivisorConjecture η (1 / 3) (1 / 3)` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorems.

Given a `2`-proper centered generalized arithmetic progression `Q ⊆ ℤ × ℤ` of dimension `d ≥ 1`
with positive half-lengths `M_i ≥ 1` and a family `P_nc_star` of non-heavy free primes whose
slices `A_p ⊆ U ∩ (x₀ + Q)` are non-collinear of cardinality at least `r₀`:

1. `Papers.rank2_umans_wang_refutation.card_intBox_le_prod_of_linearIndependent`:
   elementary Leibniz-determinant coordinate-box cardinality bound showing that if `m` real
   linearly independent integer vectors `e_r` lie in `2 * λ_r`-dilates of `∏ [-M_i, M_i]` with
   `0 ≤ t ≤ 1` and `t ≤ λ_r`, then
   `|intBox M t| ≤ 3 ^ d * (∏ i, (2 * M_i + 1)) * (∏ r, λ_r)`.
2. `Papers.rank2_umans_wang_refutation.prime_lattice_branch_dichotomy`:
   for each prime `p` with a non-collinear slice `A_p`, applies Henk's lattice-point counting
   theorem (`ZLattice.ncard_inter_closedBall_bounds`) and successive minima of the rescaled
   prime lattice `L_p ⊆ Fin d → ℝ` to produce attaining integer vectors `(e₀, e_star)` with
   `p ∣ det2Z (Q.eval e₀) (Q.eval e_star) ≠ 0`, box-cardinality bounds for `intBox M λ₀` and
   `intBox M λ_star`, and a collinear coset slice `S_col ⊆ A_p` governed by the transverse
   successive-minima product `R_trans`.
3. `Papers.rank2_umans_wang_refutation.noncollinear_gap_primes_upper_bound`:
   splits `P_nc_star` at any threshold `R₀ ≥ 1` into the transverse branch (`R_trans ≥ R₀`,
   counted by injecting `p ↦ (e₀(p), e_star(p))` into a product of nested integer boxes) and the
   near-collinear branch (`R_trans < R₀`, counted by Szemeredi-Trotter on `S_col`).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators Pointwise

/-! ### 1. Determinant Helper and Leibniz Coordinate-Box Bound -/

/-- Two-dimensional integer determinant `v.1 * w.2 - v.2 * w.1` of two vectors in `ℤ × ℤ`. -/
@[expose] def det2Z (v w : ℤ × ℤ) : ℤ :=
  v.1 * w.2 - v.2 * w.1

/-- Symmetric integer coordinate box `∏ i, [-⌊2 * t * M_i⌋₊, ⌊2 * t * M_i⌋₊]`. -/
@[expose] noncomputable def intBox {d : ℕ} (M : Fin d → ℕ) (t : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦
    Finset.Icc (-(⌊2 * t * (M i : ℝ)⌋₊ : ℤ)) (⌊2 * t * (M i : ℝ)⌋₊ : ℤ)

/-- Membership criterion for `intBox M t`. -/
theorem mem_intBox_of_abs_le {d : ℕ} {M : Fin d → ℕ} {t : ℝ}
    {z : Fin d → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ 2 * t * (M i : ℝ)) :
    z ∈ intBox M t := by
  rw [intBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h1 : ((z i).natAbs : ℝ) ≤ 2 * t * (M i : ℝ) := by
    have habs : ((z i).natAbs : ℝ) = |(z i : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs]; exact hz i
  have h2 : (z i).natAbs ≤ ⌊2 * t * (M i : ℝ)⌋₊ := Nat.le_floor h1
  have h3 : |z i| ≤ (⌊2 * t * (M i : ℝ)⌋₊ : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast h2
  exact abs_le.mp h3

/-- Monotonicity of `intBox M t` in the dilation parameter `t`. -/
theorem intBox_mono {d : ℕ} (M : Fin d → ℕ) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    intBox M t₁ ⊆ intBox M t₂ := by
  intro z hz
  rw [intBox, Fintype.mem_piFinset] at hz ⊢
  intro i
  have hi := Finset.mem_Icc.mp (hz i)
  have hfl : ⌊2 * t₁ * (M i : ℝ)⌋₊ ≤ ⌊2 * t₂ * (M i : ℝ)⌋₊ :=
    Nat.floor_mono (by nlinarith [Nat.cast_nonneg (α := ℝ) (M i)])
  have hflZ : (⌊2 * t₁ * (M i : ℝ)⌋₊ : ℤ) ≤ (⌊2 * t₂ * (M i : ℝ)⌋₊ : ℤ) := by exact_mod_cast hfl
  exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩

private theorem exists_inj_nonzero_of_linearIndependent {m d : ℕ}
    {v : Fin m → (Fin d → ℝ)} (hv : LinearIndependent ℝ v) :
    ∃ idx : Fin m ↪ Fin d, ∀ r : Fin m, v r (idx r) ≠ 0 := by
  classical
  let col : Fin d → (Fin m → ℝ) := fun i r ↦ v r i
  have hspan : Submodule.span ℝ (Set.range col) = ⊤ := by
    by_contra hne
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range col))
    have hT_ne : T ≠ ⊥ := by
      intro hbot
      have htop : Submodule.span ℝ (Set.range col) ⊔ T = ⊤ := hST.sup_eq_top
      rw [hbot, sup_bot_eq] at htop
      exact hne htop
    have hex_w : ∃ w : Fin m → ℝ, w ∈ T ∧ w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hT_ne
      rw [eq_bot_iff]
      intro w hw
      change w = 0
      exact hall w hw
    obtain ⟨w, hwT, hw_ne⟩ := hex_w
    have hex_r₀ : ∃ r₀ : Fin m, w r₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw_ne (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex_r₀
    let π : (Fin m → ℝ) →ₗ[ℝ] T := Submodule.projectionOnto T _ hST.symm
    let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj r₀).comp (T.subtype.comp π)
    have hφ_S : ∀ x ∈ Submodule.span ℝ (Set.range col), φ x = 0 := by
      intro x hx
      have hπ : π x = 0 := Submodule.projectionOnto_apply_right hST.symm ⟨x, hx⟩
      simp [φ, hπ]
    have hφ_w : φ w = w r₀ := by
      have hπ : π w = ⟨w, hwT⟩ := Submodule.projectionOnto_apply_left hST.symm ⟨w, hwT⟩
      simp [φ, hπ]
    let c : Fin m → ℝ := fun r ↦ φ (Pi.single r 1)
    have hφ_eval : ∀ x : Fin m → ℝ, φ x = ∑ r : Fin m, x r * c r := by
      intro x
      have hx : x = ∑ r : Fin m, x r • Pi.single r (1 : ℝ) := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hc_ne : c ≠ 0 := by
      intro hc0
      have h0 : φ w = 0 := by rw [hφ_eval w]; simp [hc0]
      exact hr₀ (hφ_w.symm.trans h0)
    have hcomb : ∑ r : Fin m, c r • v r = 0 := by
      ext i
      rw [Finset.sum_apply, Pi.zero_apply]
      have hi : φ (col i) = 0 := hφ_S (col i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [hφ_eval (col i)] at hi
      simpa only [Pi.smul_apply, smul_eq_mul, mul_comm, col] using hi
    have hcoeff := linearIndependent_iff'.1 hv Finset.univ c hcomb
    exact hc_ne (funext fun r ↦ hcoeff r (Finset.mem_univ r))
  obtain ⟨s, hs_sub, hspan_s, hlin_s⟩ := exists_linearIndependent ℝ (Set.range col)
  have hfin_s : s.Finite := (Set.finite_range col).subset hs_sub
  let : Fintype s := hfin_s.fintype
  have hcard_s : Fintype.card s = m := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ s) = Fintype.card s := by
      have h := finrank_span_eq_card hlin_s
      rwa [Subtype.range_coe] at h
    rw [hspan_s, hspan, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    exact h1.symm
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hex_col : ∀ j : Fin m, ∃ i : Fin d, col i = (e j).1 := fun j ↦ hs_sub (e j).2
  choose colIdx hcolIdx using hex_col
  have hlin_col : LinearIndependent ℝ (fun j : Fin m ↦ col (colIdx j)) := by
    have heq : (fun j : Fin m ↦ col (colIdx j)) = (fun x : s ↦ (x : Fin m → ℝ)) ∘ e :=
      funext fun j ↦ hcolIdx j
    rw [heq]
    exact hlin_s.comp e e.injective
  have hcolIdx_inj : Function.Injective colIdx := by
    intro j₁ j₂ h
    have : col (colIdx j₁) = col (colIdx j₂) := congrArg col h
    exact hlin_col.injective this
  let A : Matrix (Fin m) (Fin m) ℝ := fun r j ↦ v r (colIdx j)
  have hmul_inj : Function.Injective (Matrix.mulVecLin A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hcomb : ∑ j : Fin m, x j • col (colIdx j) = 0 := by
      ext r
      have hr := congrFun hx r
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col]
      simpa only [A, mul_comm, Pi.zero_apply] using hr
    have hcoeff := linearIndependent_iff'.1 hlin_col Finset.univ x hcomb
    exact funext fun j ↦ hcoeff j (Finset.mem_univ j)
  have hmul_surj : Function.Surjective (Matrix.mulVecLin A) :=
    LinearMap.injective_iff_surjective.mp hmul_inj
  choose g hg using fun j : Fin m ↦ hmul_surj (Pi.single j 1)
  let B : Matrix (Fin m) (Fin m) ℝ := fun i j ↦ g j i
  have hAB : A * B = 1 := by
    ext r j
    have hr := congrFun (hg j) r
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hr
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [B, Pi.single_apply, eq_comm] using hr
  have hdet_ne : (Matrix.transpose A).det ≠ 0 := by
    intro h0
    have hA0 : A.det = 0 := by rwa [Matrix.det_transpose] at h0
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = (1 : Matrix (Fin m) (Fin m) ℝ).det := Matrix.det_one.symm
        _ = (A * B).det := by rw [hAB]
        _ = A.det * B.det := Matrix.det_mul A B
        _ = 0 := by rw [hA0, zero_mul]
    exact one_ne_zero h1
  rw [Matrix.det_apply] at hdet_ne
  obtain ⟨σ, _, hσ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet_ne
  have hprod_ne : ∏ r : Fin m, A r (σ r) ≠ 0 := by
    intro hp0
    apply hσ_ne
    have hT : ∏ r : Fin m, (Matrix.transpose A) (σ r) r = 0 := by
      simpa only [Matrix.transpose_apply] using hp0
    rw [hT, smul_zero]
  refine ⟨⟨fun r ↦ colIdx (σ r), hcolIdx_inj.comp σ.injective⟩, fun r ↦ ?_⟩
  intro h0
  exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ r) h0)

/-- **Leibniz coordinate-box cardinality bound**: if `m` real linearly independent integer vectors
`e_r ∈ ℤ^d` satisfy `|e_r i| ≤ 2 * λ_r * M_i` for `M_i ≥ 1`, and `0 ≤ t ≤ 1` with `t ≤ λ_r` for
every `r`, then
`|intBox M t| ≤ 3 ^ d * (∏ i, (2 * M_i + 1)) * (∏ r, λ_r)`. -/
theorem card_intBox_le_prod_of_linearIndependent {d m : ℕ} {M : Fin d → ℕ}
    (hM : ∀ i, 1 ≤ M i) {e : Fin m → (Fin d → ℤ)}
    (he : LinearIndependent ℝ (fun r i ↦ (e r i : ℝ)))
    {lam : Fin m → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hlam_ge : ∀ r, t ≤ lam r)
    (hlam_bd : ∀ r i, |(e r i : ℝ)| ≤ 2 * lam r * (M i : ℝ)) :
    ((intBox M t).card : ℝ) ≤
      (3 : ℝ) ^ d * (∏ i : Fin d, (2 * (M i : ℝ) + 1)) * (∏ r : Fin m, lam r) := by
  classical
  obtain ⟨idx, hidx⟩ := exists_inj_nonzero_of_linearIndependent he
  have hcard : ((intBox M t).card : ℝ) =
      ∏ i : Fin d, (2 * (⌊2 * t * (M i : ℝ)⌋₊ : ℝ) + 1) := by
    rw [intBox, Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Icc]
    have htoNat : ((⌊2 * t * (M i : ℝ)⌋₊ : ℤ) + 1 - -(⌊2 * t * (M i : ℝ)⌋₊ : ℤ)).toNat =
        2 * ⌊2 * t * (M i : ℝ)⌋₊ + 1 := by omega
    rw [htoNat]; push_cast; ring
  have h1_le_lam : ∀ r : Fin m, (1 : ℝ) ≤ 2 * lam r * (M (idx r) : ℝ) := by
    intro r
    have hne : e r (idx r) ≠ 0 := by
      intro h0; apply hidx r; exact_mod_cast h0
    have hge1 : (1 : ℝ) ≤ |(e r (idx r) : ℝ)| := by
      have : (1 : ℤ) ≤ |e r (idx r)| := Int.one_le_abs hne
      exact_mod_cast this
    exact hge1.trans (hlam_bd r (idx r))
  have hlam_pos : ∀ r : Fin m, 0 < lam r := by
    intro r
    have hMpos : (0 : ℝ) < (M (idx r) : ℝ) := by exact_mod_cast (hM (idx r))
    have h1 := h1_le_lam r
    nlinarith
  have hbd_img : ∀ r : Fin m,
      2 * (⌊2 * t * (M (idx r) : ℝ)⌋₊ : ℝ) + 1 ≤
        3 * (2 * (M (idx r) : ℝ) + 1) * lam r := by
    intro r
    have hMpos : (1 : ℝ) ≤ (M (idx r) : ℝ) := by exact_mod_cast (hM (idx r))
    have hlpos := hlam_pos r
    have h1 := h1_le_lam r
    by_cases hlt : 2 * t * (M (idx r) : ℝ) < 1
    · have hfl : ⌊2 * t * (M (idx r) : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
      rw [hfl, Nat.cast_zero, mul_zero, zero_add]
      nlinarith
    · push Not at hlt
      have hfl : (⌊2 * t * (M (idx r) : ℝ)⌋₊ : ℝ) ≤ 2 * t * (M (idx r) : ℝ) :=
        Nat.floor_le (by positivity)
      have htl : t * (M (idx r) : ℝ) ≤ lam r * (M (idx r) : ℝ) :=
        mul_le_mul_of_nonneg_right (hlam_ge r) (by positivity)
      nlinarith
  have hbd_out : ∀ i : Fin d,
      2 * (⌊2 * t * (M i : ℝ)⌋₊ : ℝ) + 1 ≤ 3 * (2 * (M i : ℝ) + 1) := by
    intro i
    have hfl : (⌊2 * t * (M i : ℝ)⌋₊ : ℝ) ≤ 2 * t * (M i : ℝ) :=
      Nat.floor_le (by positivity)
    have htM : t * (M i : ℝ) ≤ (M i : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) ht1
    nlinarith
  set S : Finset (Fin d) := Finset.univ.map idx
  rw [hcard, ← Finset.prod_sdiff (Finset.subset_univ S)]
  have hprod_S : ∏ i ∈ S, (2 * (⌊2 * t * (M i : ℝ)⌋₊ : ℝ) + 1) ≤
      (∏ i ∈ S, (3 * (2 * (M i : ℝ) + 1))) * (∏ r : Fin m, lam r) := by
    rw [Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun r _ ↦ by positivity) fun r _ ↦ hbd_img r
  have hprod_out : ∏ i ∈ Finset.univ \ S, (2 * (⌊2 * t * (M i : ℝ)⌋₊ : ℝ) + 1) ≤
      ∏ i ∈ Finset.univ \ S, (3 * (2 * (M i : ℝ) + 1)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ hbd_out i
  calc (∏ i ∈ Finset.univ \ S, (2 * (⌊2 * t * (M i : ℝ)⌋₊ : ℝ) + 1)) *
        (∏ i ∈ S, (2 * (⌊2 * t * (M i : ℝ)⌋₊ : ℝ) + 1))
      ≤ (∏ i ∈ Finset.univ \ S, (3 * (2 * (M i : ℝ) + 1))) *
          ((∏ i ∈ S, (3 * (2 * (M i : ℝ) + 1))) * (∏ r : Fin m, lam r)) :=
        mul_le_mul hprod_out hprod_S (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = ((∏ i ∈ Finset.univ \ S, (3 * (2 * (M i : ℝ) + 1))) *
          (∏ i ∈ S, (3 * (2 * (M i : ℝ) + 1)))) * (∏ r : Fin m, lam r) := by ring
    _ = (∏ i : Fin d, (3 * (2 * (M i : ℝ) + 1))) * (∏ r : Fin m, lam r) := by
        rw [Finset.prod_sdiff (Finset.subset_univ S)]
    _ = (3 : ℝ) ^ d * (∏ i : Fin d, (2 * (M i : ℝ) + 1)) * (∏ r : Fin m, lam r) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 3. Rescaled Prime Lattice and Successive-Minima Branch Dichotomy -/

private noncomputable def scaleInt {d : ℕ} (M : Fin d → ℕ) (z : Fin d → ℤ) : Fin d → ℝ :=
  fun i ↦ (z i : ℝ) / (2 * (M i : ℝ))

private theorem scaleInt_injective {d : ℕ} {M : Fin d → ℕ} (hM : ∀ i, 1 ≤ M i) :
    Function.Injective (scaleInt M) := by
  intro z₁ z₂ h
  ext i
  have hMpos : (0 : ℝ) < 2 * (M i : ℝ) := by
    have : (1 : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hM i
    linarith
  have hi := congrFun h i
  dsimp only [scaleInt] at hi
  have hR : (z₁ i : ℝ) = (z₂ i : ℝ) := (div_left_inj₀ hMpos.ne').mp hi
  exact Int.cast_injective hR

private noncomputable def scaleLinEquiv {d : ℕ} {M : Fin d → ℕ} (hM : ∀ i, 1 ≤ M i) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := x i / (2 * (M i : ℝ))
  map_add' x y := by ext i; simp [add_div]
  map_smul' c x := by ext i; simp [mul_div_assoc]
  invFun y i := 2 * (M i : ℝ) * y i
  left_inv x := by
    ext i
    have hMpos : (2 * (M i : ℝ)) ≠ 0 := by
      have : (1 : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hM i
      linarith
    exact mul_div_cancel₀ _ hMpos
  right_inv y := by
    ext i
    have hMpos : (2 * (M i : ℝ)) ≠ 0 := by
      have : (1 : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hM i
      linarith
    exact mul_div_cancel_left₀ _ hMpos

private def linearFormGAP (Q : AddCommGroup.CenteredProgression (ℤ × ℤ)) (a₁ a₂ : ℤ) :
    (Fin Q.dim → ℤ) →+ ℤ where
  toFun z := a₁ * (Q.eval z).1 + a₂ * (Q.eval z).2
  map_zero' := by simp
  map_add' z₁ z₂ := by rw [Q.eval_add]; simp only [Prod.fst_add, Prod.snd_add]; ring

private def rescaledPrimeLattice (Q : AddCommGroup.CenteredProgression (ℤ × ℤ))
    (a₁ a₂ : ℤ) (p : ℕ) : Submodule ℤ (Fin Q.dim → ℝ) where
  carrier := {x : Fin Q.dim → ℝ |
    ∃ z : Fin Q.dim → ℤ, scaleInt Q.length z = x ∧ (p : ℤ) ∣ linearFormGAP Q a₁ a₂ z}
  zero_mem' := ⟨0, by ext i; simp [scaleInt], by simp⟩
  add_mem' := by
    rintro _ _ ⟨z₁, rfl, h₁⟩ ⟨z₂, rfl, h₂⟩
    exact ⟨z₁ + z₂, by ext i; simp [scaleInt, add_div],
      by rw [map_add]; exact dvd_add h₁ h₂⟩
  smul_mem' := by
    rintro c _ ⟨z, rfl, h⟩
    exact ⟨c • z, by ext i; simp [scaleInt, mul_div_assoc],
      by rw [map_zsmul, smul_eq_mul]; exact dvd_mul_of_dvd_right h c⟩

private theorem prime_dvd_det2Z_of_linearForm {a₁ a₂ : ℤ} {p : ℕ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    {v w : ℤ × ℤ} (hv : (p : ℤ) ∣ a₁ * v.1 + a₂ * v.2)
    (hw : (p : ℤ) ∣ a₁ * w.1 + a₂ * w.2) :
    (p : ℤ) ∣ det2Z v w := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd1 : (p : ℤ) ∣ a₁ * det2Z v w := by
    have heq : a₁ * det2Z v w = (a₁ * v.1 + a₂ * v.2) * w.2 - (a₁ * w.1 + a₂ * w.2) * v.2 := by
      unfold det2Z; ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left hw _)
  have hd2 : (p : ℤ) ∣ a₂ * det2Z v w := by
    have heq : a₂ * det2Z v w = (a₁ * w.1 + a₂ * w.2) * v.1 - (a₁ * v.1 + a₂ * v.2) * w.1 := by
      unfold det2Z; ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_left hv _)
  by_cases h1 : (p : ℤ) ∣ a₁
  · have h2 : ¬ (p : ℤ) ∣ a₂ := fun h2 ↦ hnot ⟨h1, h2⟩
    exact (hpZ.dvd_or_dvd hd2).resolve_left h2
  · exact (hpZ.dvd_or_dvd hd1).resolve_left h1

/-- **Successive-minima branch dichotomy for a single prime slice inside a `2`-proper GAP**:
for any prime `p` with a non-collinear slice `A_p` of size `≥ r₀ ≥ 1` inside `x₀ + Q`, produces
short lattice coordinate vectors `(e₀, e_star) ∈ (2 ⋆ Q).box` with
`p ∣ det2Z (Q.eval e₀) (Q.eval e_star) ≠ 0`, box bounds at `lam₀, lam_star ∈ (0, 1]`, and a
collinear subset `S_col ⊆ A_p` governed by `R_trans ≥ 1`. -/
theorem prime_lattice_branch_dichotomy
    {Q : AddCommGroup.CenteredProgression (ℤ × ℤ)}
    (hQ_pos : ∀ i, 1 ≤ Q.length i) (hQ_prop : Q.IsKProper 2)
    {c a₁ a₂ : ℤ} {x₀ : ℤ × ℤ} {p r₀ : ℕ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hr₀ : 1 ≤ r₀)
    {A_p : Finset (ℕ × ℕ)} (hnc : IsNonCollinear A_p) (hcard : r₀ ≤ A_p.card)
    (hA_div : ∀ u ∈ A_p, (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))
    (hA_gap : ∀ u ∈ A_p, ∃ z ∈ Q.box, intPt u = x₀ + Q.eval z) :
    ∃ (e₀ e_star : Fin Q.dim → ℤ) (lam₀ lam_star R_trans : ℝ) (S_col : Finset (ℕ × ℕ)),
      0 < lam₀ ∧ lam₀ ≤ 1 ∧ 0 < lam_star ∧ lam_star ≤ 1 ∧ 1 ≤ R_trans ∧
      e₀ ∈ intBox Q.length lam₀ ∧ e_star ∈ intBox Q.length lam_star ∧
      e₀ ∈ (Q.dilate 2).box ∧ e_star ∈ (Q.dilate 2).box ∧
      det2Z (Q.eval e₀) (Q.eval e_star) ≠ 0 ∧
      (p : ℤ) ∣ det2Z (Q.eval e₀) (Q.eval e_star) ∧
      ((intBox Q.length lam₀).card : ℝ) ≤
        (6 * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim * (Q.volume : ℝ) / (r₀ : ℝ) ∧
      ((intBox Q.length lam_star).card : ℝ) ≤
        (3 : ℝ) ^ Q.dim * (Q.volume : ℝ) / R_trans ∧
      S_col ⊆ A_p ∧ ¬ IsNonCollinear S_col ∧
      (r₀ : ℝ) ≤
        (8 * (Q.dim : ℝ) * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim * R_trans * (S_col.card : ℝ) := by
  classical
  set d : ℕ := Q.dim
  set M : Fin d → ℕ := Q.length
  let Llin := linearFormGAP Q a₁ a₂
  let L : Submodule ℤ (Fin d → ℝ) := rescaledPrimeLattice Q a₁ a₂ p
  let Dinv : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := scaleLinEquiv hQ_pos
  let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) := (Pi.basisFun ℝ (Fin d)).map Dinv
  let L_std : Submodule ℤ (Fin d → ℝ) := Submodule.span ℤ (Set.range b)
  have hb_apply : ∀ (i j : Fin d), b i j = if j = i then (2 * (M i : ℝ))⁻¹ else 0 := by
    intro i j
    simp only [b, Module.Basis.map_apply, Pi.basisFun_apply, Dinv, scaleLinEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hji : j = i
    · subst hji; simp [Pi.single_eq_same, one_div]
    · simp [hji]
  have hscale_eq_sum : ∀ z : Fin d → ℤ, scaleInt M z = ∑ i : Fin d, z i • b i := by
    intro z
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, zsmul_eq_mul, hb_apply, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j]
    simp [scaleInt, div_eq_mul_inv]
  have hL_le_std : L ≤ L_std := by
    rintro x ⟨z, rfl, _⟩
    rw [hscale_eq_sum z]
    exact Submodule.sum_mem L_std fun i _ ↦
      Submodule.smul_mem L_std (z i) (Submodule.subset_span ⟨i, rfl⟩)
  have hdisc_std : DiscreteTopology L_std := inferInstance
  have hdisc_L : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hx_open : IsOpen ({(⟨x.1, hL_le_std x.2⟩ : L_std)} : Set L_std) := isOpen_discrete _
    have hpre : (Submodule.inclusion hL_le_std) ⁻¹' ({⟨x.1, hL_le_std x.2⟩} : Set L_std) = {x} := by
      ext y
      constructor <;> intro hy
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Submodule.inclusion_apply,
          Subtype.mk.injEq] at hy
        exact Set.mem_singleton_iff.mpr (Subtype.ext hy)
      · rw [Set.mem_singleton_iff.mp hy]; rfl
    rw [← hpre]
    exact hx_open.preimage (continuous_subtype_val.subtype_mk _)
  have hspan_L : Submodule.span ℝ (L : Set (Fin d → ℝ)) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : scaleInt M (Pi.single i (p : ℤ)) ∈ L := by
      refine ⟨Pi.single i (p : ℤ), rfl, ?_⟩
      have hQ1 : Q.eval (Pi.single i (p : ℤ)) = (p : ℤ) • Q.step i := by
        rw [Q.eval_def, Finset.sum_eq_single i
          (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp [Pi.single_eq_same]
      change (p : ℤ) ∣ a₁ * (Q.eval (Pi.single i (p : ℤ))).1 + a₂ * (Q.eval (Pi.single i (p : ℤ))).2
      rw [hQ1]
      have hf1 : ((p : ℤ) • Q.step i).1 = (p : ℤ) * (Q.step i).1 := zsmul_eq_mul _ _
      have hf2 : ((p : ℤ) • Q.step i).2 = (p : ℤ) * (Q.step i).2 := zsmul_eq_mul _ _
      rw [hf1, hf2]
      exact ⟨a₁ * (Q.step i).1 + a₂ * (Q.step i).2, by ring⟩
    have hpb : scaleInt M (Pi.single i (p : ℤ)) = (p : ℝ) • b i := by
      rw [hscale_eq_sum, Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      rw [Pi.single_eq_same, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hbi : b i = (p : ℝ)⁻¹ • scaleInt M (Pi.single i (p : ℤ)) := by
      rw [hpb, inv_smul_smul₀ hp_ne]
    rw [hbi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  have hlat_L : IsZLattice ℝ L := ⟨hspan_L⟩
  let B₁ : ConvexBody (Fin d → ℝ) := ConvexBody.closedBall (0 : Fin d → ℝ) 1 zero_le_one
  have hB₁_int : (0 : Fin d → ℝ) ∈ interior (B₁ : Set (Fin d → ℝ)) :=
    ConvexBody.zero_mem_interior_closedBall_of_pos zero_lt_one
  have hfinrank : Module.finrank ℝ (Fin d → ℝ) = d := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let efin : Fin d ≃ Fin (Module.finrank ℝ (Fin d → ℝ)) := finCongr hfinrank.symm
  let lam : Fin d → ℝ := fun r ↦ ZLattice.successiveMin L B₁ (efin r)
  have hlam_mono : Monotone lam := fun r₁ r₂ h ↦
    ZLattice.monotone_successiveMin L hB₁_int (by exact h)
  have hlam_pos : ∀ r, 0 < lam r := fun r ↦ ZLattice.successiveMin_pos L hB₁_int (efin r)
  obtain ⟨a_raw, ha_raw_lin, ha_raw⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMin L hB₁_int
  let a : Fin d → (Fin d → ℝ) := fun r ↦ a_raw (efin r)
  have ha_lin : LinearIndependent ℝ a := ha_raw_lin.comp efin efin.injective
  have ha_L : ∀ r, a r ∈ L := fun r ↦ (ha_raw (efin r)).1
  have ha_g : ∀ r, gauge (B₁ : Set (Fin d → ℝ)) (a r) = lam r := fun r ↦ (ha_raw (efin r)).2
  have hgauge_iff : ∀ {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ),
      gauge (B₁ : Set (Fin d → ℝ)) x ≤ t ↔ ∀ i, |x i| ≤ t := by
    intro t ht x
    rw [ConvexBody.gauge_le_iff_mem_smul hB₁_int ht, ConvexBody.coe_closedBall,
      Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht, mul_one,
      pi_norm_le_iff_of_nonneg ht.le]
    simp only [Real.norm_eq_abs]
  have hball_iff : ∀ {R : ℝ} (hR : 0 < R) (x : Fin d → ℝ),
      x ∈ Metric.closedBall (0 : Fin d → ℝ) R ↔ ∀ i, |x i| ≤ R := by
    intro R hR x
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    simp only [Real.norm_eq_abs]
  choose e he_scale he_dvd using fun r ↦ ha_L r
  have he_lin : LinearIndependent ℝ (fun r i ↦ (e r i : ℝ)) := by
    have heq : a = Dinv ∘ (fun r i ↦ (e r i : ℝ)) := by
      ext r i
      rw [← he_scale r]
      rfl
    have hcomp : LinearIndependent ℝ (Dinv ∘ (fun r i ↦ (e r i : ℝ))) := heq ▸ ha_lin
    exact (Dinv.toLinearMap.linearIndependent_iff Dinv.ker).mp hcomp
  have ha_abs : ∀ r i, |a r i| ≤ lam r := fun r ↦
    (hgauge_iff (hlam_pos r) (a r)).mp (ha_g r).le
  have he_abs : ∀ r i, |(e r i : ℝ)| ≤ 2 * lam r * (M i : ℝ) := by
    intro r i
    have hMpos : (0 : ℝ) < 2 * (M i : ℝ) := by
      have : (1 : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hQ_pos i
      linarith
    have h1 := ha_abs r i
    rw [← he_scale r] at h1
    dsimp only [scaleInt] at h1
    rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos] at h1
    linarith
  -- Embed the shifted slice `A_p - u₀` into `L ∩ closedBall 0 1`.
  obtain ⟨u₁_nc, hu₁_nc, u₂_nc, hu₂_nc, u₃_nc, hu₃_nc, hdet_nc⟩ := hnc
  have hex_z : ∀ u ∈ A_p, ∃ z ∈ Q.box, intPt u = x₀ + Q.eval z := hA_gap
  let zOf : ℕ × ℕ → (Fin d → ℤ) := fun u ↦
    if hu : u ∈ A_p then (hex_z u hu).choose else 0
  have hzOf_box : ∀ u ∈ A_p, zOf u ∈ Q.box := fun u hu ↦ by
    dsimp only [zOf]; simp only [hu, ↓reduceDIte]; exact (hex_z u hu).choose_spec.1
  have hzOf_eq : ∀ u ∈ A_p, intPt u = x₀ + Q.eval (zOf u) := fun u hu ↦ by
    dsimp only [zOf]; simp only [hu, ↓reduceDIte]; exact (hex_z u hu).choose_spec.2
  let w : ℕ × ℕ → (Fin d → ℤ) := fun u ↦ zOf u - zOf u₁_nc
  have hw_eval : ∀ u ∈ A_p, Q.eval (w u) = intPt u - intPt u₁_nc := by
    intro u hu
    rw [Q.eval_sub, hzOf_eq u hu, hzOf_eq u₁_nc hu₁_nc]
    abel
  have hw_mem : ∀ u ∈ A_p,
      scaleInt M (w u) ∈ (L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 1 := by
    intro u hu
    refine ⟨⟨w u, rfl, ?_⟩, (hball_iff zero_lt_one _).mpr fun i ↦ ?_⟩
    · change (p : ℤ) ∣ a₁ * (Q.eval (w u)).1 + a₂ * (Q.eval (w u)).2
      rw [hw_eval u hu]
      have hdiff : a₁ * (intPt u - intPt u₁_nc).1 + a₂ * (intPt u - intPt u₁_nc).2 =
          (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) -
            (c + a₁ * (u₁_nc.1 : ℤ) + a₂ * (u₁_nc.2 : ℤ)) := by
        simp only [intPt, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hdiff]
      exact dvd_sub (hA_div u hu) (hA_div u₁_nc hu₁_nc)
    · have h1 := AddCommGroup.CenteredProgression.mem_box.mp (hzOf_box u hu) i
      have h2 := AddCommGroup.CenteredProgression.mem_box.mp (hzOf_box u₁_nc hu₁_nc) i
      have hMpos : (0 : ℝ) < 2 * (M i : ℝ) := by
        have : (1 : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hQ_pos i
        linarith
      have hwi : |(w u i : ℝ)| ≤ 2 * (M i : ℝ) := by
        have h1' := abs_le.mp h1
        have h2' := abs_le.mp h2
        have hZ : |zOf u i - zOf u₁_nc i| ≤ (2 * (M i : ℤ)) := by
          dsimp only [M]; exact abs_le.mpr (by omega)
        exact_mod_cast hZ
      dsimp only [scaleInt]
      rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
      exact hwi
  have hw_inj : Set.InjOn (fun u ↦ scaleInt M (w u)) (A_p : Set (ℕ × ℕ)) := by
    intro u hu v hv heq
    have hw_eq : w u = w v := scaleInt_injective hQ_pos heq
    have hz_eq : zOf u = zOf v := sub_left_injective hw_eq
    have hpt : intPt u = intPt v := by rw [hzOf_eq u hu, hzOf_eq v hv, hz_eq]
    exact intPt_injective hpt
  have hfin1 : ((L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 1).Finite := by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup Metric.isBounded_closedBall
  have hAp_le_ncard1 : (A_p.card : ℝ) ≤
      (((L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 1).ncard : ℝ) := by
    have himg : (fun u ↦ scaleInt M (w u)) '' (A_p : Set (ℕ × ℕ)) ⊆
        (L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 1 := by
      rintro _ ⟨u, hu, rfl⟩; exact hw_mem u hu
    have hnat : A_p.card ≤ ((L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 1).ncard := by
      calc A_p.card = (A_p : Set (ℕ × ℕ)).ncard := (Set.ncard_coe_finset A_p).symm
        _ = ((fun u ↦ scaleInt M (w u)) '' (A_p : Set (ℕ × ℕ))).ncard := hw_inj.ncard_image.symm
        _ ≤ ((L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 1).ncard :=
            Set.ncard_le_ncard himg hfin1
    exact_mod_cast hnat
  -- Index cutoff `k = #{r | lam r ≤ 1}`.
  set s_le1 : Finset (Fin d) := Finset.univ.filter fun r : Fin d ↦ lam r ≤ 1
  set k : ℕ := s_le1.card
  have hk_le : k ≤ d := by
    simpa only [k, s_le1, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun r : Fin d ↦ lam r ≤ 1)
  have hlt_k_iff : ∀ r : Fin d, (r : ℕ) < k ↔ lam r ≤ 1 := by
    intro r
    constructor
    · intro hr
      by_contra hnot
      rw [not_le] at hnot
      have hsub : s_le1 ⊆ Finset.Iio r := by
        intro j hj
        rw [Finset.mem_Iio]
        by_contra hjr
        rw [not_lt] at hjr
        linarith [(Finset.mem_filter.mp hj).2, hlam_mono hjr]
      have hle := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hle
      exact (not_le_of_gt hr) hle
    · intro hr
      have hsub : Finset.Iic r ⊆ s_le1 := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hlam_mono (Finset.mem_Iic.mp hj)).trans hr⟩
      have hle := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hle
      exact Nat.lt_of_succ_le hle
  -- Every lattice point in `closedBall 0 1` lies in `W_p = span {a 0, ..., a (k - 1)}`.
  let W_p : Submodule ℝ (Fin d → ℝ) :=
    Submodule.span ℝ (Set.range fun r : Fin k ↦ a (Fin.castLE hk_le r))
  have hmem_Wp : ∀ v ∈ (L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 1, v ∈ W_p := by
    intro v ⟨hvL, hvB⟩
    rcases lt_or_eq_of_le hk_le with hkd | hkd
    · have h1_lt : 1 < lam ⟨k, hkd⟩ := by
        rw [← not_le, ← hlt_k_iff]; simp
      have hgv : gauge (B₁ : Set (Fin d → ℝ)) v < ZLattice.successiveMin L B₁ (efin ⟨k, hkd⟩) :=
        ((hgauge_iff zero_lt_one v).mpr ((hball_iff zero_lt_one v).mp hvB)).trans_lt h1_lt
      have hspan := ZLattice.mem_span_image_Iio_of_gauge_lt_successiveMin hB₁_int ha_raw_lin
        (fun i ↦ (ha_raw i).1) (fun i ↦ (ha_raw i).2.le) hvL hgv
      refine Submodule.span_mono ?_ hspan
      rintro _ ⟨i, hi, rfl⟩
      have hi_lt : (i : ℕ) < k := by
        have : (i : ℕ) < (efin ⟨k, hkd⟩ : ℕ) := hi
        simpa [efin] using this
      refine ⟨⟨i, hi_lt⟩, ?_⟩
      change a_raw (efin ⟨i, hi_lt.trans hkd⟩) = a_raw i
      congr 1
    · have htop : W_p = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hlin_k : LinearIndependent ℝ (fun r : Fin k ↦ a (Fin.castLE hk_le r)) :=
          ha_lin.comp _ (Fin.castLE_injective hk_le)
        rw [finrank_span_eq_card hlin_k, Fintype.card_fin, hfinrank, hkd]
      rw [htop]; trivial
  -- Real linear evaluation map `Φ : (Fin d → ℝ) →ₗ[ℝ] ℝ × ℝ` with `Φ (scaleInt M z) = Q.eval z`.
  let Φ : (Fin d → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x ↦
        (∑ i : Fin d, x i * (2 * (M i : ℝ)) * ((Q.step i).1 : ℝ),
         ∑ i : Fin d, x i * (2 * (M i : ℝ)) * ((Q.step i).2 : ℝ))
      map_add' := fun x y ↦ by
        ext <;>
          simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst,
          Prod.smul_snd, mul_assoc, Finset.mul_sum] }
  have hΦ_scale : ∀ z : Fin d → ℤ,
      Φ (scaleInt M z) = (((Q.eval z).1 : ℝ), ((Q.eval z).2 : ℝ)) := by
    intro z
    have hmul : ∀ i : Fin d, scaleInt M z i * (2 * (M i : ℝ)) = (z i : ℝ) := fun i ↦ by
      have hMpos : (2 * (M i : ℝ)) ≠ 0 := by
        have : (1 : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hQ_pos i
        linarith
      dsimp only [scaleInt]; exact div_mul_cancel₀ _ hMpos
    ext
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hmul, Q.eval_def, Prod.fst_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [zsmul_eq_mul]
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hmul, Q.eval_def, Prod.snd_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [zsmul_eq_mul]
  let det2R : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun v w ↦ v.1 * w.2 - v.2 * w.1
  have hdet_v12 : det2R (Φ (scaleInt M (w u₂_nc))) (Φ (scaleInt M (w u₃_nc))) ≠ 0 := by
    rw [hΦ_scale, hΦ_scale, hw_eval u₂_nc hu₂_nc, hw_eval u₃_nc hu₃_nc]
    have hEq : det2R (((intPt u₂_nc - intPt u₁_nc).1 : ℝ), ((intPt u₂_nc - intPt u₁_nc).2 : ℝ))
        (((intPt u₃_nc - intPt u₁_nc).1 : ℝ), ((intPt u₃_nc - intPt u₁_nc).2 : ℝ)) =
        (det2 u₁_nc u₂_nc u₃_nc : ℝ) := by
      simp only [det2R, det2, intPt, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul]
    rw [hEq]
    exact Int.cast_ne_zero.mpr hdet_nc
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    have hbot : W_p = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hrange : Set.range (fun r : Fin k ↦ a (Fin.castLE hk_le r)) = ∅ := by
        ext y; simp [hk_eq0]
      rwa [show W_p = Submodule.span ℝ ∅ by simp [W_p, hrange], Submodule.span_empty,
        Submodule.mem_bot] at hx
    have hv2_zero : scaleInt M (w u₂_nc) = 0 := by
      have := hmem_Wp _ (hw_mem u₂_nc hu₂_nc)
      rwa [hbot, Submodule.mem_bot] at this
    rw [hv2_zero, map_zero] at hdet_v12
    exact hdet_v12 (by simp [det2R])
  have hd_pos : 0 < d := by omega
  let r0 : Fin d := ⟨0, hd_pos⟩
  have hlam0_le1 : lam r0 ≤ 1 := (hlt_k_iff r0).mp (by change 0 < k; omega)
  have he0_box : (e r0 : Fin (Q.dilate 2).dim → ℤ) ∈ (Q.dilate 2).box :=
    (AddCommGroup.CenteredProgression.mem_box (P := Q.dilate 2) (ℓ := e r0)).mpr fun i ↦ by
      have h1 := he_abs r0 i
      have h2 : |(e r0 i : ℝ)| ≤ ((2 * Q.length i : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (M i)]
      exact_mod_cast h2
  have hQe0_ne : Q.eval (e r0) ≠ 0 := by
    intro h0
    have hprop := hQ_prop
    rw [AddCommGroup.CenteredProgression.isKProper_def,
      AddCommGroup.CenteredProgression.isProper_def] at hprop
    have h0box : (0 : Fin d → ℤ) ∈ (Q.dilate 2).box := (Q.dilate 2).zero_mem_box
    have heq : e r0 = 0 := hprop (Finset.mem_coe.mpr he0_box) (Finset.mem_coe.mpr h0box)
      (by simpa [AddCommGroup.CenteredProgression.dilate_eval] using h0)
    have hlin0 : (fun i ↦ (e r0 i : ℝ)) = 0 := by ext i; simp [heq]
    exact he_lin.ne_zero r0 hlin0
  have hΦa0_ne : Φ (a r0) ≠ 0 := by
    rw [← he_scale r0, hΦ_scale]
    intro h0
    apply hQe0_ne
    exact Prod.ext (Int.cast_eq_zero.mp (congrArg Prod.fst h0))
      (Int.cast_eq_zero.mp (congrArg Prod.snd h0))
  -- Linear functional `ψ x = det2R (Φ (a 0)) (Φ x)`.
  let ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ det2R (Φ (a r0)) (Φ x)
      map_add' := fun x y ↦ by
        simp only [det2R, map_add, Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun c x ↦ by
        simp only [det2R, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }
  have hdet_zero_of_psi : ∀ x y : Fin d → ℝ, ψ x = 0 → ψ y = 0 → det2R (Φ x) (Φ y) = 0 := by
    intro x y hx hy
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, det2R] at hx hy ⊢
    have hnz : (Φ (a r0)).1 ≠ 0 ∨ (Φ (a r0)).2 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hΦa0_ne (Prod.ext hall.1 hall.2)
    rcases hnz with h1 | h2
    · apply (mul_eq_zero.mp (show (Φ (a r0)).1 * ((Φ x).1 * (Φ y).2 - (Φ x).2 * (Φ y).1) = 0 by
        calc (Φ (a r0)).1 * ((Φ x).1 * (Φ y).2 - (Φ x).2 * (Φ y).1)
            = (Φ x).1 * ((Φ (a r0)).1 * (Φ y).2 - (Φ (a r0)).2 * (Φ y).1) -
              (Φ y).1 * ((Φ (a r0)).1 * (Φ x).2 - (Φ (a r0)).2 * (Φ x).1) := by ring
          _ = 0 := by rw [hx, hy]; ring)).resolve_left h1
    · apply (mul_eq_zero.mp (show (Φ (a r0)).2 * ((Φ x).1 * (Φ y).2 - (Φ x).2 * (Φ y).1) = 0 by
        calc (Φ (a r0)).2 * ((Φ x).1 * (Φ y).2 - (Φ x).2 * (Φ y).1)
            = (Φ x).2 * ((Φ (a r0)).1 * (Φ y).2 - (Φ (a r0)).2 * (Φ y).1) -
              (Φ y).2 * ((Φ (a r0)).1 * (Φ x).2 - (Φ (a r0)).2 * (Φ x).1) := by ring
          _ = 0 := by rw [hx, hy]; ring)).resolve_left h2
  -- Existence of least index `j_star < k` with `det2Z (Q.eval (e 0)) (Q.eval (e j_star)) ≠ 0`.
  have hex_j : ∃ j : ℕ, ∃ hj : j < k,
      det2Z (Q.eval (e r0)) (Q.eval (e ⟨j, hj.trans_le hk_le⟩)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hWp_ker : W_p ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hz := hall r.1 r.2
      dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← he_scale r0, ← he_scale (Fin.castLE hk_le r), hΦ_scale, hΦ_scale]
      have hR : det2R (((Q.eval (e r0)).1 : ℝ), ((Q.eval (e r0)).2 : ℝ))
          (((Q.eval (e (Fin.castLE hk_le r))).1 : ℝ), ((Q.eval (e (Fin.castLE hk_le r))).2 : ℝ)) =
          (det2Z (Q.eval (e r0)) (Q.eval (e (Fin.castLE hk_le r))) : ℝ) := by
        simp only [det2R, det2Z, Int.cast_sub, Int.cast_mul]
      rw [hR]; exact_mod_cast hz
    have hψ2 : ψ (scaleInt M (w u₂_nc)) = 0 := hWp_ker (hmem_Wp _ (hw_mem u₂_nc hu₂_nc))
    have hψ3 : ψ (scaleInt M (w u₃_nc)) = 0 := hWp_ker (hmem_Wp _ (hw_mem u₃_nc hu₃_nc))
    exact hdet_v12 (hdet_zero_of_psi _ _ hψ2 hψ3)
  set j_star : ℕ := Nat.find hex_j
  obtain ⟨hj_lt_k, hdet_star⟩ := Nat.find_spec hex_j
  have hj_lt_d : j_star < d := hj_lt_k.trans_le hk_le
  let r_star : Fin d := ⟨j_star, hj_lt_d⟩
  have hlam_star_le1 : lam r_star ≤ 1 := (hlt_k_iff r_star).mp hj_lt_k
  have he_star_box : (e r_star : Fin (Q.dilate 2).dim → ℤ) ∈ (Q.dilate 2).box :=
    (AddCommGroup.CenteredProgression.mem_box (P := Q.dilate 2) (ℓ := e r_star)).mpr fun i ↦ by
      have h1 := he_abs r_star i
      have h2 : |(e r_star i : ℝ)| ≤ ((2 * Q.length i : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (M i)]
      exact_mod_cast h2
  have hj_min : ∀ r : Fin j_star,
      det2Z (Q.eval (e r0)) (Q.eval (e (Fin.castLE hj_lt_d.le r))) = 0 := by
    intro r
    have hnot_find := Nat.find_min hex_j r.isLt
    push Not at hnot_find
    exact hnot_find (r.isLt.trans hj_lt_k)
  -- Define `R_trans = ∏_{j_star ≤ r < k} (lam r)⁻¹`.
  let R_trans : ℝ := ∏ s : Fin (k - j_star), (lam ⟨j_star + s.1, by omega⟩)⁻¹
  have hR_trans_ge1 : 1 ≤ R_trans := by
    refine Finset.one_le_prod₀ fun s _ ↦ ?_
    have hle1 : lam ⟨j_star + s.1, by omega⟩ ≤ 1 :=
      (hlt_k_iff ⟨j_star + s.1, by omega⟩).mp (by change j_star + s.1 < k; omega)
    exact (one_le_inv₀ (hlam_pos _)).mpr hle1
  have hR_trans_pos : 0 < R_trans := by linarith
  -- Connect `∏ r : Fin d, max 1 (1 / lam r)` with `∏ r : Fin k, (lam r)⁻¹`.
  have hprod_max1 : ∏ r : Fin d, max 1 (1 / lam r) =
      ∏ r : Fin k, (lam (Fin.castLE hk_le r))⁻¹ := by
    let fk : Fin k ↪ Fin d := ⟨Fin.castLE hk_le, Fin.castLE_injective hk_le⟩
    rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map fk))]
    have hout : ∏ r ∈ Finset.univ \ Finset.univ.map fk, max 1 (1 / lam r) = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hnot_lt : ¬ (r : ℕ) < k := by
        intro hlt
        have hmem : r ∈ Finset.univ.map fk :=
          Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        exact (Finset.mem_sdiff.mp hr).2 hmem
      have hgt1 : 1 < lam r := not_le.mp (fun h ↦ hnot_lt ((hlt_k_iff r).mpr h))
      exact max_eq_left ((div_le_one (hlam_pos r)).mpr hgt1.le)
    rw [hout, one_mul, Finset.prod_map]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hle1 : lam (fk r) ≤ 1 := (hlt_k_iff (fk r)).mp r.isLt
    rw [one_div, max_eq_right ((one_le_inv₀ (hlam_pos _)).mpr hle1)]
    rfl
  -- Factor `∏ r : Fin k, (lam r)⁻¹ = (∏ r : Fin j_star, (lam r)⁻¹) * R_trans`.
  have hprod_split : ∏ r : Fin k, (lam (Fin.castLE hk_le r))⁻¹ =
      (∏ r : Fin j_star, (lam (Fin.castLE hj_lt_d.le r))⁻¹) * R_trans := by
    let e_sum : Fin j_star ⊕ Fin (k - j_star) ≃ Fin k :=
      (finSumFinEquiv).trans (finCongr (by omega : j_star + (k - j_star) = k))
    rw [← Equiv.prod_comp e_sum, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ ↦ ?_)
      (Finset.prod_congr rfl fun s _ ↦ ?_)
    · exact congrArg (fun x ↦ (lam x)⁻¹) (Fin.ext (by simp [e_sum, finSumFinEquiv]))
    · exact congrArg (fun x ↦ (lam x)⁻¹) (Fin.ext (by simp [e_sum, finSumFinEquiv]))
  -- Henk upper bound at `R = 1`.
  have hhenk1 := (ZLattice.ncard_inter_closedBall_bounds L zero_lt_one).2
  have hprod_efin : ∀ R : ℝ, ∏ i : Fin (Module.finrank ℝ (Fin d → ℝ)),
      max 1 (R / ZLattice.successiveMin L B₁ i) = ∏ r : Fin d, max 1 (R / lam r) := by
    intro R
    exact (Equiv.prod_comp efin (fun i ↦ max 1 (R / ZLattice.successiveMin L B₁ i))).symm
  rw [hprod_efin 1, hfinrank, hprod_max1] at hhenk1
  -- Bound (A): `|intBox M (lam r0)| ≤ (6 * (1 + d^2))^d * Q.volume / r₀`.
  have hbox0 : ((intBox M (lam r0)).card : ℝ) ≤
      (6 * (1 + (d : ℝ) ^ 2)) ^ d * (Q.volume : ℝ) / (r₀ : ℝ) := by
    have hle_b := card_intBox_le_prod_of_linearIndependent hQ_pos
      (he_lin.comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le))
      (hlam_pos r0).le hlam0_le1
      (fun r ↦ hlam_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      (fun r i ↦ he_abs (Fin.castLE hk_le r) i)
    have hvol : (∏ i : Fin d, (2 * (M i : ℝ) + 1)) = (Q.volume : ℝ) := by
      rw [Q.volume_def, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast; rfl
    rw [hvol] at hle_b
    have hinv_cancel : (∏ r : Fin k, lam (Fin.castLE hk_le r)) *
        (∏ r : Fin k, (lam (Fin.castLE hk_le r))⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun r _ ↦ mul_inv_cancel₀ (hlam_pos _).ne'
    have hr0_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
    have hr0_le : (r₀ : ℝ) ≤ (2 * (1 + (d : ℝ) ^ 2)) ^ d *
        ∏ r : Fin k, (lam (Fin.castLE hk_le r))⁻¹ :=
      (by exact_mod_cast hcard : (r₀ : ℝ) ≤ (A_p.card : ℝ)).trans (hAp_le_ncard1.trans hhenk1)
    have hprod_k_nn : 0 ≤ ∏ r : Fin k, lam (Fin.castLE hk_le r) :=
      Finset.prod_nonneg fun r _ ↦ (hlam_pos _).le
    rw [le_div_iff₀ hr0_pos]
    calc ((intBox M (lam r0)).card : ℝ) * (r₀ : ℝ)
        ≤ ((3 : ℝ) ^ d * (Q.volume : ℝ) * (∏ r : Fin k, lam (Fin.castLE hk_le r))) *
            ((2 * (1 + (d : ℝ) ^ 2)) ^ d * ∏ r : Fin k, (lam (Fin.castLE hk_le r))⁻¹) :=
          mul_le_mul hle_b hr0_le hr0_pos.le (by positivity)
      _ = ((3 : ℝ) ^ d * (2 * (1 + (d : ℝ) ^ 2)) ^ d) * (Q.volume : ℝ) *
            ((∏ r : Fin k, lam (Fin.castLE hk_le r)) *
              (∏ r : Fin k, (lam (Fin.castLE hk_le r))⁻¹)) := by ring
      _ = (6 * (1 + (d : ℝ) ^ 2)) ^ d * (Q.volume : ℝ) := by
          rw [hinv_cancel, mul_one, ← mul_pow]; congr 1; ring
  -- Bound (B): `|intBox M (lam r_star)| ≤ 3 ^ d * Q.volume / R_trans`.
  have hbox_star : ((intBox M (lam r_star)).card : ℝ) ≤
      (3 : ℝ) ^ d * (Q.volume : ℝ) / R_trans := by
    let idxS : Fin (k - j_star) → Fin d := fun s ↦ ⟨j_star + s.1, by omega⟩
    have hidxS_inj : Function.Injective idxS := fun s₁ s₂ h ↦ by
      have : j_star + s₁.1 = j_star + s₂.1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    have hle_s := card_intBox_le_prod_of_linearIndependent hQ_pos
      (he_lin.comp idxS hidxS_inj)
      (hlam_pos r_star).le hlam_star_le1
      (fun s ↦ hlam_mono (Fin.mk_le_mk.mpr (by omega : j_star ≤ j_star + s.1)))
      (fun s i ↦ he_abs (idxS s) i)
    have hvol : (∏ i : Fin d, (2 * (M i : ℝ) + 1)) = (Q.volume : ℝ) := by
      rw [Q.volume_def, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast; rfl
    rw [hvol] at hle_s
    have hprod_inv : ∏ s : Fin (k - j_star), lam (idxS s) = R_trans⁻¹ := by
      dsimp only [R_trans, idxS]
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun s _ ↦ (inv_inv _).symm
    rw [hprod_inv, ← div_eq_mul_inv] at hle_s
    exact hle_s
  -- Bound (C): quotient coset packing by `V_p = span {a 0, ..., a (j_star - 1)}`.
  let V_p : Submodule ℝ (Fin d → ℝ) :=
    Submodule.span ℝ (Set.range fun r : Fin j_star ↦ a (Fin.castLE hj_lt_d.le r))
  have hVp_ker : V_p ≤ LinearMap.ker ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← he_scale r0, ← he_scale (Fin.castLE hj_lt_d.le r), hΦ_scale, hΦ_scale]
    have hR : det2R (((Q.eval (e r0)).1 : ℝ), ((Q.eval (e r0)).2 : ℝ))
        (((Q.eval (e (Fin.castLE hj_lt_d.le r))).1 : ℝ),
          ((Q.eval (e (Fin.castLE hj_lt_d.le r))).2 : ℝ)) =
        (det2Z (Q.eval (e r0)) (Q.eval (e (Fin.castLE hj_lt_d.le r))) : ℝ) := by
      simp only [det2R, det2Z, Int.cast_sub, Int.cast_mul]
    rw [hR]; exact_mod_cast hj_min r
  let q := V_p.mkQ
  let Classes : Finset ((Fin d → ℝ) ⧸ V_p) := A_p.image fun u ↦ q (scaleInt M (w u))
  have hClasses_ne : Classes.Nonempty :=
    ⟨q (scaleInt M (w u₁_nc)), Finset.mem_image_of_mem _ hu₁_nc⟩
  -- Build lattice packing set `Sidx` inside `L ∩ V_p ∩ closedBall 0 (1 / 2)`.
  let m_V : Fin j_star → ℕ := fun r ↦
    ⌊(1 / 2 : ℝ) / ((d : ℝ) * lam (Fin.castLE hj_lt_d.le r))⌋₊
  let Sidx : Finset (Fin j_star → ℤ) :=
    Fintype.piFinset fun r ↦ Finset.Icc (-(m_V r : ℤ)) (m_V r : ℤ)
  let f_V : (Fin j_star → ℤ) → (Fin d → ℝ) :=
    fun c ↦ ∑ r : Fin j_star, c r • a (Fin.castLE hj_lt_d.le r)
  have hfV_inj : Function.Injective f_V := by
    intro c₁ c₂ hc
    have hlin_j : LinearIndependent ℝ (fun r : Fin j_star ↦ a (Fin.castLE hj_lt_d.le r)) :=
      ha_lin.comp _ (Fin.castLE_injective hj_lt_d.le)
    have hzero : ∑ r : Fin j_star, ((c₁ r - c₂ r : ℤ) : ℝ) • a (Fin.castLE hj_lt_d.le r) = 0 := by
      have hsub : f_V c₁ - f_V c₂ = 0 := sub_eq_zero.mpr hc
      simpa only [f_V, ← Finset.sum_sub_distrib, ← sub_smul, ← Int.cast_smul_eq_zsmul ℝ,
        Int.cast_sub] using hsub
    have hcoeff := linearIndependent_iff'.1 hlin_j Finset.univ _ hzero
    ext r
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp (hcoeff r (Finset.mem_univ r)))
  have hfV_L : ∀ c : Fin j_star → ℤ, f_V c ∈ L := fun c ↦
    L.sum_mem fun r _ ↦ zsmul_mem (ha_L _) (c r)
  have hfV_Vp : ∀ c : Fin j_star → ℤ, f_V c ∈ V_p := fun c ↦
    V_p.sum_mem fun r _ ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact V_p.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
  have hfV_ball : ∀ c ∈ Sidx, f_V c ∈ Metric.closedBall (0 : Fin d → ℝ) (1 / 2) := by
    intro c hc
    rw [hball_iff (by norm_num : (0 : ℝ) < 1 / 2)]
    intro i
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have h1 : |f_V c i| ≤ ∑ r : Fin j_star, |(c r : ℝ)| * |a (Fin.castLE hj_lt_d.le r) i| := by
      rw [show f_V c i = ∑ r : Fin j_star, (c r : ℝ) * a (Fin.castLE hj_lt_d.le r) i by
        simp [f_V, Finset.sum_apply, zsmul_eq_mul]]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ ↦ by rw [abs_mul])
    have h2 : ∑ r : Fin j_star, |(c r : ℝ)| * |a (Fin.castLE hj_lt_d.le r) i| ≤
        ∑ _r : Fin j_star, (1 / 2 : ℝ) / (d : ℝ) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hcr := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hc) r)
      have habs_c : |(c r : ℝ)| ≤ (m_V r : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hcr.1, by exact_mod_cast hcr.2⟩
      have hlpos := hlam_pos (Fin.castLE hj_lt_d.le r)
      have hm_le : (m_V r : ℝ) ≤ (1 / 2 : ℝ) / ((d : ℝ) * lam (Fin.castLE hj_lt_d.le r)) :=
        Nat.floor_le (by positivity)
      calc |(c r : ℝ)| * |a (Fin.castLE hj_lt_d.le r) i|
          ≤ ((1 / 2 : ℝ) / ((d : ℝ) * lam (Fin.castLE hj_lt_d.le r))) *
              lam (Fin.castLE hj_lt_d.le r) :=
            mul_le_mul (habs_c.trans hm_le) (ha_abs _ i) (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) / (d : ℝ) := by field_simp [hlpos.ne', hd_real_pos.ne']
    have h3 : (∑ _r : Fin j_star, (1 / 2 : ℝ) / (d : ℝ)) ≤ 1 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hj_d : (j_star : ℝ) ≤ (d : ℝ) := by exact_mod_cast hj_lt_d.le
      calc (j_star : ℝ) * ((1 / 2 : ℝ) / (d : ℝ))
          ≤ (d : ℝ) * ((1 / 2 : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hj_d (by positivity)
        _ = 1 / 2 := by field_simp [hd_real_pos.ne']
    exact h1.trans (h2.trans h3)
  have hSidx_lb : ((2 * (d : ℝ))⁻¹) ^ d *
      (∏ r : Fin j_star, (lam (Fin.castLE hj_lt_d.le r))⁻¹) ≤ (Sidx.card : ℝ) := by
    have hcard_S : (Sidx.card : ℝ) = ∏ r : Fin j_star, (2 * (m_V r : ℝ) + 1) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Int.card_Icc]
      have htoNat : ((m_V r : ℤ) + 1 - -(m_V r : ℤ)).toNat = 2 * m_V r + 1 := by omega
      rw [htoNat]; push_cast; ring
    rw [hcard_S]
    have h2d_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      linarith
    have hpow_le : ((2 * (d : ℝ))⁻¹) ^ d ≤ ((2 * (d : ℝ))⁻¹) ^ j_star :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h2d_ge1) hj_lt_d.le
    calc ((2 * (d : ℝ))⁻¹) ^ d * (∏ r : Fin j_star, (lam (Fin.castLE hj_lt_d.le r))⁻¹)
        ≤ ((2 * (d : ℝ))⁻¹) ^ j_star * (∏ r : Fin j_star, (lam (Fin.castLE hj_lt_d.le r))⁻¹) :=
          mul_le_mul_of_nonneg_right hpow_le
            (Finset.prod_nonneg fun r _ ↦ inv_nonneg.mpr (hlam_pos _).le)
      _ = ∏ r : Fin j_star, ((2 * (d : ℝ))⁻¹ * (lam (Fin.castLE hj_lt_d.le r))⁻¹) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ r : Fin j_star, (2 * (m_V r : ℝ) + 1) := by
          refine Finset.prod_le_prod₀
            (fun r _ ↦ mul_nonneg (by positivity) (inv_nonneg.mpr (hlam_pos _).le)) fun r _ ↦ ?_
          have hlt : (1 / 2 : ℝ) / ((d : ℝ) * lam (Fin.castLE hj_lt_d.le r)) < (m_V r : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have heq : (2 * (d : ℝ))⁻¹ * (lam (Fin.castLE hj_lt_d.le r))⁻¹ =
              (1 / 2 : ℝ) / ((d : ℝ) * lam (Fin.castLE hj_lt_d.le r)) := by
            have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            have hl_ne : lam (Fin.castLE hj_lt_d.le r) ≠ 0 := (hlam_pos _).ne'
            field_simp [hd_ne, hl_ne]
          rw [heq]
          linarith [Nat.cast_nonneg (α := ℝ) (m_V r)]
  -- Pack `Classes ×ˢ Sidx` injectively into `L ∩ closedBall 0 2`.
  have hex_rep : ∀ cls ∈ Classes, ∃ u ∈ A_p, q (scaleInt M (w u)) = cls := fun cls hcls ↦
    Finset.mem_image.mp hcls
  let tRep : ((Fin d → ℝ) ⧸ V_p) → (Fin d → ℝ) := fun cls ↦
    if hcls : cls ∈ Classes then scaleInt M (w (hex_rep cls hcls).choose) else 0
  have htRep_mem : ∀ cls ∈ Classes,
      tRep cls ∈ (L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 1 := fun cls hcls ↦ by
    dsimp only [tRep]; simp only [hcls, ↓reduceDIte]
    exact hw_mem _ (hex_rep cls hcls).choose_spec.1
  have htRep_q : ∀ cls ∈ Classes, q (tRep cls) = cls := fun cls hcls ↦ by
    dsimp only [tRep]; simp only [hcls, ↓reduceDIte]
    exact (hex_rep cls hcls).choose_spec.2
  let pack : ((Fin d → ℝ) ⧸ V_p) × (Fin j_star → ℤ) → (Fin d → ℝ) :=
    fun z ↦ tRep z.1 + f_V z.2
  have hpack_mem : ∀ z ∈ Classes ×ˢ Sidx,
      pack z ∈ (L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 2 := by
    rintro ⟨cls, c⟩ hz
    rcases Finset.mem_product.mp hz with ⟨hcls, hc⟩
    have ht := htRep_mem cls hcls
    have hfB := hfV_ball c hc
    refine ⟨L.add_mem ht.1 (hfV_L c), (hball_iff (by norm_num : (0 : ℝ) < 2) _).mpr fun i ↦ ?_⟩
    have hti := (hball_iff zero_lt_one _).mp ht.2 i
    have hfi := (hball_iff (by norm_num : (0 : ℝ) < 1 / 2) _).mp hfB i
    have htri := abs_add_le (tRep cls i) (f_V c i)
    change |tRep cls i + f_V c i| ≤ 2
    linarith
  have hpack_inj : Set.InjOn pack ((Classes ×ˢ Sidx : Finset _) : Set _) := by
    rintro ⟨cls₁, c₁⟩ h₁ ⟨cls₂, c₂⟩ h₂ heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h₁) with ⟨hcls₁, _⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h₂) with ⟨hcls₂, _⟩
    have hqeq : q (pack (cls₁, c₁)) = q (pack (cls₂, c₂)) := congrArg q heq
    have hq1 : q (pack (cls₁, c₁)) = cls₁ := by
      have hz1 : q (f_V c₁) = 0 := LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hfV_Vp c₁)
      rw [show pack (cls₁, c₁) = tRep cls₁ + f_V c₁ from rfl, map_add, htRep_q cls₁ hcls₁,
        hz1, add_zero]
    have hq2 : q (pack (cls₂, c₂)) = cls₂ := by
      have hz2 : q (f_V c₂) = 0 := LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hfV_Vp c₂)
      rw [show pack (cls₂, c₂) = tRep cls₂ + f_V c₂ from rfl, map_add, htRep_q cls₂ hcls₂,
        hz2, add_zero]
    have hcls_eq : cls₁ = cls₂ := hq1.symm.trans (hqeq.trans hq2)
    subst hcls_eq
    have hf_eq : f_V c₁ = f_V c₂ := add_left_cancel heq
    exact Prod.ext rfl (hfV_inj hf_eq)
  have hfin2 : ((L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 2).Finite := by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup Metric.isBounded_closedBall
  have hpack_card : (Classes.card : ℝ) * (Sidx.card : ℝ) ≤
      (((L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 2).ncard : ℝ) := by
    have himg : pack '' ((Classes ×ˢ Sidx : Finset _) : Set _) ⊆
        (L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 2 := by
      rintro _ ⟨z, hz, rfl⟩; exact hpack_mem z (Finset.mem_coe.mp hz)
    have hnat : Classes.card * Sidx.card ≤
        ((L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 2).ncard := by
      let CS_set : Set (((Fin d → ℝ) ⧸ V_p) × (Fin j_star → ℤ)) := ↑(Classes ×ˢ Sidx)
      have h1 : (Classes ×ˢ Sidx).card = CS_set.ncard := (Set.ncard_coe_finset _).symm
      have h2 : CS_set.ncard = (pack '' CS_set).ncard := hpack_inj.ncard_image.symm
      calc Classes.card * Sidx.card = (Classes ×ˢ Sidx).card := (Finset.card_product _ _).symm
        _ = CS_set.ncard := h1
        _ = (pack '' CS_set).ncard := h2
        _ ≤ ((L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 2).ncard :=
            Set.ncard_le_ncard himg hfin2
    exact_mod_cast hnat
  have hhenk2 := (ZLattice.ncard_inter_closedBall_bounds L (by norm_num : (0 : ℝ) < 2)).2
  rw [hprod_efin 2, hfinrank] at hhenk2
  have hmax2 : ∏ r : Fin d, max 1 (2 / lam r) ≤ (2 : ℝ) ^ d * ∏ r : Fin d, max 1 (1 / lam r) := by
    calc ∏ r : Fin d, max 1 (2 / lam r)
        ≤ ∏ r : Fin d, (2 * max 1 (1 / lam r)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r _ ↦ max_le ?_ ?_
          · linarith [le_max_left (1 : ℝ) (1 / lam r)]
          · rw [show (2 : ℝ) / lam r = 2 * (1 / lam r) by ring]
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      _ = (2 : ℝ) ^ d * ∏ r : Fin d, max 1 (1 / lam r) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hClasses_ub : (Classes.card : ℝ) ≤
      (8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d * R_trans := by
    set P_j : ℝ := ∏ r : Fin j_star, (lam (Fin.castLE hj_lt_d.le r))⁻¹
    have hPj_pos : 0 < P_j := Finset.prod_pos fun r _ ↦ inv_pos.mpr (hlam_pos _)
    have h2d_pos : (0 : ℝ) < ((2 * (d : ℝ))⁻¹) ^ d := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      positivity
    have hmul_le : (Classes.card : ℝ) * (((2 * (d : ℝ))⁻¹) ^ d * P_j) ≤
        (2 * (1 + (d : ℝ) ^ 2)) ^ d * ((2 : ℝ) ^ d * (P_j * R_trans)) := by
      calc (Classes.card : ℝ) * (((2 * (d : ℝ))⁻¹) ^ d * P_j)
          ≤ (Classes.card : ℝ) * (Sidx.card : ℝ) :=
            mul_le_mul_of_nonneg_left hSidx_lb (Nat.cast_nonneg _)
        _ ≤ (((L : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) 2).ncard : ℝ) := hpack_card
        _ ≤ (2 * (1 + (d : ℝ) ^ 2)) ^ d * ∏ r : Fin d, max 1 (2 / lam r) := hhenk2
        _ ≤ (2 * (1 + (d : ℝ) ^ 2)) ^ d * ((2 : ℝ) ^ d * ∏ r : Fin d, max 1 (1 / lam r)) :=
            mul_le_mul_of_nonneg_left hmax2 (by positivity)
        _ = (2 * (1 + (d : ℝ) ^ 2)) ^ d * ((2 : ℝ) ^ d * (P_j * R_trans)) := by
            rw [hprod_max1, hprod_split]
    have hcancel : (8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d * R_trans *
        (((2 * (d : ℝ))⁻¹) ^ d * P_j) =
        (2 * (1 + (d : ℝ) ^ 2)) ^ d * ((2 : ℝ) ^ d * (P_j * R_trans)) := by
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hpow_eq : (8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d * ((2 * (d : ℝ))⁻¹) ^ d =
          (2 * (1 + (d : ℝ) ^ 2)) ^ d * (2 : ℝ) ^ d := by
        rw [← mul_pow, ← mul_pow]
        congr 1; field_simp [hd_ne]; ring
      calc (8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d * R_trans * (((2 * (d : ℝ))⁻¹) ^ d * P_j)
          = ((8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d * ((2 * (d : ℝ))⁻¹) ^ d) * (P_j * R_trans) := by
            ring
        _ = (2 * (1 + (d : ℝ) ^ 2)) ^ d * (2 : ℝ) ^ d * (P_j * R_trans) := by rw [hpow_eq]
        _ = (2 * (1 + (d : ℝ) ^ 2)) ^ d * ((2 : ℝ) ^ d * (P_j * R_trans)) := by ring
    exact le_of_mul_le_mul_right (hmul_le.trans_eq hcancel.symm) (mul_pos h2d_pos hPj_pos)
  -- Pigeonhole a heavy coset `cls₀ ∈ Classes` yielding a collinear subset `S_col ⊆ A_p`.
  have hsum_fib : ∑ cls ∈ Classes, (A_p.filter fun u ↦ q (scaleInt M (w u)) = cls).card =
      A_p.card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := A_p) (t := Classes)
      (g := fun u ↦ q (scaleInt M (w u))) (fun u hu ↦ Finset.mem_image_of_mem _ hu) (fun _ ↦ 1)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun cls _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
  obtain ⟨cls₀, hcls₀, hmax_cls⟩ := Finset.exists_max_image Classes
    (fun cls ↦ (A_p.filter fun u ↦ q (scaleInt M (w u)) = cls).card) hClasses_ne
  set S_col := A_p.filter fun u ↦ q (scaleInt M (w u)) = cls₀
  have hAp_le_mul : A_p.card ≤ Classes.card * S_col.card := by
    calc A_p.card = ∑ cls ∈ Classes, (A_p.filter fun u ↦ q (scaleInt M (w u)) = cls).card :=
          hsum_fib.symm
      _ ≤ ∑ _cls ∈ Classes, S_col.card := Finset.sum_le_sum hmax_cls
      _ = Classes.card * S_col.card := by rw [Finset.sum_const, smul_eq_mul]
  have hScol_nc : ¬ IsNonCollinear S_col := by
    rintro ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, hdet_v⟩
    rcases Finset.mem_filter.mp hv₁ with ⟨hv₁A, hq₁⟩
    rcases Finset.mem_filter.mp hv₂ with ⟨hv₂A, hq₂⟩
    rcases Finset.mem_filter.mp hv₃ with ⟨hv₃A, hq₃⟩
    have hdiff2 : scaleInt M (w v₂ - w v₁) ∈ V_p := by
      have hsc : scaleInt M (w v₂ - w v₁) = scaleInt M (w v₂) - scaleInt M (w v₁) := by
        ext i; simp [scaleInt, sub_div]
      rw [hsc, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      change q (scaleInt M (w v₂)) - q (scaleInt M (w v₁)) = 0
      rw [hq₂, hq₁, sub_self]
    have hdiff3 : scaleInt M (w v₃ - w v₁) ∈ V_p := by
      have hsc : scaleInt M (w v₃ - w v₁) = scaleInt M (w v₃) - scaleInt M (w v₁) := by
        ext i; simp [scaleInt, sub_div]
      rw [hsc, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      change q (scaleInt M (w v₃)) - q (scaleInt M (w v₁)) = 0
      rw [hq₃, hq₁, sub_self]
    have h0 := hdet_zero_of_psi _ _ (hVp_ker hdiff2) (hVp_ker hdiff3)
    rw [hΦ_scale, hΦ_scale, Q.eval_sub (w v₂) (w v₁), Q.eval_sub (w v₃) (w v₁),
      hw_eval v₂ hv₂A, hw_eval v₁ hv₁A, hw_eval v₃ hv₃A] at h0
    have hsub2 : intPt v₂ - intPt u₁_nc - (intPt v₁ - intPt u₁_nc) = intPt v₂ - intPt v₁ := by abel
    have hsub3 : intPt v₃ - intPt u₁_nc - (intPt v₁ - intPt u₁_nc) = intPt v₃ - intPt v₁ := by abel
    rw [hsub2, hsub3] at h0
    have hEq : det2R (((intPt v₂ - intPt v₁).1 : ℝ), ((intPt v₂ - intPt v₁).2 : ℝ))
        (((intPt v₃ - intPt v₁).1 : ℝ), ((intPt v₃ - intPt v₁).2 : ℝ)) =
        (det2 v₁ v₂ v₃ : ℝ) := by
      simp only [det2R, det2, intPt, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul]
    rw [hEq] at h0
    exact hdet_v (Int.cast_eq_zero.mp h0)
  have hr0_Scol : (r₀ : ℝ) ≤
      (8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d * R_trans * (S_col.card : ℝ) := by
    calc (r₀ : ℝ) ≤ (A_p.card : ℝ) := by exact_mod_cast hcard
      _ ≤ (Classes.card : ℝ) * (S_col.card : ℝ) := by exact_mod_cast hAp_le_mul
      _ ≤ ((8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d * R_trans) * (S_col.card : ℝ) :=
          mul_le_mul_of_nonneg_right hClasses_ub (Nat.cast_nonneg _)
  have hp_dvd_det : (p : ℤ) ∣ det2Z (Q.eval (e r0)) (Q.eval (e r_star)) :=
    prime_dvd_det2Z_of_linearForm hp hnot (he_dvd r0) (he_dvd r_star)
  refine ⟨e r0, e r_star, lam r0, lam r_star, R_trans, S_col,
    hlam_pos r0, hlam0_le1, hlam_pos r_star, hlam_star_le1, hR_trans_ge1,
    mem_intBox_of_abs_le (he_abs r0),
    mem_intBox_of_abs_le (he_abs r_star),
    he0_box, he_star_box, hdet_star, hp_dvd_det,
    hbox0, hbox_star, Finset.filter_subset _ A_p, hScol_nc, hr0_Scol⟩

/-! ### 4. Combined Two-Branch Upper Bound on Non-Collinear GAP Primes -/

/-- **Two-branch upper bound on non-collinear GAP primes**:
for any threshold `R₀ ≥ 1` such that `T_line := ⌊r₀ / ((8 * d * (1 + d^2))^d * R₀)⌋₊ ≥ 2`,
assuming `8 * (L₁ * L₂) < p_min ^ 2` and `(Q.dilate 2).toFinset ⊆ [-2*L₁, 2*L₁] × [-2*L₂, 2*L₂]`,
the number of non-heavy free primes `p ∈ P_nc_star` having a non-collinear slice of size `≥ r₀`
inside `U ∩ (x₀ + Q)` satisfies
`|P_nc_star| ≤ (18 * (1 + d^2))^d * Q.volume^2 / (r₀ * R₀)
              + (3 * R + 1) * 4096 * (|U|^2 / T_line^3 + |U| / T_line)`. -/
theorem noncollinear_gap_primes_upper_bound
    {L₁ L₂ p_min R r₀ : ℕ} {c a₁ a₂ : ℤ} {x₀ : ℤ × ℤ} {R₀ : ℝ}
    {Q : AddCommGroup.CenteredProgression (ℤ × ℤ)}
    {P_nc P_nc_star : Finset ℕ} {U : Finset (ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hr₀ : 1 ≤ r₀) (hR₀ : 1 ≤ R₀)
    (hQ_pos : ∀ i, 1 ≤ Q.length i) (hQ_prop : Q.IsKProper 2)
    (hQ_box : ∀ g ∈ (Q.dilate 2).toFinset, |g.1| ≤ 2 * (L₁ : ℤ) ∧ |g.2| ≤ 2 * (L₂ : ℤ))
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hmaxL : max L₁ L₂ ≤ p_min)
    (hpmin_sq : 8 * (L₁ * L₂) < p_min ^ 2)
    (hU : U ⊆ Finset.range L₁ ×ˢ Finset.range L₂)
    (hP_sub : P_nc_star ⊆ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R)
    (hslices : ∀ p ∈ P_nc_star, ∃ A_p ⊆ U, IsNonCollinear A_p ∧ r₀ ≤ A_p.card ∧
      (∀ u ∈ A_p, (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
      (∀ u ∈ A_p, ∃ z ∈ Q.box, intPt u = x₀ + Q.eval z))
    (hT_ge2 : 2 ≤ ⌊(r₀ : ℝ) /
      ((8 * (Q.dim : ℝ) * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim * R₀)⌋₊) :
    let T_line : ℕ := ⌊(r₀ : ℝ) /
      ((8 * (Q.dim : ℝ) * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim * R₀)⌋₊
    (P_nc_star.card : ℝ) ≤
      (18 * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim * (Q.volume : ℝ) ^ 2 / ((r₀ : ℝ) * R₀) +
      (3 * (R : ℝ) + 1) * 4096 *
        ((U.card : ℝ) ^ 2 * ((T_line : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (T_line : ℝ)⁻¹) := by
  classical
  dsimp only
  set d : ℕ := Q.dim
  set C_d : ℝ := (8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d
  set T_line : ℕ := ⌊(r₀ : ℝ) / (C_d * R₀)⌋₊
  have hB := Finset.range L₁ ×ˢ Finset.range L₂
  have hdata : ∀ p ∈ P_nc_star,
      ∃ (e₀ e_star : Fin d → ℤ) (lam₀ lam_star R_trans : ℝ) (S_col : Finset (ℕ × ℕ)),
        0 < lam₀ ∧ lam₀ ≤ 1 ∧ 0 < lam_star ∧ lam_star ≤ 1 ∧ 1 ≤ R_trans ∧
        e₀ ∈ intBox Q.length lam₀ ∧ e_star ∈ intBox Q.length lam_star ∧
        e₀ ∈ (Q.dilate 2).box ∧ e_star ∈ (Q.dilate 2).box ∧
        det2Z (Q.eval e₀) (Q.eval e_star) ≠ 0 ∧
        (p : ℤ) ∣ det2Z (Q.eval e₀) (Q.eval e_star) ∧
        ((intBox Q.length lam₀).card : ℝ) ≤
          (6 * (1 + (d : ℝ) ^ 2)) ^ d * (Q.volume : ℝ) / (r₀ : ℝ) ∧
        ((intBox Q.length lam_star).card : ℝ) ≤
          (3 : ℝ) ^ d * (Q.volume : ℝ) / R_trans ∧
        S_col ⊆ U ∧ ¬ IsNonCollinear S_col ∧
        (∀ u ∈ S_col, (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (r₀ : ℝ) ≤ C_d * R_trans * (S_col.card : ℝ) := by
    intro p hp
    obtain ⟨A_p, hAU, hnc, hcard, hAdiv, hAgap⟩ := hslices p hp
    have hp_nc := nonHeavyFreePrimes_subset (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R (hP_sub hp)
    obtain ⟨e₀, e_star, lam₀, lam_star, R_trans, S_col, hl0p, hl01, hlsp, hls1, hRt1,
      he0_in, hes_in, he0_b, hes_b, hdet_ne, hdet_dvd, hbx0, hbxs, hSsub, hSnc, hSbd⟩ :=
      prime_lattice_branch_dichotomy hQ_pos hQ_prop (hP_prime p hp_nc) (hP_not p hp_nc)
        hr₀ hnc hcard hAdiv hAgap
    exact ⟨e₀, e_star, lam₀, lam_star, R_trans, S_col, hl0p, hl01, hlsp, hls1, hRt1,
      he0_in, hes_in, he0_b, hes_b, hdet_ne, hdet_dvd, hbx0, hbxs,
      hSsub.trans hAU, hSnc, fun u hu ↦ hAdiv u (hSsub hu), hSbd⟩
  let e₀Of : ℕ → (Fin d → ℤ) := fun p ↦
    if hp : p ∈ P_nc_star then (hdata p hp).choose else 0
  let eStarOf : ℕ → (Fin d → ℤ) := fun p ↦
    if hp : p ∈ P_nc_star then (hdata p hp).choose_spec.choose else 0
  let lam₀Of : ℕ → ℝ := fun p ↦
    if hp : p ∈ P_nc_star then (hdata p hp).choose_spec.choose_spec.choose else 0
  let lamStarOf : ℕ → ℝ := fun p ↦
    if hp : p ∈ P_nc_star then (hdata p hp).choose_spec.choose_spec.choose_spec.choose else 0
  let RtransOf : ℕ → ℝ := fun p ↦
    if hp : p ∈ P_nc_star then
      (hdata p hp).choose_spec.choose_spec.choose_spec.choose_spec.choose
    else 0
  let ScolOf : ℕ → Finset (ℕ × ℕ) := fun p ↦
    if hp : p ∈ P_nc_star then
      (hdata p hp).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    else ∅
  have hspec : ∀ p (hp : p ∈ P_nc_star),
      0 < lam₀Of p ∧ lam₀Of p ≤ 1 ∧ 0 < lamStarOf p ∧ lamStarOf p ≤ 1 ∧ 1 ≤ RtransOf p ∧
      e₀Of p ∈ intBox Q.length (lam₀Of p) ∧ eStarOf p ∈ intBox Q.length (lamStarOf p) ∧
      e₀Of p ∈ (Q.dilate 2).box ∧ eStarOf p ∈ (Q.dilate 2).box ∧
      det2Z (Q.eval (e₀Of p)) (Q.eval (eStarOf p)) ≠ 0 ∧
      (p : ℤ) ∣ det2Z (Q.eval (e₀Of p)) (Q.eval (eStarOf p)) ∧
      ((intBox Q.length (lam₀Of p)).card : ℝ) ≤
        (6 * (1 + (d : ℝ) ^ 2)) ^ d * (Q.volume : ℝ) / (r₀ : ℝ) ∧
      ((intBox Q.length (lamStarOf p)).card : ℝ) ≤
        (3 : ℝ) ^ d * (Q.volume : ℝ) / RtransOf p ∧
      ScolOf p ⊆ U ∧ ¬ IsNonCollinear (ScolOf p) ∧
      (∀ u ∈ ScolOf p, (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
      (r₀ : ℝ) ≤ C_d * RtransOf p * ((ScolOf p).card : ℝ) := by
    intro p hp
    dsimp only [e₀Of, eStarOf, lam₀Of, lamStarOf, RtransOf, ScolOf]
    simp only [hp, ↓reduceDIte]
    exact (hdata p hp).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  set P₁ := P_nc_star.filter fun p ↦ R₀ ≤ RtransOf p
  set P₂ := P_nc_star.filter fun p ↦ ¬ (R₀ ≤ RtransOf p)
  have hsplit : P_nc_star.card = P₁.card + P₂.card :=
    (Finset.card_filter_add_card_filter_not (s := P_nc_star) (p := fun p ↦ R₀ ≤ RtransOf p)).symm
  -- Branch 1: `P₁` injects into `intBox M (max lam₀) ×ˢ intBox M (max lamStar)`.
  have hP₁_ub : (P₁.card : ℝ) ≤
      (18 * (1 + (d : ℝ) ^ 2)) ^ d * (Q.volume : ℝ) ^ 2 / ((r₀ : ℝ) * R₀) := by
    rcases P₁.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hr0_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
      positivity
    · obtain ⟨p₀, hp₀, hmax₀⟩ := Finset.exists_max_image P₁ lam₀Of hne
      obtain ⟨p₁, hp₁, hmax₁⟩ := Finset.exists_max_image P₁ lamStarOf hne
      have hp₀_s : p₀ ∈ P_nc_star := (Finset.mem_filter.mp hp₀).1
      have hp₁_s : p₁ ∈ P_nc_star := (Finset.mem_filter.mp hp₁).1
      have hRt₁ : R₀ ≤ RtransOf p₁ := (Finset.mem_filter.mp hp₁).2
      have hmaps : ∀ p ∈ P₁,
          (e₀Of p, eStarOf p) ∈
            intBox Q.length (lam₀Of p₀) ×ˢ intBox Q.length (lamStarOf p₁) := by
        intro p hp
        have hps := (Finset.mem_filter.mp hp).1
        have hsp := hspec p hps
        exact Finset.mem_product.mpr
          ⟨intBox_mono Q.length (hmax₀ p hp) hsp.2.2.2.2.2.1,
           intBox_mono Q.length (hmax₁ p hp) hsp.2.2.2.2.2.2.1⟩
      have hinj : Set.InjOn (fun p ↦ (e₀Of p, eStarOf p)) (P₁ : Set ℕ) := by
        intro p hp q hq heq
        by_contra hne_pq
        have hps := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        have hqs := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
        have hp_nc := nonHeavyFreePrimes_subset (Finset.range L₁ ×ˢ Finset.range L₂)
          (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R (hP_sub hps)
        have hq_nc := nonHeavyFreePrimes_subset (Finset.range L₁ ×ˢ Finset.range L₂)
          (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R (hP_sub hqs)
        have hsp := hspec p hps
        have hsq := hspec q hqs
        have he0_eq : e₀Of p = e₀Of q := congrArg Prod.fst heq
        have hes_eq : eStarOf p = eStarOf q := congrArg Prod.snd heq
        set D : ℤ := det2Z (Q.eval (e₀Of p)) (Q.eval (eStarOf p))
        have hD_ne : D ≠ 0 := hsp.2.2.2.2.2.2.2.2.2.1
        have hpD : p ∣ D.natAbs :=
          Int.ofNat_dvd_left.mp hsp.2.2.2.2.2.2.2.2.2.2.1
        have hqD : q ∣ D.natAbs := by
          have := hsq.2.2.2.2.2.2.2.2.2.2.1
          rw [← he0_eq, ← hes_eq] at this
          exact Int.ofNat_dvd_left.mp this
        have hcop : Nat.Coprime p q :=
          (Nat.coprime_primes (hP_prime p hp_nc) (hP_prime q hq_nc)).mpr hne_pq
        have hmul_dvd : p * q ∣ D.natAbs := hcop.mul_dvd_of_dvd_of_dvd hpD hqD
        have hpq_le : p * q ≤ D.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hD_ne) hmul_dvd
        have hmem0 : Q.eval (e₀Of p) ∈ (Q.dilate 2).toFinset := by
          rw [AddCommGroup.CenteredProgression.mem_toFinset]
          exact ⟨e₀Of p, AddCommGroup.CenteredProgression.mem_box.mp hsp.2.2.2.2.2.2.2.1,
            congrFun (Q.dilate_eval 2) (e₀Of p)⟩
        have hmems : Q.eval (eStarOf p) ∈ (Q.dilate 2).toFinset := by
          rw [AddCommGroup.CenteredProgression.mem_toFinset]
          exact ⟨eStarOf p, AddCommGroup.CenteredProgression.mem_box.mp hsp.2.2.2.2.2.2.2.2.1,
            congrFun (Q.dilate_eval 2) (eStarOf p)⟩
        obtain ⟨hb01, hb02⟩ := hQ_box _ hmem0
        obtain ⟨hbs1, hbs2⟩ := hQ_box _ hmems
        have hD_bd : |D| ≤ (8 * (L₁ * L₂) : ℤ) := by
          dsimp only [D, det2Z]
          have htri := abs_sub ((Q.eval (e₀Of p)).1 * (Q.eval (eStarOf p)).2)
            ((Q.eval (e₀Of p)).2 * (Q.eval (eStarOf p)).1)
          rw [abs_mul, abs_mul] at htri
          have hm1 : |(Q.eval (e₀Of p)).1| * |(Q.eval (eStarOf p)).2| ≤
              (2 * (L₁ : ℤ)) * (2 * (L₂ : ℤ)) :=
            mul_le_mul hb01 hbs2 (abs_nonneg _) (by positivity)
          have hm2 : |(Q.eval (e₀Of p)).2| * |(Q.eval (eStarOf p)).1| ≤
              (2 * (L₂ : ℤ)) * (2 * (L₁ : ℤ)) :=
            mul_le_mul hb02 hbs1 (abs_nonneg _) (by positivity)
          linarith
        have hD_nat : D.natAbs ≤ 8 * (L₁ * L₂) := by
          have : (D.natAbs : ℤ) ≤ ((8 * (L₁ * L₂) : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs]; exact_mod_cast hD_bd
          exact_mod_cast this
        have hpmin_le : p_min ^ 2 ≤ p * q := by
          rw [sq]; exact Nat.mul_le_mul (hP_ge p hp_nc) (hP_ge q hq_nc)
        omega
      have hcard_nat : P₁.card ≤
          (intBox Q.length (lam₀Of p₀)).card * (intBox Q.length (lamStarOf p₁)).card := by
        rw [← Finset.card_product]
        exact Finset.card_le_card_of_injOn (fun p ↦ (e₀Of p, eStarOf p))
          (fun p hp ↦ Finset.mem_coe.mpr (hmaps p (Finset.mem_coe.mp hp))) hinj
      have hsp₀ := hspec p₀ hp₀_s
      have hsp₁ := hspec p₁ hp₁_s
      have hb0 := hsp₀.2.2.2.2.2.2.2.2.2.2.2.1
      have hb1 : ((intBox Q.length (lamStarOf p₁)).card : ℝ) ≤
          (3 : ℝ) ^ d * (Q.volume : ℝ) / R₀ :=
        hsp₁.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (div_le_div_of_nonneg_left (by positivity) (by linarith) hRt₁)
      calc (P₁.card : ℝ)
          ≤ ((intBox Q.length (lam₀Of p₀)).card : ℝ) *
              ((intBox Q.length (lamStarOf p₁)).card : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ ((6 * (1 + (d : ℝ) ^ 2)) ^ d * (Q.volume : ℝ) / (r₀ : ℝ)) *
              ((3 : ℝ) ^ d * (Q.volume : ℝ) / R₀) :=
            mul_le_mul hb0 hb1 (Nat.cast_nonneg _) (by positivity)
        _ = ((6 * (1 + (d : ℝ) ^ 2)) ^ d * (3 : ℝ) ^ d) * (Q.volume : ℝ) ^ 2 / ((r₀ : ℝ) * R₀) := by
            ring
        _ = (18 * (1 + (d : ℝ) ^ 2)) ^ d * (Q.volume : ℝ) ^ 2 / ((r₀ : ℝ) * R₀) := by
            rw [← mul_pow]; congr 1; ring
  -- Branch 2: every `p ∈ P₂` has a collinear subset `ScolOf p ⊆ U` of size `≥ T_line`.
  have hP₂_ub : (P₂.card : ℝ) ≤
      (3 * (R : ℝ) + 1) * 4096 *
        ((U.card : ℝ) ^ 2 * ((T_line : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (T_line : ℝ)⁻¹) := by
    refine card_primes_with_collinear_subset_le_szemerediTrotter hL₁ hL₂ hT_ge2
      hP_prime hP_ge hmaxL hU ((Finset.filter_subset _ P_nc_star).trans hP_sub) fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hps, hlt⟩
    push Not at hlt
    have hsp := hspec p hps
    have hSbd := hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hCd_pos : 0 < C_d := by
      have hT_pos : (0 : ℝ) < (T_line : ℝ) := by exact_mod_cast (by omega : 0 < T_line)
      have hdiv_pos : 0 < (r₀ : ℝ) / (C_d * R₀) := by
        by_contra hle; push Not at hle
        have h0 : T_line = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      have hr0_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
      have hmul_pos : 0 < C_d * R₀ := (div_pos_iff_of_pos_left hr0_pos).mp hdiv_pos
      exact pos_of_mul_pos_left hmul_pos (by linarith)
    have hT_le : T_line ≤ (ScolOf p).card := by
      have hleR : (T_line : ℝ) ≤ ((ScolOf p).card : ℝ) := by
        calc (T_line : ℝ) ≤ (r₀ : ℝ) / (C_d * R₀) := Nat.floor_le (by positivity)
          _ ≤ (r₀ : ℝ) / (C_d * RtransOf p) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                (mul_pos hCd_pos (by linarith [hsp.2.2.2.2.1]))
                (mul_le_mul_of_nonneg_left hlt.le hCd_pos.le)
          _ ≤ ((ScolOf p).card : ℝ) := by
              rw [div_le_iff₀ (mul_pos hCd_pos (by linarith [hsp.2.2.2.2.1]))]
              linarith
      exact_mod_cast hleR
    exact ⟨ScolOf p, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hT_le,
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hsplitR : (P_nc_star.card : ℝ) = (P₁.card : ℝ) + (P₂.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

end Papers.rank2_umans_wang_refutation

end
