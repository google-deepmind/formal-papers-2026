/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15678.SpatialHolder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spatial Hölder Interpolation Inequalities

This module establishes the scale-invariant multiplicative interpolation inequalities for the
spatial Hölder norms `|w|_{s, σ}` and `|w|_s` from `SpatialHolder`:

1. `norm_partialDeriv_le_of_holder_bounds`: unified one-step derivative bound via MVT.
2. `grid_log_convex_bound`: algebraic non-uniform grid log-convexity inequality using a concave
   quadratic barrier (no logarithm of `M j` and constant independent of `M`).
3. `spatialHolderNorm_interp` and its corollaries `spatialNorm_interp`,
   `spatialHolderNorm_interp_same_exp`, and `spatialHolderNorm_le_interp_endpoints`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Filter Finset Metric Set
open scoped BigOperators ContDiff

section Interpolation

/-- Unified one-step fractional derivative interpolation bound via the mean value theorem. -/
theorem norm_partialDeriv_le_of_holder_bounds {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Euc n → F} (hg : ContDiff ℝ 1 g)
    {x : Euc n} (i : Fin n) {σ τ K A B : ℝ}
    (_hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1)
    (hK : 1 ≤ K) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAB : A ≤ K * B)
    (hA : ∀ h : Euc n, ‖h‖ ≤ 1 → ‖g (x + h) - g x‖ ≤ A * ‖h‖ ^ σ)
    (hB : ∀ h : Euc n, ‖h‖ ≤ 1 →
      ‖PaperLib.Analysis.PDE.partialDeriv i g (x + h) -
        PaperLib.Analysis.PDE.partialDeriv i g x‖ ≤ B * ‖h‖ ^ τ) :
    ‖PaperLib.Analysis.PDE.partialDeriv i g x‖ ≤
      (K + 1) * A ^ (τ / (1 + τ - σ)) * B ^ ((1 - σ) / (1 + τ - σ)) := by
  let e : Euc n := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := norm_single_one n i
  have hstep : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ‖PaperLib.Analysis.PDE.partialDeriv i g x‖ ≤ A * δ ^ (σ - 1) + B * δ ^ τ := by
    intro δ hδ0 hδ1
    let φ : ℝ → F := fun s ↦ g (x + s • e) - s • PaperLib.Analysis.PDE.partialDeriv i g x
    have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) δ,
        HasDerivAt φ (PaperLib.Analysis.PDE.partialDeriv i g (x + s • e) -
          PaperLib.Analysis.PDE.partialDeriv i g x) s := by
      intro s _
      have hlin : HasDerivAt (fun r : ℝ ↦ x + r • e) e s := by
        simpa using ((hasDerivAt_id s).smul_const e).const_add x
      have hg_at : HasDerivAt (fun r : ℝ ↦ g (x + r • e))
          (PaperLib.Analysis.PDE.partialDeriv i g (x + s • e)) s := by
        have hcomp : HasDerivAt (fun r : ℝ ↦ g (x + r • e))
            (fderiv ℝ g (x + s • e) e) s :=
          (hg.differentiable (by norm_num) (x + s • e)).hasFDerivAt.comp_hasDerivAt s hlin
        simpa only [PaperLib.Analysis.PDE.partialDeriv_apply, e] using hcomp
      have hsub : HasDerivAt (fun r : ℝ ↦ r • PaperLib.Analysis.PDE.partialDeriv i g x)
          (PaperLib.Analysis.PDE.partialDeriv i g x) s := by
        simpa using (hasDerivAt_id s).smul_const (PaperLib.Analysis.PDE.partialDeriv i g x)
      exact hg_at.sub hsub
    have hφ_bound : ∀ s ∈ Set.Icc (0 : ℝ) δ, ‖deriv φ s‖ ≤ B * δ ^ τ := by
      intro s hs
      rw [(hφ_deriv s hs).deriv]
      have hs1 : ‖s • e‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, he, mul_one]; exact hs.2.trans hδ1
      refine (hB (s • e) hs1).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, he, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 hτ0.le) hB0
    have hmvt := (convex_Icc (0 : ℝ) δ).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hφ_deriv s hs).differentiableAt) hφ_bound (Set.left_mem_Icc.mpr hδ0.le)
      (Set.right_mem_Icc.mpr hδ0.le)
    have hφ0 : φ δ - φ 0 = g (x + δ • e) - g x - δ • PaperLib.Analysis.PDE.partialDeriv i g x := by
      simp only [φ, zero_smul, add_zero, sub_zero]; abel
    rw [hφ0, Real.norm_eq_abs, sub_zero, abs_of_nonneg hδ0.le] at hmvt
    have hδe_norm : ‖δ • e‖ = δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ0.le, he, mul_one]
    have hAδ := hA (δ • e) (by rw [hδe_norm]; exact hδ1)
    rw [hδe_norm] at hAδ
    have hnorm_δ : δ * ‖PaperLib.Analysis.PDE.partialDeriv i g x‖ ≤ A * δ ^ σ + B * δ ^ τ * δ :=
      calc δ * ‖PaperLib.Analysis.PDE.partialDeriv i g x‖
          = ‖δ • PaperLib.Analysis.PDE.partialDeriv i g x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ0.le]
        _ = ‖(g (x + δ • e) - g x) -
              (g (x + δ • e) - g x - δ • PaperLib.Analysis.PDE.partialDeriv i g x)‖ := by
            congr 1; abel
        _ ≤ ‖g (x + δ • e) - g x‖ +
              ‖g (x + δ • e) - g x - δ • PaperLib.Analysis.PDE.partialDeriv i g x‖ :=
            norm_sub_le _ _
        _ ≤ A * δ ^ σ + B * δ ^ τ * δ := add_le_add hAδ hmvt
    calc ‖PaperLib.Analysis.PDE.partialDeriv i g x‖
        = (δ * ‖PaperLib.Analysis.PDE.partialDeriv i g x‖) / δ :=
          (mul_div_cancel_left₀ _ hδ0.ne').symm
      _ ≤ (A * δ ^ σ + B * δ ^ τ * δ) / δ := div_le_div_of_nonneg_right hnorm_δ hδ0.le
      _ = A * δ ^ (σ - 1) + B * δ ^ τ := by
          rw [add_div, mul_div_assoc, Real.rpow_sub hδ0, Real.rpow_one,
            mul_div_cancel_right₀ _ hδ0.ne']
  have hden : 0 < 1 + τ - σ := by linarith
  rcases eq_or_lt_of_le hA0 with rfl | hApos
  · rw [Real.zero_rpow (div_pos hτ0 hden).ne', mul_zero, zero_mul]
    by_contra hlt; push Not at hlt
    rcases eq_or_lt_of_le hB0 with rfl | hBpos
    · have h0 := hstep 1 one_pos le_rfl; linarith
    · set D := ‖PaperLib.Analysis.PDE.partialDeriv i g x‖
      set δ := min (1 : ℝ) ((D / (2 * B)) ^ (1 / τ))
      have hδ0 : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hlt (by linarith)) _)
      have hstepδ := hstep δ hδ0 (min_le_left _ _)
      rw [zero_mul, zero_add] at hstepδ
      have hδτ : δ ^ τ ≤ D / (2 * B) := by
        calc δ ^ τ ≤ ((D / (2 * B)) ^ (1 / τ)) ^ τ :=
              Real.rpow_le_rpow hδ0.le (min_le_right _ _) hτ0.le
          _ = D / (2 * B) := by
              rw [← Real.rpow_mul (div_pos hlt (by linarith)).le, one_div_mul_cancel hτ0.ne',
                Real.rpow_one]
      have hBD : B * δ ^ τ ≤ D / 2 :=
        (mul_le_mul_of_nonneg_left hδτ hBpos.le).trans_eq (by field_simp)
      linarith
  · have hKpos : 0 < K := by linarith
    have hBpos : 0 < B := by
      by_contra hle; push Not at hle
      have : A ≤ K * 0 := hAB.trans (mul_le_mul_of_nonneg_left hle hKpos.le)
      linarith
    set p : ℝ := τ / (1 + τ - σ)
    set q : ℝ := (1 - σ) / (1 + τ - σ)
    set δ : ℝ := (A / (K * B)) ^ (1 / (1 + τ - σ))
    have hratio0 : 0 < A / (K * B) := div_pos hApos (mul_pos hKpos hBpos)
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos hratio0 _
    have hδ1 : δ ≤ 1 := Real.rpow_le_one hratio0.le
      (div_le_one_of_le₀ hAB (mul_pos hKpos hBpos).le) (div_nonneg zero_le_one hden.le)
    have hpq : p + q = 1 := by simp only [p, q]; field_simp; ring
    have hT1 : A * δ ^ (σ - 1) = K ^ q * (A ^ p * B ^ q) := by
      have h1 : δ ^ (σ - 1) = (A / (K * B)) ^ (-q) := by
        rw [← Real.rpow_mul hratio0.le]; congr 1; simp only [q]; ring
      rw [h1, Real.rpow_neg hratio0.le, Real.div_rpow hApos.le (mul_pos hKpos hBpos).le,
        inv_div, Real.mul_rpow hKpos.le hBpos.le]
      have hAq : A = A ^ p * A ^ q := by rw [← Real.rpow_add hApos, hpq, Real.rpow_one]
      have hAq0 : A ^ q ≠ 0 := (Real.rpow_pos_of_pos hApos q).ne'
      calc A * (K ^ q * B ^ q / A ^ q)
          = (A ^ p * A ^ q) * (K ^ q * B ^ q / A ^ q) := by rw [← hAq]
        _ = K ^ q * (A ^ p * B ^ q) := by field_simp
    have hT2 : B * δ ^ τ = K ^ (-p) * (A ^ p * B ^ q) := by
      have h1 : δ ^ τ = (A / (K * B)) ^ p := by
        rw [← Real.rpow_mul hratio0.le]; congr 1; simp only [p]; ring
      rw [h1, Real.div_rpow hApos.le (mul_pos hKpos hBpos).le, Real.mul_rpow hKpos.le hBpos.le]
      have hBp : B = B ^ p * B ^ q := by rw [← Real.rpow_add hBpos, hpq, Real.rpow_one]
      calc B * (A ^ p / (K ^ p * B ^ p))
          = (B ^ p * B ^ q) * (A ^ p / (K ^ p * B ^ p)) := by rw [← hBp]
        _ = (B ^ p / B ^ p) * (K ^ (-p) * (A ^ p * B ^ q)) := by
            rw [Real.rpow_neg hKpos.le]; ring
        _ = K ^ (-p) * (A ^ p * B ^ q) := by
            rw [div_self (Real.rpow_pos_of_pos hBpos p).ne', one_mul]
    have hKq : K ^ q ≤ K :=
      (Real.rpow_le_rpow_of_exponent_le hK (by
        simp only [q]; rw [div_le_one hden]; linarith)).trans_eq (Real.rpow_one K)
    have hKp : K ^ (-p) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hK (by
        have : 0 ≤ p := div_nonneg hτ0.le hden.le; linarith)).trans_eq (Real.rpow_zero K)
    have hAB_nonneg : 0 ≤ A ^ p * B ^ q :=
      mul_nonneg (Real.rpow_nonneg hApos.le _) (Real.rpow_nonneg hBpos.le _)
    calc ‖PaperLib.Analysis.PDE.partialDeriv i g x‖
        ≤ A * δ ^ (σ - 1) + B * δ ^ τ := hstep δ hδ0 hδ1
      _ = K ^ q * (A ^ p * B ^ q) + K ^ (-p) * (A ^ p * B ^ q) := by rw [hT1, hT2]
      _ ≤ K * (A ^ p * B ^ q) + 1 * (A ^ p * B ^ q) :=
          add_le_add (mul_le_mul_of_nonneg_right hKq hAB_nonneg)
            (mul_le_mul_of_nonneg_right hKp hAB_nonneg)
      _ = (K + 1) * A ^ p * B ^ q := by ring

/-- Algebraic non-uniform grid log-convexity inequality using a concave quadratic barrier with no
logarithm of `M j` and a constant `K` independent of the sequence `M`. -/
theorem grid_log_convex_bound {m : ℕ} (hm : 2 ≤ m)
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : Fin (m + 1) → ℝ), (∀ j, 0 ≤ M j) →
      (∀ k : ℕ, 1 ≤ k → ∀ hk : k + 1 ≤ m,
        let j0 : Fin (m + 1) := ⟨k - 1, by omega⟩
        let j : Fin (m + 1) := ⟨k, by omega⟩
        let j1 : Fin (m + 1) := ⟨k + 1, by omega⟩
        let w : ℝ := (x j1 - x j) / (x j1 - x j0)
        M j ≤ C * (M j0) ^ w * (M j1) ^ (1 - w)) →
      ∀ j : Fin (m + 1),
        let θ : ℝ := (x j - x 0) / (x ⟨m, Nat.lt_succ_self m⟩ - x 0)
        M j ≤ K * (M 0) ^ (1 - θ) * (M ⟨m, Nat.lt_succ_self m⟩) ^ θ := by
  let xL : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hx0L : 0 < x xL - x 0 := sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by
    change (0 : ℕ) < m; omega)))
  let gaps : Finset ℝ :=
    (Finset.Icc 1 (m - 1)).image fun k : ℕ ↦
      if hk : k + 1 ≤ m then
        (x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩) * (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩)
      else 1
  have hgaps_ne : gaps.Nonempty := ⟨_, Finset.mem_image.mpr
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_of_add_le (by omega)⟩, rfl⟩⟩
  let δmin : ℝ := gaps.min' hgaps_ne
  have hδmin_pos : 0 < δmin := by
    obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne)
    rw [Finset.mem_Icc] at hk
    have hk1 : k + 1 ≤ m := by omega
    dsimp only [δmin]
    rw [← hkeq]; simp only [hk1, ↓reduceDIte]
    exact mul_pos (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega))))
      (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega))))
  have hδmin_le : ∀ k : ℕ, 1 ≤ k → ∀ hk : k + 1 ≤ m,
      δmin ≤ (x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩) * (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) := by
    intro k hk1 hk2
    have hmem : (x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩) *
        (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) ∈ gaps :=
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, by simp [hk2]⟩
    exact Finset.min'_le gaps _ hmem
  let A : ℝ := (Real.log C + 1) / δmin
  have hA_pos : 0 < A := div_pos (by linarith [Real.log_nonneg hC]) hδmin_pos
  let K : ℝ := Real.exp (A * (x xL - x 0) ^ 2)
  refine ⟨K, Real.exp_pos _, fun M hM0 hstep j ↦ ?_⟩
  dsimp only
  rcases eq_or_lt_of_le (hM0 0) with hM0_zero | hM0_pos
  · have hzero : ∀ i : Fin (m + 1), i.val < m → M i = 0 := by
      intro i hi
      induction hval : i.val using Nat.strong_induction_on generalizing i with
      | _ v ihv =>
        subst hval
        rcases Nat.eq_zero_or_pos i.val with hv0 | hvpos
        · have hi0 : i = 0 := Fin.ext (by simp [hv0])
          rw [hi0, ← hM0_zero]
        · have hk2 : (i.val) + 1 ≤ m := by omega
          have hMprev : M ⟨i.val - 1, by omega⟩ = 0 :=
            ihv (i.val - 1) (by omega) ⟨i.val - 1, by omega⟩ (by dsimp; omega) rfl
          have hw_pos : 0 < (x ⟨i.val + 1, by omega⟩ - x i) /
              (x ⟨i.val + 1, by omega⟩ - x ⟨i.val - 1, by omega⟩) :=
            div_pos (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega))))
              (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega))))
          have hs := hstep i.val hvpos hk2
          dsimp only at hs
          have hieq : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
          rw [hieq, hMprev, Real.zero_rpow hw_pos.ne', mul_zero, zero_mul] at hs
          exact le_antisymm hs (hM0 i)
    by_cases hjm : j.val < m
    · rw [hzero j hjm]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hM0 0) _))
        (Real.rpow_nonneg (hM0 xL) _)
    · have hj_eq : j = xL := Fin.ext (by dsimp [xL]; omega)
      subst hj_eq
      rw [div_self hx0L.ne', sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
      exact le_mul_of_one_le_left (hM0 xL) (Real.one_le_exp (mul_nonneg hA_pos.le (sq_nonneg _)))
  · rcases eq_or_lt_of_le (hM0 xL) with hML_zero | hML_pos
    · have hzero : ∀ d : ℕ, ∀ i : Fin (m + 1), i.val = m - d → 0 < i.val → M i = 0 := by
        intro d
        induction d with
        | zero =>
          intro i hi _
          have hix : i = xL := Fin.ext (by dsimp [xL]; omega)
          rw [hix, ← hML_zero]
        | succ d ihd =>
          intro i hi hipos
          have hk2 : i.val + 1 ≤ m := by omega
          have hMnext : M ⟨i.val + 1, by omega⟩ = 0 := by
            by_cases hnextL : i.val + 1 = m
            · have hix : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = xL :=
                Fin.ext (by dsimp [xL]; exact hnextL)
              rw [hix, ← hML_zero]
            · exact ihd ⟨i.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have h1mw_pos : 0 < 1 - (x ⟨i.val + 1, by omega⟩ - x i) /
              (x ⟨i.val + 1, by omega⟩ - x ⟨i.val - 1, by omega⟩) := by
            rw [sub_pos, div_lt_one (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega))))]
            exact sub_lt_sub_left (hx (Fin.mk_lt_mk.mpr (by omega))) _
          have hs := hstep i.val hipos hk2
          dsimp only at hs
          have hieq : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
          rw [hieq, hMnext, Real.zero_rpow h1mw_pos.ne', mul_zero] at hs
          exact le_antisymm hs (hM0 i)
      by_cases hj0 : j = 0
      · subst hj0
        rw [sub_self, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
        exact le_mul_of_one_le_left (hM0 0) (Real.one_le_exp (mul_nonneg hA_pos.le (sq_nonneg _)))
      · rw [hzero (m - j.val) j (by omega) (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h))]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hM0 0) _))
          (Real.rpow_nonneg (hM0 xL) _)
    · let th : Fin (m + 1) → ℝ := fun i ↦ (x i - x 0) / (x xL - x 0)
      let D : Fin (m + 1) → ℝ := fun i ↦ (M 0) ^ (1 - th i) * (M xL) ^ (th i)
      let Q : Fin (m + 1) → ℝ := fun i ↦ (x i - x 0) * (x xL - x i)
      let Φ : Fin (m + 1) → ℝ := fun i ↦ (M i / D i) * Real.exp (-A * Q i)
      have hD_pos : ∀ i, 0 < D i := fun i ↦
        mul_pos (Real.rpow_pos_of_pos hM0_pos _) (Real.rpow_pos_of_pos hML_pos _)
      have hΦ0 : Φ 0 = 1 := by simp [Φ, D, th, Q, hM0_pos.ne']
      have hΦL : Φ xL = 1 := by simp [Φ, D, th, Q, hx0L.ne', hML_pos.ne']
      have hΦ_le : ∀ i, Φ i ≤ 1 := by
        obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ Φ Finset.univ_nonempty
        intro i
        refine (himax i (Finset.mem_univ i)).trans ?_
        by_contra hgt; push Not at hgt
        have hi0 : imax ≠ 0 := fun h ↦ by rw [h, hΦ0] at hgt; linarith
        have hiL : imax ≠ xL := fun h ↦ by rw [h, hΦL] at hgt; linarith
        have hk1 : 1 ≤ imax.val := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
        have hk2 : imax.val + 1 ≤ m := by
          have : imax.val ≠ m := fun h ↦ hiL (Fin.ext h); omega
        let j0 : Fin (m + 1) := ⟨imax.val - 1, by omega⟩
        let j1 : Fin (m + 1) := ⟨imax.val + 1, by omega⟩
        let w : ℝ := (x j1 - x imax) / (x j1 - x j0)
        have hden : 0 < x j1 - x j0 := sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
        have hw0 : 0 < w := div_pos (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))) hden
        have h1mw0 : 0 < 1 - w := by
          rw [sub_pos, div_lt_one hden]; exact sub_lt_sub_left (hx (Fin.mk_lt_mk.mpr (by omega))) _
        have hth_eq : th imax = w * th j0 + (1 - w) * th j1 := by
          simp only [th, w]; field_simp [hx0L.ne', hden.ne']; ring
        have hD_rel : D imax = (D j0) ^ w * (D j1) ^ (1 - w) := by
          dsimp only [D]
          rw [show 1 - th imax = w * (1 - th j0) + (1 - w) * (1 - th j1) by linarith [hth_eq],
            hth_eq, Real.rpow_add hM0_pos, Real.rpow_add hML_pos,
            Real.mul_rpow (Real.rpow_nonneg hM0_pos.le _) (Real.rpow_nonneg hML_pos.le _),
            Real.mul_rpow (Real.rpow_nonneg hM0_pos.le _) (Real.rpow_nonneg hML_pos.le _),
            ← Real.rpow_mul hM0_pos.le, ← Real.rpow_mul hML_pos.le,
            ← Real.rpow_mul hM0_pos.le, ← Real.rpow_mul hML_pos.le]
          ring_nf
        have hQ_gap : Q imax - (w * Q j0 + (1 - w) * Q j1) =
            (x imax - x j0) * (x j1 - x imax) := by
          simp only [Q, w]; field_simp [hden.ne']; ring
        have hstep_i : M imax ≤ C * (M j0) ^ w * (M j1) ^ (1 - w) := by
          simpa [Fin.ext rfl] using hstep imax.val hk1 hk2
        have hΦ_nonneg : ∀ r, 0 ≤ Φ r := fun r ↦
          mul_nonneg (div_nonneg (hM0 r) (hD_pos r).le) (Real.exp_pos _).le
        have hM_eq : ∀ r, M r / D r = Φ r * Real.exp (A * Q r) := fun r ↦ by
          have hz : -A * Q r + A * Q r = 0 := by ring
          simp only [Φ, mul_assoc, ← Real.exp_add, hz, Real.exp_zero, mul_one]
        have hstep_div : M imax / D imax ≤ C * ((M j0 / D j0) ^ w * (M j1 / D j1) ^ (1 - w)) := by
          rw [div_le_iff₀ (hD_pos imax), hD_rel, Real.div_rpow (hM0 j0) (hD_pos j0).le,
            Real.div_rpow (hM0 j1) (hD_pos j1).le]
          calc M imax ≤ C * (M j0) ^ w * (M j1) ^ (1 - w) := hstep_i
            _ = C * ((M j0) ^ w / (D j0) ^ w * ((M j1) ^ (1 - w) / (D j1) ^ (1 - w))) *
                  ((D j0) ^ w * (D j1) ^ (1 - w)) := by
                have hd0 : (D j0) ^ w ≠ 0 := (Real.rpow_pos_of_pos (hD_pos j0) w).ne'
                have hd1 : (D j1) ^ (1 - w) ≠ 0 := (Real.rpow_pos_of_pos (hD_pos j1) (1 - w)).ne'
                field_simp
        have hΦ_bound : Φ imax ≤ C * Real.exp (-A * ((x imax - x j0) * (x j1 - x imax))) *
            ((Φ j0) ^ w * (Φ j1) ^ (1 - w)) := by
          calc Φ imax = (M imax / D imax) * Real.exp (-A * Q imax) := rfl
            _ ≤ (C * ((M j0 / D j0) ^ w * (M j1 / D j1) ^ (1 - w))) * Real.exp (-A * Q imax) :=
                mul_le_mul_of_nonneg_right hstep_div (Real.exp_pos _).le
            _ = C * ((Φ j0 * Real.exp (A * Q j0)) ^ w * (Φ j1 * Real.exp (A * Q j1)) ^ (1 - w)) *
                  Real.exp (-A * Q imax) := by rw [hM_eq j0, hM_eq j1]
            _ = C * Real.exp (-A * (Q imax - (w * Q j0 + (1 - w) * Q j1))) *
                  ((Φ j0) ^ w * (Φ j1) ^ (1 - w)) := by
                rw [Real.mul_rpow (hΦ_nonneg j0) (Real.exp_pos _).le,
                  Real.mul_rpow (hΦ_nonneg j1) (Real.exp_pos _).le,
                  ← Real.exp_mul, ← Real.exp_mul]
                have hexp : Real.exp (A * Q j0 * w) * Real.exp (A * Q j1 * (1 - w)) *
                    Real.exp (-A * Q imax) =
                    Real.exp (-A * (Q imax - (w * Q j0 + (1 - w) * Q j1))) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                calc C * (Φ j0 ^ w * Real.exp (A * Q j0 * w) *
                      (Φ j1 ^ (1 - w) * Real.exp (A * Q j1 * (1 - w)))) * Real.exp (-A * Q imax)
                    = C * (Real.exp (A * Q j0 * w) * Real.exp (A * Q j1 * (1 - w)) *
                        Real.exp (-A * Q imax)) * (Φ j0 ^ w * Φ j1 ^ (1 - w)) := by ring
                  _ = _ := by rw [hexp]
            _ = _ := by rw [hQ_gap]
        have hgeom : (Φ j0) ^ w * (Φ j1) ^ (1 - w) ≤ Φ imax := by
          calc (Φ j0) ^ w * (Φ j1) ^ (1 - w) ≤ (Φ imax) ^ w * (Φ imax) ^ (1 - w) :=
                mul_le_mul (Real.rpow_le_rpow (hΦ_nonneg j0) (himax j0 (Finset.mem_univ _)) hw0.le)
                  (Real.rpow_le_rpow (hΦ_nonneg j1) (himax j1 (Finset.mem_univ _)) h1mw0.le)
                  (Real.rpow_nonneg (hΦ_nonneg j1) _) (Real.rpow_nonneg (hΦ_nonneg imax) _)
            _ = Φ imax := by
                rw [← Real.rpow_add (by linarith : 0 < Φ imax)]; ring_nf; exact Real.rpow_one _
        have hC_exp : C * Real.exp (-A * ((x imax - x j0) * (x j1 - x imax))) < 1 := by
          have hA_gap : Real.log C + 1 ≤ A * ((x imax - x j0) * (x j1 - x imax)) := by
            have hmul := mul_le_mul_of_nonneg_left (hδmin_le imax.val hk1 hk2) hA_pos.le
            dsimp only [A] at hmul ⊢
            rwa [div_mul_cancel₀ _ hδmin_pos.ne'] at hmul
          calc C * Real.exp (-A * ((x imax - x j0) * (x j1 - x imax)))
              ≤ C * Real.exp (-(Real.log C + 1)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
            _ = Real.exp (-1) := by
                rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith)]; field_simp
            _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        have hmul_strict := mul_lt_mul_of_pos_right hC_exp (by linarith : 0 < Φ imax)
        have hcontra := hΦ_bound.trans (mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (by linarith) (Real.exp_pos _).le))
        linarith
      have hQj : Q j ≤ (x xL - x 0) ^ 2 := by
        have h1 : x 0 ≤ x j := hx.monotone (Fin.zero_le j)
        have h2 : x j ≤ x xL :=
          hx.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ j.isLt))
        simpa [sq, Q] using mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr h2) hx0L.le
      calc M j = (M j / D j) * D j := (div_mul_cancel₀ _ (hD_pos j).ne').symm
        _ = Φ j * Real.exp (A * Q j) * D j := by
            congr 1
            have hz : -A * Q j + A * Q j = 0 := by ring
            simp only [Φ, mul_assoc, ← Real.exp_add, hz, Real.exp_zero, mul_one]
        _ ≤ 1 * K * D j :=
            mul_le_mul (mul_le_mul (hΦ_le j) (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hQj hA_pos.le)) (Real.exp_pos _).le zero_le_one)
              le_rfl (hD_pos j).le (by positivity)
        _ = K * (M 0) ^ (1 - (x j - x 0) / (x xL - x 0)) *
              (M xL) ^ ((x j - x 0) / (x xL - x 0)) := by dsimp only [D, th]; ring

private lemma hasFiniteSpatialHolder_mono_real {n : ℕ} {T σ₁ σ₂ : ℝ} {k₁ k₂ : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hσ₁0 : 0 ≤ σ₁) (_hσ₁1 : σ₁ < 1) (_hσ₂0 : 0 ≤ σ₂) (_hσ₂1 : σ₂ < 1)
    (hle : (k₁ : ℝ) + σ₁ ≤ (k₂ : ℝ) + σ₂)
    (hw : HasFiniteSpatialHolder n T k₂ σ₂ w) :
    HasFiniteSpatialHolder n T k₁ σ₁ w := by
  have hwb := ((hasFiniteSpatialHolder_iff w).mp hw).1
  by_cases hlt : k₁ < k₂
  · exact HasFiniteSpatialHolder.of_bounded_succ (hwb.mono hlt) hσ₁0 (by linarith)
  · have heq : k₁ = k₂ := by
      have hk : ¬ (k₂ < k₁) := fun hgt ↦ by
        have h1 : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hgt
        linarith
      omega
    subst heq; exact hw.mono_exp hσ₁0 (by linarith)

private lemma spatialHolderNorm_norm_sub_le_right {n : ℕ} {T τ : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1)
    (hw : if τ = 1 then HasFiniteSpatialHolder n T (k + 1) 0 w
          else HasFiniteSpatialHolder n T k τ w)
    {α : MultiIndex n} (hα : α ∈ MultiIndex.degreeLeFinset n k)
    {x y : Euc n} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (hle : ‖x - y‖ ≤ 1) :
    ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤
      max (1 : ℝ) n * (if τ = 1 then spatialHolderNorm n T (k + 1) 0 w
        else spatialHolderNorm n T k τ w) * ‖x - y‖ ^ τ := by
  by_cases htau : τ = 1
  · subst htau; simp only [↓reduceIte] at hw ⊢
    have hwb := ((hasFiniteSpatialHolder_iff w).mp hw).1
    calc ‖spatialPartial α w x t - spatialPartial α w y t‖
        ≤ (n : ℝ) * spatialNorm n T (k + 1) w * ‖x - y‖ :=
          hwb.norm_partial_sub_le_mul_norm hα x y ht le_rfl
      _ = (n : ℝ) * spatialHolderNorm n T (k + 1) 0 w * ‖x - y‖ ^ (1 : ℝ) := by
          rw [spatialHolderNorm_zero_exp, Real.rpow_one]
      _ ≤ max (1 : ℝ) n * spatialHolderNorm n T (k + 1) 0 w * ‖x - y‖ ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (spatialHolderNorm_nonneg _ _ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
  · simp only [htau, ↓reduceIte] at hw ⊢
    exact (norm_partial_sub_le_of_pos hw hτ0 hα ht hle).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (spatialHolderNorm_nonneg _ _ _ _ _) (le_max_left _ _))
      (Real.rpow_nonneg (norm_nonneg _) _))

private lemma spatialHolderNorm_interp_same_deg {n : ℕ} {T : ℝ} {k : ℕ} {σ₁ σ₂ σ₃ : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hσ₁0 : 0 ≤ σ₁) (hσ₁₂ : σ₁ < σ₂) (hσ₂₃ : σ₂ < σ₃) (hσ₃1 : σ₃ ≤ 1)
    (hw : if σ₃ = 1 then HasFiniteSpatialHolder n T (k + 1) 0 w
          else HasFiniteSpatialHolder n T k σ₃ w) :
    let θ := (σ₂ - σ₁) / (σ₃ - σ₁)
    let L := spatialHolderNorm n T k σ₁ w
    let R := if σ₃ = 1 then spatialHolderNorm n T (k + 1) 0 w else spatialHolderNorm n T k σ₃ w
    spatialHolderNorm n T k σ₂ w ≤ (1 + 2 * max (1 : ℝ) n) * L ^ (1 - θ) * R ^ θ := by
  intro θ L R
  have hσ₂_pos : 0 < σ₂ := lt_of_le_of_lt hσ₁0 hσ₁₂
  have hσ₃_pos : 0 < σ₃ := lt_trans hσ₂_pos hσ₂₃
  have hwR : HasBoundedSpatialDerivs n T k w := by
    by_cases h : σ₃ = 1
    · subst h; simp only [↓reduceIte] at hw
      exact ((hasFiniteSpatialHolder_iff w).mp hw).1.mono (Nat.le_succ k)
    · simp only [h, ↓reduceIte] at hw; exact ((hasFiniteSpatialHolder_iff w).mp hw).1
  have hw₁ : HasFiniteSpatialHolder n T k σ₁ w := by
    by_cases h : σ₃ = 1
    · subst h; simp only [↓reduceIte] at hw
      exact HasFiniteSpatialHolder.of_bounded_succ ((hasFiniteSpatialHolder_iff w).mp hw).1
        hσ₁0 (by linarith)
    · simp only [h, ↓reduceIte] at hw; exact hw.mono_exp hσ₁0 (by linarith)
  have hden : 0 < σ₃ - σ₁ := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hL0 : 0 ≤ L := spatialHolderNorm_nonneg _ _ _ _ _
  have hR0 : 0 ≤ R := by
    by_cases h : σ₃ = 1
    · simp only [R, h, ↓reduceIte]; exact spatialHolderNorm_nonneg _ _ _ _ _
    · simp only [R, h, ↓reduceIte]; exact spatialHolderNorm_nonneg _ _ _ _ _
  have hnorm_le_L : spatialNorm n T k w ≤ L := spatialNorm_le_spatialHolderNorm n T k σ₁ w
  have hnorm_le_R : spatialNorm n T k w ≤ R := by
    by_cases h : σ₃ = 1
    · simp only [R, h, ↓reduceIte, spatialHolderNorm_zero_exp]
      exact (spatialNorm_mono ((hasFiniteSpatialHolder_iff w).mp
        (by simpa [h] using hw)).1 (Nat.le_succ k))
    · simp only [R, h, ↓reduceIte]; exact spatialNorm_le_spatialHolderNorm n T k σ₃ w
  have hbase : spatialNorm n T k w ≤ L ^ (1 - θ) * R ^ θ := by
    calc spatialNorm n T k w
        = (spatialNorm n T k w) ^ (1 - θ) * (spatialNorm n T k w) ^ θ := by
          rw [← Real.rpow_add_of_nonneg (spatialNorm_nonneg _ _ _ _) (by linarith) hθ0]
          ring_nf; exact (Real.rpow_one _).symm
      _ ≤ L ^ (1 - θ) * R ^ θ :=
          mul_le_mul (Real.rpow_le_rpow (spatialNorm_nonneg _ _ _ _) hnorm_le_L (by linarith))
            (Real.rpow_le_rpow (spatialNorm_nonneg _ _ _ _) hnorm_le_R hθ0)
            (Real.rpow_nonneg (spatialNorm_nonneg _ _ _ _) _) (Real.rpow_nonneg hL0 _)
  have hLR0 : 0 ≤ L ^ (1 - θ) * R ^ θ :=
    mul_nonneg (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hR0 _)
  refine (spatialHolderNorm_le hσ₂_pos.ne' hLR0
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * max (1 : ℝ) n) hLR0)
    (fun α hα x t ht ↦ (norm_spatialPartial_le hwR hα x ht).trans hbase)
    fun α hα x y t ht _ hle ↦ ?_).trans_eq (by ring)
  have hLxy := norm_partial_sub_le_mul_rpow hw₁ hσ₁0 hα x y ht
  have hRxy := spatialHolderNorm_norm_sub_le_right hσ₃_pos hσ₃1 hw hα ht hle
  have hexp : (1 - θ) * σ₁ + θ * σ₃ = σ₂ := by simp only [θ]; field_simp; ring
  calc ‖spatialPartial α w x t - spatialPartial α w y t‖
      = ‖spatialPartial α w x t - spatialPartial α w y t‖ ^ (1 - θ) *
          ‖spatialPartial α w x t - spatialPartial α w y t‖ ^ θ := by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) hθ0]
        ring_nf; exact (Real.rpow_one _).symm
    _ ≤ (2 * L * ‖x - y‖ ^ σ₁) ^ (1 - θ) * (max (1 : ℝ) n * R * ‖x - y‖ ^ σ₃) ^ θ :=
        mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hLxy (by linarith))
          (Real.rpow_le_rpow (norm_nonneg _) hRxy hθ0)
          (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) _)
    _ = ((2 : ℝ) ^ (1 - θ) * (max (1 : ℝ) n) ^ θ) * (L ^ (1 - θ) * R ^ θ) *
          ‖x - y‖ ^ ((1 - θ) * σ₁ + θ * σ₃) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
          Real.mul_rpow zero_le_two hL0, Real.mul_rpow (by positivity) hR0,
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
        have hmul_eq : ‖x - y‖ ^ (σ₁ * (1 - θ)) * ‖x - y‖ ^ (σ₃ * θ) =
            ‖x - y‖ ^ ((1 - θ) * σ₁ + θ * σ₃) := by
          rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (mul_nonneg hσ₁0 (by linarith))
            (mul_nonneg hσ₃_pos.le hθ0)]
          congr 1; ring
        calc (2 ^ (1 - θ) * L ^ (1 - θ) * ‖x - y‖ ^ (σ₁ * (1 - θ))) *
              ((max 1 ↑n) ^ θ * R ^ θ * ‖x - y‖ ^ (σ₃ * θ))
            = (2 ^ (1 - θ) * (max 1 ↑n) ^ θ) * (L ^ (1 - θ) * R ^ θ) *
                (‖x - y‖ ^ (σ₁ * (1 - θ)) * ‖x - y‖ ^ (σ₃ * θ)) := by ring
          _ = _ := by rw [hmul_eq]
    _ ≤ (2 * max (1 : ℝ) n) * (L ^ (1 - θ) * R ^ θ) * ‖x - y‖ ^ σ₂ := by
        rw [hexp]
        have h2le : (2 : ℝ) ^ (1 - θ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one _)
        have hmle : (max (1 : ℝ) n) ^ θ ≤ max (1 : ℝ) n :=
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hθ1).trans_eq (Real.rpow_one _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h2le hmle (Real.rpow_nonneg (by positivity) _) zero_le_two) hLR0)
          (Real.rpow_nonneg (norm_nonneg _) _)

private lemma spatialHolderNorm_step_deriv_interp {n : ℕ} {T : ℝ} {k : ℕ} {σ τ : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hw : if τ = 1 then HasFiniteSpatialHolder n T (k + 2) 0 w
          else HasFiniteSpatialHolder n T (k + 1) τ w) :
    let θ := (1 - σ) / (1 + τ - σ)
    let L := spatialHolderNorm n T k σ w
    let R := if τ = 1 then spatialHolderNorm n T (k + 2) 0 w
             else spatialHolderNorm n T (k + 1) τ w
    spatialHolderNorm n T (k + 1) 0 w ≤
      (2 * (1 + (n : ℝ)) * max (1 : ℝ) n + 1) * (2 * max (1 : ℝ) n) * L ^ (1 - θ) * R ^ θ := by
  intro θ L R
  have hw1 : HasBoundedSpatialDerivs n T (k + 1) w := by
    by_cases h : τ = 1
    · subst h; simp only [↓reduceIte] at hw
      exact ((hasFiniteSpatialHolder_iff w).mp hw).1.mono (Nat.le_succ (k + 1))
    · simp only [h, ↓reduceIte] at hw; exact ((hasFiniteSpatialHolder_iff w).mp hw).1
  have hwb := (hasBoundedSpatialDerivs_iff w).mp hw1
  have hwL : HasFiniteSpatialHolder n T k σ w :=
    HasFiniteSpatialHolder.of_bounded_succ hw1 hσ0 hσ1.le
  have hL0 : 0 ≤ L := spatialHolderNorm_nonneg _ _ _ _ _
  have hR0 : 0 ≤ R := by
    by_cases h : τ = 1
    · simp only [R, h, ↓reduceIte]; exact spatialHolderNorm_nonneg _ _ _ _ _
    · simp only [R, h, ↓reduceIte]; exact spatialHolderNorm_nonneg _ _ _ _ _
  have hden : 0 < 1 + τ - σ := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1mθ : 1 - θ = τ / (1 + τ - σ) := by simp only [θ]; field_simp; ring
  have hnorm_R : spatialNorm n T (k + 1) w ≤ R := by
    by_cases h : τ = 1
    · simp only [R, h, ↓reduceIte, spatialHolderNorm_zero_exp]
      exact spatialNorm_mono ((hasFiniteSpatialHolder_iff w).mp
        (by simpa [h] using hw)).1 (Nat.le_succ (k + 1))
    · simp only [R, h, ↓reduceIte]; exact spatialNorm_le_spatialHolderNorm n T (k + 1) τ w
  have hL_le_R : L ≤ (1 + (n : ℝ)) * R :=
    (spatialHolderNorm_le_of_bounded_succ hw1 hσ0 hσ1.le).trans
      (mul_le_mul_of_nonneg_left hnorm_R (by positivity))
  let K : ℝ := 2 * (1 + (n : ℝ))
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hK_mono : 1 ≤ K * max (1 : ℝ) n :=
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ K * max (1 : ℝ) n := mul_le_mul hK1 (le_max_left (1 : ℝ) n) zero_le_one (by positivity)
  rw [spatialHolderNorm_zero_exp]
  refine spatialNorm_le (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤
      (2 * (1 + (n : ℝ)) * max (1 : ℝ) n + 1) * (2 * max (1 : ℝ) n))
    (Real.rpow_nonneg hL0 _)) (Real.rpow_nonneg hR0 _)) fun β hβ x t ht ↦ ?_
  have hβdeg : β.degree ≤ k + 1 := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  by_cases hk : β.degree ≤ k
  · have hmem : β ∈ MultiIndex.degreeLeFinset n k := MultiIndex.mem_degreeLeFinset_iff.mpr hk
    have hbL : ‖spatialPartial β w x t‖ ≤ L :=
      (norm_spatialPartial_le (hw1.mono (Nat.le_succ k)) hmem x ht).trans
        (spatialNorm_le_spatialHolderNorm n T k σ w)
    have hbR : ‖spatialPartial β w x t‖ ≤ R := (norm_spatialPartial_le hw1 hβ x ht).trans hnorm_R
    have hconst1 : 1 ≤ (K * max (1 : ℝ) n + 1) * (2 * max (1 : ℝ) n) := by
      have : 1 ≤ 2 * max (1 : ℝ) n := by linarith [le_max_left (1 : ℝ) n]
      nlinarith
    calc ‖spatialPartial β w x t‖
        = ‖spatialPartial β w x t‖ ^ (1 - θ) * ‖spatialPartial β w x t‖ ^ θ := by
          rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) hθ0]
          ring_nf; exact (Real.rpow_one _).symm
      _ ≤ L ^ (1 - θ) * R ^ θ :=
          mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hbL (by linarith))
            (Real.rpow_le_rpow (norm_nonneg _) hbR hθ0) (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg hL0 _)
      _ ≤ (K * max (1 : ℝ) n + 1) * (2 * max (1 : ℝ) n) * L ^ (1 - θ) * R ^ θ := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left
            (mul_nonneg (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hR0 _)) hconst1
  · have hβ_eq : β.degree = k + 1 := by omega
    obtain ⟨i, hi_pos⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
    set α : MultiIndex n := β - Pi.single i 1
    have hαβ : α + Pi.single i 1 = β := sub_single_add_single hi_pos
    have hαdeg : α.degree = k := by
      have hsub := degree_sub_of_le (α := β) (γ := Pi.single i 1) fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using hi_pos
        · simp [hj]
      rw [MultiIndex.degree_single, hβ_eq] at hsub
      exact hsub.trans (Nat.add_sub_cancel k 1)
    have hαmem : α ∈ MultiIndex.degreeLeFinset n k := MultiIndex.mem_degreeLeFinset_iff.mpr hαdeg.le
    have hcd : ContDiff ℝ 1 (fun y ↦ spatialPartial α w y t) := by
      simp only [spatialPartial_def]
      have hcd1 : ContDiff ℝ ((1 + α.degree : ℕ) : WithTop ℕ∞) (fun y ↦ w y t) :=
        (hwb.1 t ht).of_le (by exact_mod_cast (by omega : 1 + α.degree ≤ k + 1))
      have hka : (1 + α.degree : WithTop ℕ∞) ≤ ((1 + α.degree : ℕ) : WithTop ℕ∞) := by
        simp [Nat.cast_add]
      exact MultiIndex.ContDiff.partialDerivAlpha hcd1 α hka
    have hderiv_eq : ∀ y : Euc n,
        PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ spatialPartial α w z t) y =
          spatialPartial β w y t := by
      intro y
      simp only [spatialPartial_def, ← hαβ]
      exact (MultiIndex.partialDerivAlpha_add_single α i
        ((hwb.1 t ht).of_le (by exact_mod_cast (by omega : α.degree + 1 ≤ k + 1))).contDiffAt).symm
    have hA : ∀ h : Euc n, ‖h‖ ≤ 1 →
        ‖spatialPartial α w (x + h) t - spatialPartial α w x t‖ ≤ (2 * L) * ‖h‖ ^ σ := fun h _ ↦ by
      simpa only [add_sub_cancel_left] using norm_partial_sub_le_mul_rpow hwL hσ0 hαmem (x + h) x ht
    have hB : ∀ h : Euc n, ‖h‖ ≤ 1 →
        ‖PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ spatialPartial α w y t) (x + h) -
          PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ spatialPartial α w y t) x‖ ≤
          (max (1 : ℝ) n * R) * ‖h‖ ^ τ := by
      intro h hh
      rw [hderiv_eq (x + h), hderiv_eq x]
      by_cases htau : τ = 1
      · subst htau; simp only [↓reduceIte] at hw ⊢
        have hw2 := ((hasFiniteSpatialHolder_iff w).mp hw).1
        calc ‖spatialPartial β w (x + h) t - spatialPartial β w x t‖
            ≤ (n : ℝ) * spatialNorm n T (k + 2) w * ‖x + h - x‖ :=
              hw2.norm_partial_sub_le_mul_norm hβ (x + h) x ht le_rfl
          _ = (n : ℝ) * R * ‖h‖ ^ (1 : ℝ) := by
              simp only [R, ↓reduceIte, spatialHolderNorm_zero_exp, add_sub_cancel_left,
                Real.rpow_one]
          _ ≤ (max (1 : ℝ) n * R) * ‖h‖ ^ (1 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hR0)
                (Real.rpow_nonneg (norm_nonneg _) _)
      · have hw' : HasFiniteSpatialHolder n T (k + 1) τ w := by simpa [htau] using hw
        have hR_eq : R = spatialHolderNorm n T (k + 1) τ w := by simp [R, htau]
        have hsub := norm_partial_sub_le_of_pos hw' hτ0 hβ (x := x + h) (y := x) ht
          (by rwa [add_sub_cancel_left])
        rw [add_sub_cancel_left] at hsub
        calc ‖spatialPartial β w (x + h) t - spatialPartial β w x t‖
            ≤ spatialHolderNorm n T (k + 1) τ w * ‖h‖ ^ τ := hsub
          _ = R * ‖h‖ ^ τ := by rw [hR_eq]
          _ ≤ (max (1 : ℝ) n * R) * ‖h‖ ^ τ :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hR0 (le_max_left _ _))
                (Real.rpow_nonneg (norm_nonneg _) _)
    have hAB : 2 * L ≤ (K * max (1 : ℝ) n) * (max (1 : ℝ) n * R) := by
      calc 2 * L ≤ K * R := (mul_le_mul_of_nonneg_left hL_le_R zero_le_two).trans_eq (by
            dsimp only [K]; ring)
        _ ≤ K * ((max (1 : ℝ) n) ^ 2 * R) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR0
              (by nlinarith [le_max_left (1 : ℝ) n])) (by positivity)
        _ = (K * max (1 : ℝ) n) * (max (1 : ℝ) n * R) := by ring
    have hbound := norm_partialDeriv_le_of_holder_bounds hcd i (σ := σ) (τ := τ)
      (K := K * max (1 : ℝ) n) (A := 2 * L) (B := max (1 : ℝ) n * R)
      hσ0 hσ1 hτ0 hτ1 hK_mono (mul_nonneg zero_le_two hL0)
      (mul_nonneg (by positivity) hR0) hAB hA hB
    rw [hderiv_eq x] at hbound
    calc ‖spatialPartial β w x t‖
        ≤ (K * max (1 : ℝ) n + 1) * (2 * L) ^ (1 - θ) * (max (1 : ℝ) n * R) ^ θ := by
          simpa only [h1mθ] using hbound
      _ ≤ (K * max (1 : ℝ) n + 1) * (2 * max (1 : ℝ) n) * L ^ (1 - θ) * R ^ θ := by
          rw [Real.mul_rpow zero_le_two hL0, Real.mul_rpow (by positivity) hR0]
          have h2pow : (2 : ℝ) ^ (1 - θ) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
              (Real.rpow_one _)
          have hmpow : (max (1 : ℝ) n) ^ θ ≤ max (1 : ℝ) n :=
            (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hθ1).trans_eq (Real.rpow_one _)
          calc (K * max (1 : ℝ) n + 1) * (2 ^ (1 - θ) * L ^ (1 - θ)) *
                ((max (1 : ℝ) n) ^ θ * R ^ θ)
              = (K * max (1 : ℝ) n + 1) * (2 ^ (1 - θ) * (max (1 : ℝ) n) ^ θ) *
                  (L ^ (1 - θ) * R ^ θ) := by ring
            _ ≤ (K * max (1 : ℝ) n + 1) * (2 * max (1 : ℝ) n) * (L ^ (1 - θ) * R ^ θ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul h2pow hmpow (Real.rpow_nonneg (by positivity) _) zero_le_two)
                  (by positivity)) (mul_nonneg (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hR0 _))
            _ = _ := by ring

/-- General multiplicative interpolation inequality for spatial Hölder norms `|w|_{s, σ}`:
if `r₁ = s₁ + σ₁ ≤ r₂ = s₂ + σ₂ ≤ r₃ = s₃ + σ₃` with `r₁ < r₃` and `0 ≤ σᵢ < 1`, then
`|w|_{s₂, σ₂} ≤ C * |w|_{s₁, σ₁}^{1 - θ} * |w|_{s₃, σ₃}^θ` where `θ = (r₂ - r₁) / (r₃ - r₁)`
and `C > 0` depends only on `n, s₁, σ₁, s₂, σ₂, s₃, σ₃` (independent of `w` and `T`). -/
theorem spatialHolderNorm_interp (n s₁ s₂ s₃ : ℕ) {σ₁ σ₂ σ₃ : ℝ}
    (hσ₁0 : 0 ≤ σ₁) (hσ₁1 : σ₁ < 1) (hσ₂0 : 0 ≤ σ₂) (hσ₂1 : σ₂ < 1)
    (hσ₃0 : 0 ≤ σ₃) (hσ₃1 : σ₃ < 1)
    (hr₁₂ : (s₁ : ℝ) + σ₁ ≤ s₂ + σ₂) (hr₂₃ : (s₂ : ℝ) + σ₂ ≤ s₃ + σ₃)
    (hr₁₃ : (s₁ : ℝ) + σ₁ < s₃ + σ₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (w : Euc n → ℝ → F), HasFiniteSpatialHolder n T s₃ σ₃ w →
      let θ : ℝ := ((s₂ : ℝ) + σ₂ - (s₁ + σ₁)) / ((s₃ : ℝ) + σ₃ - (s₁ + σ₁))
      spatialHolderNorm n T s₂ σ₂ w ≤
        C * (spatialHolderNorm n T s₁ σ₁ w) ^ (1 - θ) *
          (spatialHolderNorm n T s₃ σ₃ w) ^ θ := by
  let r₁ : ℝ := s₁ + σ₁
  let r₂ : ℝ := s₂ + σ₂
  let r₃ : ℝ := s₃ + σ₃
  have hfl : ∀ k : ℕ, ∀ σ : ℝ, 0 ≤ σ → σ < 1 → Nat.floor ((k : ℝ) + σ) = k := fun k σ h0 h1 ↦
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le hr₁₂ with heq₁₂ | hlt₁₂
  · refine ⟨1, one_pos, fun T F _ _ w _ ↦ ?_⟩
    dsimp only
    have hs : s₂ = s₁ := by
      have h := congrArg Nat.floor heq₁₂
      rw [hfl s₁ σ₁ hσ₁0 hσ₁1, hfl s₂ σ₂ hσ₂0 hσ₂1] at h
      exact h.symm
    subst hs
    have hσ : σ₂ = σ₁ := by linarith [heq₁₂]
    subst hσ
    simp only [sub_self, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, one_mul, mul_one,
      le_refl]
  · rcases eq_or_lt_of_le hr₂₃ with heq₂₃ | hlt₂₃
    · refine ⟨1, one_pos, fun T F _ _ w _ ↦ ?_⟩
      dsimp only
      have hs : s₂ = s₃ := by
        have h := congrArg Nat.floor heq₂₃
        rwa [hfl s₂ σ₂ hσ₂0 hσ₂1, hfl s₃ σ₃ hσ₃0 hσ₃1] at h
      subst hs
      have hσ : σ₂ = σ₃ := by linarith [heq₂₃]
      subst hσ
      rw [div_self (by linarith [hr₁₃]), sub_self, Real.rpow_zero, Real.rpow_one, one_mul, one_mul]
    · let ints : Finset ℝ :=
        ((Finset.range (s₃ + 2)).image (fun k : ℕ ↦ (k : ℝ))).filter (fun y ↦ r₁ ≤ y ∧ y ≤ r₃)
      let S : Finset ℝ := ({r₁, r₂, r₃} : Finset ℝ) ∪ ints
      let L : List ℝ := S.sort (· ≤ ·)
      have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
      have hL_pw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
      have hL_len_ge : 3 ≤ L.length := by
        rw [Finset.length_sort]
        have hcard3 : ({r₁, r₂, r₃} : Finset ℝ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using hlt₂₃.ne
          · simpa using ⟨hlt₁₂.ne, hr₁₃.ne⟩
        exact hcard3 ▸ Finset.card_le_card Finset.subset_union_left
      let m : ℕ := L.length - 1
      have hm2 : 2 ≤ m := by omega
      have hL_eq : L.length = m + 1 := by omega
      let x : Fin (m + 1) → ℝ := fun i ↦ L[i.val]'(by omega)
      have hx_strict : StrictMono x := fun i j hij ↦ lt_of_le_of_ne
        (List.pairwise_iff_getElem.mp hL_pw i.val j.val (by omega) (by omega) hij)
        (fun h ↦ hij.ne (Fin.ext ((hL_nodup.getElem_inj_iff (i := i.val) (j := j.val)).mp h)))
      have hx_mem : ∀ i : Fin (m + 1), x i ∈ S := fun i ↦
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have hS_bounds : ∀ y ∈ S, r₁ ≤ y ∧ y ≤ r₃ := by
        intro y hy
        rcases Finset.mem_union.mp hy with htri | hint
        · rcases Finset.mem_insert.mp htri with rfl | h2
          · exact ⟨le_rfl, hr₁₃.le⟩
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact ⟨hr₁₂, hr₂₃⟩
            · rw [Finset.mem_singleton] at h3; subst h3; exact ⟨hr₁₃.le, le_rfl⟩
        · exact (Finset.mem_filter.mp hint).2
      have hx_eq_of_mem : ∀ y ∈ S, ∃ i : Fin (m + 1), x i = y := fun y hy ↦
        let ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hy)
        ⟨⟨k, hL_eq ▸ hk⟩, hkeq⟩
      have hx0 : x 0 = r₁ := by
        obtain ⟨i₀, hi₀⟩ := hx_eq_of_mem r₁ (Finset.subset_union_left (by simp))
        linarith [(hS_bounds (x 0) (hx_mem 0)).1, hx_strict.monotone (Fin.zero_le i₀)]
      let xL : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      have hxL : x xL = r₃ := by
        obtain ⟨iL, hiL⟩ := hx_eq_of_mem r₃ (Finset.subset_union_left (by simp))
        have hle : x xL ≤ r₃ := (hS_bounds (x xL) (hx_mem xL)).2
        have hge : x iL ≤ x xL :=
          hx_strict.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ iL.isLt))
        linarith
      obtain ⟨j₂, hj₂⟩ := hx_eq_of_mem r₂ (Finset.subset_union_left (by simp))
      let C_same : ℝ := 1 + 2 * max (1 : ℝ) n
      let C_deriv : ℝ := (2 * (1 + (n : ℝ)) * max (1 : ℝ) n + 1) * (2 * max (1 : ℝ) n)
      let C_step : ℝ := max C_same C_deriv
      have hC_step_ge1 : 1 ≤ C_step :=
        le_trans (by dsimp only [C_same]; linarith [le_max_left (1 : ℝ) n]) (le_max_left _ _)
      obtain ⟨K, hKpos, hlog⟩ := grid_log_convex_bound hm2 hx_strict hC_step_ge1
      refine ⟨K, hKpos, fun T F _ _ w hw ↦ ?_⟩
      dsimp only
      let gridNorm := fun y : ℝ ↦ spatialHolderNorm n T (Nat.floor y) (y - (Nat.floor y : ℝ)) w
      let M : Fin (m + 1) → ℝ := fun i ↦ gridNorm (x i)
      have hM0 : ∀ i, 0 ≤ M i := fun i ↦ spatialHolderNorm_nonneg _ _ _ _ _
      have hstep : ∀ k : ℕ, 1 ≤ k → ∀ hk : k + 1 ≤ m,
          let j0 : Fin (m + 1) := ⟨k - 1, by omega⟩
          let j : Fin (m + 1) := ⟨k, by omega⟩
          let j1 : Fin (m + 1) := ⟨k + 1, by omega⟩
          let wt : ℝ := (x j1 - x j) / (x j1 - x j0)
          M j ≤ C_step * (M j0) ^ wt * (M j1) ^ (1 - wt) := by
        intro k hk1 hk2 j0 j j1 wt
        have ha_b : x j0 < x j := hx_strict (Fin.mk_lt_mk.mpr (by omega))
        have hb_c : x j < x j1 := hx_strict (Fin.mk_lt_mk.mpr (by omega))
        have ha_r1 : r₁ ≤ x j0 := (hS_bounds (x j0) (hx_mem j0)).1
        have hc_r3 : x j1 ≤ r₃ := (hS_bounds (x j1) (hx_mem j1)).2
        have hr1_0 : 0 ≤ r₁ := by dsimp only [r₁]; positivity
        have hb_nonneg : 0 ≤ x j := by linarith
        have hnat_le_x : ∀ p : ℕ, (p : ℝ) < x j → p < s₃ + 2 → (p : ℝ) ≤ x j0 := by
          intro p hp_lt hp_s3; by_contra hlt; push Not at hlt
          obtain ⟨jp, hjp⟩ := hx_eq_of_mem (p : ℝ) (Finset.subset_union_right
            (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨p, Finset.mem_range.mpr hp_s3, rfl⟩, by linarith, by linarith⟩))
          have hjp_lt : jp < j := hx_strict.lt_iff_lt.mp (by rw [hjp]; exact hp_lt)
          have hjp_val : jp.val < k := hjp_lt
          have hjp_le : jp ≤ j0 := Fin.le_iff_val_le_val.mpr (by dsimp [j0]; omega)
          linarith [hx_strict.monotone hjp_le]
        have hx_le_nat : ∀ p : ℕ, x j < (p : ℝ) → p < s₃ + 2 → x j1 ≤ (p : ℝ) := by
          intro p hp_gt hp_s3; by_contra hgt; push Not at hgt
          obtain ⟨jp, hjp⟩ := hx_eq_of_mem (p : ℝ) (Finset.subset_union_right
            (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨p, Finset.mem_range.mpr hp_s3, rfl⟩, by linarith, by linarith⟩))
          have hj_lt : j < jp := hx_strict.lt_iff_lt.mp (by rw [hjp]; exact hp_gt)
          have hj_val : k < jp.val := hj_lt
          have hj1_le : j1 ≤ jp := Fin.le_iff_val_le_val.mpr (by dsimp [j1]; omega)
          linarith [hx_strict.monotone hj1_le]
        by_cases hint : ∃ p : ℕ, x j = (p : ℝ)
        · obtain ⟨p, hp⟩ := hint
          have hp_pos : 0 < p := by
            by_contra hp0
            have hx0' : x j = 0 := by simpa [show p = 0 by omega] using hp
            have hr1_0 : 0 ≤ r₁ := by dsimp only [r₁]; positivity
            linarith
          set kf : ℕ := p - 1
          have hpkf : p = kf + 1 := by omega
          have hxj_eq : x j = (kf : ℝ) + 1 := by rw [hp, hpkf]; push_cast; ring
          have hp_le_s3 : p ≤ s₃ := by
            have hp_lt : (p : ℝ) < s₃ + 1 := by linarith [hxL]
            by_contra hpgt
            have h1 : (s₃ + 1 : ℝ) ≤ p := by exact_mod_cast (by omega : s₃ + 1 ≤ p)
            linarith
          have hkf_le_a : (kf : ℝ) ≤ x j0 := hnat_le_x kf (by linarith) (by omega)
          have hc_le_kf2 : x j1 ≤ (kf : ℝ) + 2 := by
            simpa [Nat.cast_add] using hx_le_nat (kf + 2)
              (by rw [hxj_eq]; push_cast; linarith) (by omega)
          set σ' : ℝ := x j0 - kf
          set τ' : ℝ := x j1 - (kf + 1)
          have hσ'0 : 0 ≤ σ' := by linarith
          have hσ'1 : σ' < 1 := by linarith
          have hτ'0 : 0 < τ' := by linarith
          have hτ'1 : τ' ≤ 1 := by linarith
          have hw_hw : if τ' = 1 then HasFiniteSpatialHolder n T (kf + 2) 0 w
              else HasFiniteSpatialHolder n T (kf + 1) τ' w := by
            by_cases hτ : τ' = 1
            · simp only [hτ, ↓reduceIte]
              refine hasFiniteSpatialHolder_mono_real le_rfl one_pos hσ₃0 hσ₃1 ?_ hw
              push_cast; linarith [hc_r3, show x j1 = kf + 2 by linarith [hτ]]
            · simp only [hτ, ↓reduceIte]
              refine hasFiniteSpatialHolder_mono_real hτ'0.le (by linarith [lt_of_le_of_ne hτ'1 hτ])
                hσ₃0 hσ₃1 ?_ hw
              push_cast; linarith [hc_r3]
          have hinterp := spatialHolderNorm_step_deriv_interp hσ'0 hσ'1 hτ'0 hτ'1 hw_hw
          have hfl_j : M j = spatialHolderNorm n T (kf + 1) 0 w := by
            dsimp only [M, gridNorm]
            rw [show Nat.floor (x j) = kf + 1 by rw [hp, hpkf, Nat.floor_natCast],
              show x j - ((kf + 1 : ℕ) : ℝ) = 0 by push_cast; linarith [hxj_eq]]
          have hfl_j0 : M j0 = spatialHolderNorm n T kf σ' w := by
            dsimp only [M, gridNorm]
            rw [(Nat.floor_eq_iff (by linarith)).mpr ⟨hkf_le_a, by linarith⟩]
          have hfl_j1 : M j1 = (if τ' = 1 then spatialHolderNorm n T (kf + 2) 0 w
              else spatialHolderNorm n T (kf + 1) τ' w) := by
            dsimp only [M, gridNorm]
            by_cases hτ : τ' = 1
            · simp only [hτ, ↓reduceIte]
              rw [show x j1 = ((kf + 2 : ℕ) : ℝ) by push_cast; linarith [hτ], Nat.floor_natCast]
              congr 1; simp
            · simp only [hτ, ↓reduceIte]
              have hfl1 : Nat.floor (x j1) = kf + 1 :=
                (Nat.floor_eq_iff (by linarith)).mpr ⟨by push_cast; linarith, by
                  push_cast; linarith [lt_of_le_of_ne hτ'1 hτ]⟩
              rw [hfl1]; congr 1; push_cast; ring
          have hwt_eq : wt = τ' / (1 + τ' - σ') := by dsimp only [wt, σ', τ']; rw [hxj_eq]; ring
          have hden1 : 1 + τ' - σ' = x j1 - x j0 := by dsimp only [σ', τ']; ring
          have h1mwt_eq : (1 - σ') / (1 + τ' - σ') = 1 - wt := by
            rw [hden1]; dsimp only [wt, σ']; rw [hxj_eq]
            field_simp [show x j1 - x j0 ≠ 0 by linarith]; ring
          have hwt_sub : 1 - (1 - wt) = wt := by ring
          rw [hfl_j, hfl_j0, hfl_j1]
          dsimp only at hinterp
          rw [h1mwt_eq, hwt_sub] at hinterp
          refine hinterp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_right _ _)
            (Real.rpow_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) _))
            (Real.rpow_nonneg (by split_ifs <;> exact spatialHolderNorm_nonneg _ _ _ _ _) _))
        · set kf : ℕ := Nat.floor (x j)
          have hkf_lt : (kf : ℝ) < x j :=
            lt_of_le_of_ne (Nat.floor_le hb_nonneg) (fun h ↦ hint ⟨kf, h.symm⟩)
          have hlt_kf1 : x j < (kf : ℝ) + 1 := Nat.lt_floor_add_one (x j)
          have hkf_le_s3 : kf ≤ s₃ := by
            have h1 : (kf : ℝ) < s₃ + 1 := by linarith [hxL]
            by_contra hgt
            have h2 : (s₃ + 1 : ℝ) ≤ kf := by exact_mod_cast (by omega : s₃ + 1 ≤ kf)
            linarith
          have hkf_le_a : (kf : ℝ) ≤ x j0 := hnat_le_x kf hkf_lt (by omega)
          have hc_le_kf1 : x j1 ≤ (kf : ℝ) + 1 := by
            simpa [Nat.cast_add] using hx_le_nat (kf + 1)
              (by simpa [Nat.cast_add] using hlt_kf1) (by omega)
          set σ₁' : ℝ := x j0 - kf
          set σ₂' : ℝ := x j - kf
          set σ₃' : ℝ := x j1 - kf
          have hσ₁'0 : 0 ≤ σ₁' := by linarith
          have hσ₁'2 : σ₁' < σ₂' := by linarith
          have hσ₂'3 : σ₂' < σ₃' := by linarith
          have hσ₃'1 : σ₃' ≤ 1 := by linarith
          have hw_hw : if σ₃' = 1 then HasFiniteSpatialHolder n T (kf + 1) 0 w
              else HasFiniteSpatialHolder n T kf σ₃' w := by
            by_cases hσ : σ₃' = 1
            · simp only [hσ, ↓reduceIte]
              refine hasFiniteSpatialHolder_mono_real le_rfl one_pos hσ₃0 hσ₃1 ?_ hw
              push_cast; linarith [hc_r3, show x j1 = kf + 1 by linarith [hσ]]
            · simp only [hσ, ↓reduceIte]
              refine hasFiniteSpatialHolder_mono_real (by linarith) (lt_of_le_of_ne hσ₃'1 hσ)
                hσ₃0 hσ₃1 ?_ hw
              linarith [hc_r3]
          have hinterp := spatialHolderNorm_interp_same_deg hσ₁'0 hσ₁'2 hσ₂'3 hσ₃'1 hw_hw
          have hfl_j : M j = spatialHolderNorm n T kf σ₂' w := by dsimp only [M, gridNorm]
          have hfl_j0 : M j0 = spatialHolderNorm n T kf σ₁' w := by
            dsimp only [M, gridNorm]
            rw [(Nat.floor_eq_iff (by linarith)).mpr ⟨hkf_le_a, by linarith⟩]
          have hfl_j1 : M j1 = (if σ₃' = 1 then spatialHolderNorm n T (kf + 1) 0 w
              else spatialHolderNorm n T kf σ₃' w) := by
            dsimp only [M, gridNorm]
            by_cases hσ : σ₃' = 1
            · simp only [hσ, ↓reduceIte]
              rw [show x j1 = ((kf + 1 : ℕ) : ℝ) by push_cast; linarith [hσ], Nat.floor_natCast]
              congr 1; simp
            · simp only [hσ, ↓reduceIte]
              rw [(Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith,
                by linarith [lt_of_le_of_ne hσ₃'1 hσ]⟩]
          have h1mwt_eq : (σ₂' - σ₁') / (σ₃' - σ₁') = 1 - wt := by
            dsimp only [wt, σ₁', σ₂', σ₃']; field_simp [show x j1 - x j0 ≠ 0 by linarith]; ring
          have hwt_eq : 1 - (σ₂' - σ₁') / (σ₃' - σ₁') = wt := by linarith [h1mwt_eq]
          rw [hfl_j, hfl_j0, hfl_j1]
          dsimp only at hinterp
          rw [h1mwt_eq, show 1 - (1 - wt) = wt by ring] at hinterp
          refine hinterp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_left _ _)
            (Real.rpow_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) _))
            (Real.rpow_nonneg (by split_ifs <;> exact spatialHolderNorm_nonneg _ _ _ _ _) _))
      have hres := hlog M hM0 hstep j₂
      have hM0_eq : M 0 = spatialHolderNorm n T s₁ σ₁ w := by
        dsimp only [M, gridNorm]; rw [hx0]; dsimp only [r₁]
        rw [hfl s₁ σ₁ hσ₁0 hσ₁1]; simp
      have hML_eq : M xL = spatialHolderNorm n T s₃ σ₃ w := by
        dsimp only [M, gridNorm]; rw [hxL]; dsimp only [r₃]
        rw [hfl s₃ σ₃ hσ₃0 hσ₃1]; simp
      have hMj2_eq : M j₂ = spatialHolderNorm n T s₂ σ₂ w := by
        dsimp only [M, gridNorm]; rw [hj₂]; dsimp only [r₂]
        rw [hfl s₂ σ₂ hσ₂0 hσ₂1]; simp
      have hth_eq : (x j₂ - x 0) / (x xL - x 0) =
          ((s₂ : ℝ) + σ₂ - (s₁ + σ₁)) / ((s₃ : ℝ) + σ₃ - (s₁ + σ₁)) := by
        rw [hj₂, hx0, hxL]
      dsimp only at hres
      change M j₂ ≤ K * M 0 ^ (1 - (x j₂ - x 0) / (x xL - x 0)) *
          M xL ^ ((x j₂ - x 0) / (x xL - x 0)) at hres
      rwa [hMj2_eq, hM0_eq, hML_eq, hth_eq] at hres

/-- Integer-order multiplicative interpolation `|w|_{s₂} ≤ C |w|_{s₁}^{1 - θ} |w|_{s₃}^θ`. -/
theorem spatialNorm_interp (n s₁ s₂ s₃ : ℕ) (hs₁₂ : s₁ ≤ s₂) (hs₂₃ : s₂ ≤ s₃) (hs₁₃ : s₁ < s₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (w : Euc n → ℝ → F), HasBoundedSpatialDerivs n T s₃ w →
      let θ : ℝ := ((s₂ : ℝ) - s₁) / ((s₃ : ℝ) - s₁)
      spatialNorm n T s₂ w ≤ C * (spatialNorm n T s₁ w) ^ (1 - θ) * (spatialNorm n T s₃ w) ^ θ := by
  obtain ⟨C, hC, h⟩ := spatialHolderNorm_interp n s₁ s₂ s₃ le_rfl zero_lt_one le_rfl zero_lt_one
    le_rfl zero_lt_one (by exact_mod_cast hs₁₂) (by exact_mod_cast hs₂₃) (by exact_mod_cast hs₁₃)
  refine ⟨C, hC, fun T F _ _ w hw ↦ ?_⟩
  have hw0 : HasFiniteSpatialHolder n T s₃ 0 w :=
    (hasFiniteSpatialHolder_iff w).mpr ⟨hw, fun h0 ↦ (h0 rfl).elim⟩
  simpa only [spatialHolderNorm_zero_exp, add_zero] using h T w hw0

/-- Common-exponent Hölder interpolation `|w|_{s₂, σ} ≤ C |w|_{s₁, σ}^{1 - θ} |w|_{s₃, σ}^θ`. -/
theorem spatialHolderNorm_interp_same_exp (n s₁ s₂ s₃ : ℕ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hs₁₂ : s₁ ≤ s₂) (hs₂₃ : s₂ ≤ s₃) (hs₁₃ : s₁ < s₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (w : Euc n → ℝ → F), HasFiniteSpatialHolder n T s₃ σ w →
      let θ : ℝ := ((s₂ : ℝ) - s₁) / ((s₃ : ℝ) - s₁)
      spatialHolderNorm n T s₂ σ w ≤
        C * (spatialHolderNorm n T s₁ σ w) ^ (1 - θ) *
          (spatialHolderNorm n T s₃ σ w) ^ θ := by
  obtain ⟨C, hC, h⟩ := spatialHolderNorm_interp n s₁ s₂ s₃ hσ0 hσ1 hσ0 hσ1 hσ0 hσ1
    (by linarith [show (s₁ : ℝ) ≤ s₂ by exact_mod_cast hs₁₂])
    (by linarith [show (s₂ : ℝ) ≤ s₃ by exact_mod_cast hs₂₃])
    (by linarith [show (s₁ : ℝ) < s₃ by exact_mod_cast hs₁₃])
  refine ⟨C, hC, fun T F _ _ w hw ↦ ?_⟩
  have hθ : ((s₂ : ℝ) + σ - (s₁ + σ)) / ((s₃ : ℝ) + σ - (s₁ + σ)) =
      ((s₂ : ℝ) - s₁) / ((s₃ : ℝ) - s₁) := by ring_nf
  simpa only [hθ] using h T w hw

/-- Endpoint interpolation `|w|_{k, σ} ≤ C |w|_{0, σ}^{1 - k/s} |w|_{s, σ}^{k/s}`
for `0 ≤ k ≤ s`. -/
theorem spatialHolderNorm_le_interp_endpoints (n k s : ℕ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hks : k ≤ s) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (w : Euc n → ℝ → F), HasFiniteSpatialHolder n T s σ w →
      let θ : ℝ := (k : ℝ) / (s : ℝ)
      spatialHolderNorm n T k σ w ≤
        C * (spatialHolderNorm n T 0 σ w) ^ (1 - θ) *
          (spatialHolderNorm n T s σ w) ^ θ := by
  simpa using spatialHolderNorm_interp_same_exp n 0 k s hσ0 hσ1 (Nat.zero_le k) hks hs

end Interpolation

end Papers.arxiv_2611_15678
