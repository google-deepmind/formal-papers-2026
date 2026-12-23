/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00681.QuadraticRegularization

import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space
/-!
# Truncated Fixed-Point Operator for Regularized Quadratic MFG (`Section 5`)

This module constructs the smooth positivity truncation `posFloor` and compact continuous
fixed-point operator `TEps` on `H^{2k}(𝕋^d) × H^{2k}(𝕋^d)` for the regularized quadratic
logarithmic MFG system `\eqref{Rmfg}` (`\sigma \in (0, 1)`, `4k > d + 4`) from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

It proves periodic continuity and uniform `C^2` Fourier-evaluation bounds, pointwise sign bounds
for the regularized logarithmic/penalty terms, continuity of `TEps`, and precompactness of images
of bounded balls under `TEps` via `regResolventCLM`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Periodic Continuity, `fourierEval` Linearity, and Uniform `C^2` Bounds -/

section PeriodicContinuityAndFourierBounds

/-- Two continuous unit-periodic functions agreeing a.e. on `unitCube d` agree everywhere on
`Euc d`. -/
theorem eq_of_isPeriodicContDiff_ae_eq {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 0 f) (hg : IsPeriodicContDiff 0 g)
    (hae : f =ᵐ[torusMeasure d] g) : ∀ x : Euc d, f x = g x := by
  have heq_cube : ∀ y ∈ unitCube d, f y = g y := by
    intro y hy
    by_contra hne
    let S : Set (Euc d) := {z ∈ unitCube d | f z ≠ g z}
    have hS_open : IsOpen S :=
      (isOpen_unitCube d).inter (isOpen_ne_fun hf.1.continuous hg.1.continuous)
    have hS_sub : S ⊆ unitCube d := fun _ hz ↦ hz.1
    have hS_pos : 0 < torusMeasure d S := by
      rw [torusMeasure_eq, Measure.restrict_apply hS_open.measurableSet,
        Set.inter_eq_left.mpr hS_sub]
      exact hS_open.measure_pos volume ⟨y, hy, hne⟩
    have hS_zero : torusMeasure d S = 0 :=
      measure_mono_null (fun _ hz ↦ hz.2) hae
    exact hS_pos.ne' hS_zero
  have heq_cl : ∀ y ∈ closure (unitCube d), f y = g y :=
    fun y hy ↦ (isClosed_eq hf.1.continuous hg.1.continuous).closure_subset_iff.mpr
      heq_cube hy
  intro x
  let k : Fin d → ℤ := fun i ↦ -⌊x i + 1 / 2⌋
  have hk : x + intVec k ∈ closure (unitCube d) := by
    rw [closure_unitCube]
    intro i
    have hfl := Int.floor_le (x i + 1 / 2)
    have hlt := Int.lt_floor_add_one (x i + 1 / 2)
    simp only [PiLp.add_apply, intVec_apply, k, Int.cast_neg, Set.mem_Icc]
    constructor <;> linarith
  calc f x = f (x + intVec k) := (hf.2 x k).symm
    _ = g (x + intVec k) := heq_cl _ hk
    _ = g x := hg.2 x k

private lemma toEucFun_ae_eq {d : ℕ}
    (v : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d 1)) :
    toEucFun v =ᵐ[torusMeasure d] ((torusL2Equiv d).symm v : Euc d → ℝ) := by
  have h := congrArg (fun z : Lp ℝ 2 (torusMeasure d) ↦ (z : Euc d → ℝ)) (toLp_toEucFun v)
  exact (memLp_toEucFun v).coeFn_toLp.symm.trans (EventuallyEq.of_eq h)

theorem fourierEval_add {d m : ℕ} (hm : 0 < m) (hr : d < 2 * m)
    (u v : UnitAddTorus.PeriodicSobolev d 1 m) (x : Euc d) :
    fourierEval (u + v) x = fourierEval u x + fourierEval v x := by
  refine eq_of_isPeriodicContDiff_ae_eq
    ((fourierEval_isPeriodicContDiff hm.le (by omega) (u + v)).of_le bot_le)
    (((fourierEval_isPeriodicContDiff hm.le (by omega) u).add
      (fourierEval_isPeriodicContDiff hm.le (by omega) v)).of_le bot_le) ?_ x
  have h1 := (fourierEval_ae_eq hm hr (u + v)).trans (toEucFun_ae_eq (u + v).val)
  have h2 := (fourierEval_ae_eq hm hr u).trans (toEucFun_ae_eq u.val)
  have h3 := (fourierEval_ae_eq hm hr v).trans (toEucFun_ae_eq v.val)
  have h4 : (((torusL2Equiv d).symm (u + v).val : Lp ℝ 2 (torusMeasure d)) : Euc d → ℝ)
      =ᵐ[torusMeasure d] fun y ↦
        ((torusL2Equiv d).symm u.val : Euc d → ℝ) y +
        ((torusL2Equiv d).symm v.val : Euc d → ℝ) y := by
    rw [UnitAddTorus.PeriodicSobolev.val_add, map_add]
    exact Lp.coeFn_add ((torusL2Equiv d).symm u.val) ((torusL2Equiv d).symm v.val)
  filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
  rw [hy1, hy4, hy2, hy3]

theorem fourierEval_sub {d m : ℕ} (hm : 0 < m) (hr : d < 2 * m)
    (u v : UnitAddTorus.PeriodicSobolev d 1 m) (x : Euc d) :
    fourierEval (u - v) x = fourierEval u x - fourierEval v x := by
  refine eq_of_isPeriodicContDiff_ae_eq
    ((fourierEval_isPeriodicContDiff hm.le (by omega) (u - v)).of_le bot_le)
    (((fourierEval_isPeriodicContDiff hm.le (by omega) u).sub
      (fourierEval_isPeriodicContDiff hm.le (by omega) v)).of_le bot_le) ?_ x
  have h1 := (fourierEval_ae_eq hm hr (u - v)).trans (toEucFun_ae_eq (u - v).val)
  have h2 := (fourierEval_ae_eq hm hr u).trans (toEucFun_ae_eq u.val)
  have h3 := (fourierEval_ae_eq hm hr v).trans (toEucFun_ae_eq v.val)
  have h4 : (((torusL2Equiv d).symm (u - v).val : Lp ℝ 2 (torusMeasure d)) : Euc d → ℝ)
      =ᵐ[torusMeasure d] fun y ↦
        ((torusL2Equiv d).symm u.val : Euc d → ℝ) y -
        ((torusL2Equiv d).symm v.val : Euc d → ℝ) y := by
    rw [UnitAddTorus.PeriodicSobolev.val_sub, map_sub]
    exact Lp.coeFn_sub ((torusL2Equiv d).symm u.val) ((torusL2Equiv d).symm v.val)
  filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
  rw [hy1, hy4, hy2, hy3]

theorem fourierEval_smul {d m : ℕ} (hm : 0 < m) (hr : d < 2 * m)
    (c : ℝ) (u : UnitAddTorus.PeriodicSobolev d 1 m) (x : Euc d) :
    fourierEval (c • u) x = c * fourierEval u x := by
  have hu := (fourierEval_isPeriodicContDiff hm.le (by omega) u).of_le bot_le
  have hcu : IsPeriodicContDiff 0 (fun y ↦ c * fourierEval u y) :=
    ⟨contDiff_const.mul hu.1, fun y k ↦ by simp [hu.2 y k]⟩
  refine eq_of_isPeriodicContDiff_ae_eq
    ((fourierEval_isPeriodicContDiff hm.le (by omega) (c • u)).of_le bot_le) hcu ?_ x
  have h1 := (fourierEval_ae_eq hm hr (c • u)).trans (toEucFun_ae_eq (c • u).val)
  have h2 := (fourierEval_ae_eq hm hr u).trans (toEucFun_ae_eq u.val)
  have h3 : (((torusL2Equiv d).symm (c • u).val : Lp ℝ 2 (torusMeasure d)) : Euc d → ℝ)
      =ᵐ[torusMeasure d] fun y ↦ c * ((torusL2Equiv d).symm u.val : Euc d → ℝ) y := by
    rw [UnitAddTorus.PeriodicSobolev.val_smul, map_smul]
    filter_upwards [Lp.coeFn_smul c ((torusL2Equiv d).symm u.val)] with y hy
    simpa [smul_eq_mul] using hy
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  rw [hy1, hy3, hy2]

theorem torusL2Equiv_fourierEval {d m : ℕ} (hm : 0 < m) (hr : d < 2 * m)
    (u : UnitAddTorus.PeriodicSobolev d 1 m)
    (hu : MemLp (fourierEval u) 2 (torusMeasure d)) :
    torusL2Equiv d (hu.toLp (fourierEval u)) = u.toL2 := by
  have hlp : hu.toLp (fourierEval u) = (torusL2Equiv d).symm u.val :=
    (toLp_congr_ae hu (memLp_toEucFun u.val) (fourierEval_ae_eq hm hr u)).trans
      (toLp_toEucFun u.val)
  rw [hlp, (torusL2Equiv d).apply_symm_apply]
  exact (UnitAddTorus.PeriodicSobolev.toL2_apply u).symm

/-- In `H^0(𝕋^d)`, the `PeriodicSobolev` norm equals the `L²` norm. -/
theorem norm_periodicSobolev_zero_eq_toL2 {d : ℕ} (u : UnitAddTorus.PeriodicSobolev d 1 0) :
    ‖u‖ = ‖u.toL2‖ := by
  have h1 := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq u
  have h2 := UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one u.toL2
  have h1' : HasSum (fun k : Fin d → ℤ ↦
      (UnitAddTorus.torusCosCoeff u.val k ^ 2 +
        UnitAddTorus.torusSinCoeff u.val k ^ 2)) (‖u‖ ^ 2) := by
    simpa [pow_zero, one_mul] using h1
  have h2' : HasSum (fun k : Fin d → ℤ ↦
      (UnitAddTorus.torusCosCoeff u.val k ^ 2 +
        UnitAddTorus.torusSinCoeff u.val k ^ 2)) (‖u.toL2‖ ^ 2) := by
    simpa [one_pow, one_mul, UnitAddTorus.PeriodicSobolev.toL2_apply] using h2
  have hsq : ‖u‖ ^ 2 = ‖u.toL2‖ ^ 2 := h1'.unique h2'
  have hdiff : (‖u‖ - ‖u.toL2‖) * (‖u‖ + ‖u.toL2‖) = 0 := by nlinarith
  rcases mul_eq_zero.mp hdiff with h | h
  · linarith
  · linarith [norm_nonneg u, norm_nonneg u.toL2]

/-- Uniform pointwise bound on `unitCube d` bounds the `L²` norm under `torusL2Equiv`. -/
theorem norm_torusL2Equiv_le_of_bound {d : ℕ} {f : Euc d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ unitCube d, |f x| ≤ M) :
    ‖torusL2Equiv d (hf.toLp f)‖ ≤ M := by
  rw [(torusL2Equiv d).norm_map, Lp.norm_def]
  have hae : ∀ᵐ x ∂torusMeasure d, ‖(hf.toLp f : Euc d → ℝ) x‖ ≤ M := by
    have hcube : ∀ᵐ x ∂torusMeasure d, x ∈ unitCube d := by
      rw [torusMeasure_eq]
      exact ae_restrict_mem (measurableSet_unitCube d)
    filter_upwards [hf.coeFn_toLp, hcube] with x hx hxc
    rw [hx, Real.norm_eq_abs]
    exact hb x hxc
  have hle := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable _) hae
  have hvol : (torusMeasure d Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ = 1 := by
    simp [torusMeasure, volume_unitCube d]
  rw [hvol, one_mul] at hle
  calc (eLpNorm (hf.toLp f : Euc d → ℝ) 2 (torusMeasure d)).toReal
      ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = M := ENNReal.toReal_ofReal hM

private lemma laplacian_const_zero {d : ℕ} (c : ℝ) :
    Δ (fun _ : Euc d ↦ c) = 0 := by
  funext x
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt contDiff_const.contDiffAt]
  have hp : ∀ i : Fin d, partialDeriv i (fun _ : Euc d ↦ c) = fun _ ↦ 0 :=
    fun i ↦ funext (partialDeriv_const i c)
  simp [hp, partialDeriv_const]

private lemma iterLaplacian_const_zero {d : ℕ} (c : ℝ) :
    ∀ k : ℕ, 1 ≤ k → iterLaplacian k (fun _ : Euc d ↦ c) = 0
  | 0, hk => by omega
  | 1, _ => by
    rw [iterLaplacian_succ, iterLaplacian_zero]
    exact laplacian_const_zero c
  | k + 2, _ => by
    rw [iterLaplacian_succ, iterLaplacian_const_zero c (k + 1) (by omega)]
    exact laplacian_const_zero 0

/-- Constant function `1` in `UnitAddTorus.PeriodicSobolev d 1 m`. -/
def oneSob (d m : ℕ) : UnitAddTorus.PeriodicSobolev d 1 m :=
  let hc : IsPeriodicContDiff (m : WithTop ℕ∞) (fun _ : Euc d ↦ (1 : ℝ)) :=
    ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  ⟨torusL2Equiv d (((hc.of_le bot_le).memLp 2).toLp _),
    memPeriodicSobolev_of_isPeriodicContDiff m hc⟩

theorem fourierEval_oneSob {d m : ℕ} (hm : 0 < m) (hr : d < 2 * m) (x : Euc d) :
    fourierEval (oneSob d m) x = 1 := by
  refine eq_of_isPeriodicContDiff_ae_eq
    ((fourierEval_isPeriodicContDiff hm.le (by omega) (oneSob d m)).of_le bot_le)
    (isPer_coe 0 ⟨contDiff_const, IsUnitPeriodic.const (1 : ℝ)⟩) ?_ x
  have h1 := fourierEval_ae_eq hm hr (oneSob d m)
  have hc : IsPeriodicContDiff (m : WithTop ℕ∞) (fun _ : Euc d ↦ (1 : ℝ)) :=
    ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have h2 := toEucFun_torusL2Equiv_ae ((hc.of_le bot_le).memLp 2)
  exact h1.trans h2

theorem iterPeriodicLaplacianL_oneSob {d k : ℕ} (hk : 1 ≤ k) :
    (iterPeriodicLaplacianL d 1 0 k
      ((oneSob d (2 * k)).toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2 = 0 := by
  have hc : IsPeriodicContDiff (((0 + 2 * k : ℕ) : WithTop ℕ∞)) (fun _ : Euc d ↦ (1 : ℝ)) :=
    ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have htor := torusL2Equiv_iterLaplacian (d := d) (m := 0) k hc
  have hval : (iterPeriodicLaplacianL d 1 0 k
      ((oneSob d (2 * k)).toLower (by omega : 0 + 2 * k ≤ 2 * k))).val = 0 := by
    have hsub : ((oneSob d (2 * k)).toLower (by omega : 0 + 2 * k ≤ 2 * k)).val =
        torusL2Equiv d (((hc.of_le bot_le).memLp 2).toLp _) := by
      rw [UnitAddTorus.PeriodicSobolev.val_toLower]
      rfl
    have heq_f :
        (iterPeriodicLaplacianL d 1 0 k
          ((oneSob d (2 * k)).toLower (by omega : 0 + 2 * k ≤ 2 * k))).val =
        (iterPeriodicLaplacianL d 1 0 k
          ⟨torusL2Equiv d (((hc.of_le bot_le).memLp 2).toLp _),
            memPeriodicSobolev_of_isPeriodicContDiff (0 + 2 * k) hc⟩).val :=
      congrArg UnitAddTorus.PeriodicSobolev.val
        (congrArg (iterPeriodicLaplacianL d 1 0 k) (UnitAddTorus.PeriodicSobolev.ext hsub))
    rw [heq_f, htor]
    have hlp_eq :
        ∀ (hmem : MemLp (iterLaplacian k (fun _ : Euc d ↦ (1 : ℝ))) 2 (torusMeasure d)),
          hmem.toLp (iterLaplacian k (fun _ : Euc d ↦ (1 : ℝ))) = 0 := fun hmem ↦ by
      refine Lp.ext ?_
      exact hmem.coeFn_toLp.trans
        ((EventuallyEq.of_eq (iterLaplacian_const_zero 1 k hk)).trans
          (Lp.coeFn_zero ℝ 2 (torusMeasure d)).symm)
    rw [hlp_eq _, map_zero]
  exact Lp.ext (by simp [UnitAddTorus.PeriodicSobolev.toL2_apply, hval])

theorem isPer_one_grad_fourierEval {d k : ℕ} (hk : d + 4 < 4 * k)
    (u : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    IsPeriodicContDiff 1 (gradient (fourierEval u)) := by
  have hu2 : IsPeriodicContDiff (↑(1 + 1 : ℕ)) (fourierEval u) :=
    fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) u
  simp only [Nat.cast_add, Nat.cast_one] at hu2
  exact hu2.gradient_periodic

theorem exists_fourierEval_C2_bounds {d k : ℕ} (hk : d + 4 < 4 * k) :
    ∃ C > 0, ∀ (u : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) (x y : Euc d),
      |fourierEval u x| ≤ C * ‖u‖ ∧
      ‖∇ (fourierEval u) x‖ ≤ C * ‖u‖ ∧
      |fourierEval u x - fourierEval u y| ≤ C * ‖u‖ * ‖x - y‖ ∧
      |Δ (fourierEval u) x| ≤ C * ‖u‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_iteratedFDeriv_fourierEval_le
    (d := d) (m := 2 * k) (r := 2) (by omega) (by omega)
  obtain ⟨C_lap, hC_lap_pos, hC_lap⟩ := exists_norm_iteratedFDeriv_fourierEval_le
    (d := d) (m := 2 * k - 2) (r := 0) (by omega) (by omega)
  let L_op := UnitAddTorus.periodicLaplacianL d 1 (2 * k - 2)
  let C : ℝ := max C₀ (C_lap * ‖L_op‖ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun u x y ↦ ?_⟩
  have hC₀_le : C₀ ≤ C := le_max_left _ _
  have hC_lap_le : C_lap * ‖L_op‖ ≤ C := by
    have : C_lap * ‖L_op‖ ≤ C_lap * ‖L_op‖ + 1 := le_add_of_nonneg_right zero_le_one
    exact this.trans (le_max_right _ _)
  have hev : |fourierEval u x| ≤ C * ‖u‖ := by
    have h0 := hC₀ u 0 (by omega) x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right hC₀_le (norm_nonneg u))
  have hgrad : ‖∇ (fourierEval u) x‖ ≤ C * ‖u‖ := by
    have h1 := hC₀ u 1 (by omega) x
    rw [norm_iteratedFDeriv_one] at h1
    have hnorm : ‖∇ (fourierEval u) x‖ = ‖fderiv ℝ (fourierEval u) x‖ :=
      (InnerProductSpace.toDual ℝ (Euc d)).symm.norm_map _
    rw [hnorm]
    exact h1.trans (mul_le_mul_of_nonneg_right hC₀_le (norm_nonneg u))
  have hlip : |fourierEval u x - fourierEval u y| ≤ C * ‖u‖ * ‖x - y‖ := by
    have hu2 := fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k)
      (by omega : d < 2 * (2 * k - 2)) u
    have hdiff : ∀ z : Euc d, DifferentiableAt ℝ (fourierEval u) z := fun z ↦
      (hu2.1.differentiable (by simp) z)
    have hfd_bd : ∀ z : Euc d, ‖fderiv ℝ (fourierEval u) z‖ ≤ C * ‖u‖ := fun z ↦ by
      have h1 := hC₀ u 1 (by omega) z
      rw [norm_iteratedFDeriv_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hC₀_le (norm_nonneg u))
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hdiff z) (fun z _ ↦ hfd_bd z) (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using hmv
  have hlap : |Δ (fourierEval u) x| ≤ C * ‖u‖ := by
    have hlap_eq := laplacian_fourierEval (d := d) (m := 2 * k) (r := 0)
      (by omega) (by omega) u
    rw [hlap_eq]
    have h0 := hC_lap (L_op (u.toLower (by omega))) 0 le_rfl x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have hnorm_op : ‖L_op (u.toLower (by omega))‖ ≤ ‖L_op‖ * ‖u‖ :=
      (L_op.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (UnitAddTorus.PeriodicSobolev.norm_toLower_le (by omega) u) (norm_nonneg _))
    calc |fourierEval (L_op (u.toLower (by omega))) x|
        ≤ C_lap * ‖L_op (u.toLower (by omega))‖ := h0
      _ ≤ C_lap * (‖L_op‖ * ‖u‖) := mul_le_mul_of_nonneg_left hnorm_op hC_lap_pos.le
      _ = (C_lap * ‖L_op‖) * ‖u‖ := by ring
      _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right hC_lap_le (norm_nonneg u)
  exact ⟨hev, hgrad, hlip, hlap⟩

end PeriodicContinuityAndFourierBounds

/-! ### 2. Smooth Positive Floor `posFloor` and Pointwise Sign Lemmas -/

section PosFloorAndPointwiseSigns

/-- Smooth positive floor `posFloor ε s`: equals `2 * ε` for `s ≤ ε`, equals `s` for
`2 * ε ≤ s`, and satisfies `posFloor ε s ≥ max s ε` everywhere when `0 < ε`. -/
def posFloor (ε s : ℝ) : ℝ :=
  2 * ε * (1 - Real.smoothTransition ((s - ε) / ε)) + s * Real.smoothTransition ((s - ε) / ε)

lemma contDiff_posFloor {ε : ℝ} : ContDiff ℝ ∞ (posFloor ε) := by
  have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ (s - ε) / ε) :=
    (contDiff_id.sub contDiff_const).div_const ε
  have htr : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.smoothTransition ((s - ε) / ε)) :=
    Real.smoothTransition.contDiff.comp hlin
  exact (contDiff_const.mul (contDiff_const.sub htr)).add (contDiff_id.mul htr)

lemma le_posFloor {ε : ℝ} (hε : 0 < ε) (s : ℝ) : s ≤ posFloor ε s := by
  dsimp only [posFloor]
  set t := Real.smoothTransition ((s - ε) / ε)
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  by_cases hs : s ≤ 2 * ε
  · have h1 : 0 ≤ (1 - t) * (2 * ε - s) := mul_nonneg (by linarith) (by linarith)
    linarith
  · push Not at hs
    have hge : 1 ≤ (s - ε) / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have ht_one : t = 1 := Real.smoothTransition.one_of_one_le hge
    simp [ht_one]

lemma posFloor_ge {ε : ℝ} (hε : 0 < ε) (s : ℝ) : ε ≤ posFloor ε s := by
  dsimp only [posFloor]
  set t := Real.smoothTransition ((s - ε) / ε)
  by_cases hs : s ≤ ε
  · have hle0 : (s - ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    have ht_zero : t = 0 := Real.smoothTransition.zero_of_nonpos hle0
    simp [ht_zero]
    linarith
  · exact (by linarith : ε ≤ s).trans (le_posFloor hε s)

lemma posFloor_eq_self {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 2 * ε ≤ s) :
    posFloor ε s = s := by
  dsimp only [posFloor]
  have hge : 1 ≤ (s - ε) / ε := by
    rw [le_div_iff₀ hε]
    linarith
  rw [Real.smoothTransition.one_of_one_le hge]
  ring

lemma posFloor_le_max {ε : ℝ} (_hε : 0 < ε) (s : ℝ) : posFloor ε s ≤ max s (2 * ε) := by
  dsimp only [posFloor]
  set t := Real.smoothTransition ((s - ε) / ε)
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  have h2ε : 2 * ε ≤ max s (2 * ε) := le_max_right _ _
  have hs : s ≤ max s (2 * ε) := le_max_left _ _
  nlinarith

lemma quad_floor_sign {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    (1 / 2) * s - posFloor ε s - 1 / 2 ≤ -(1 / 2) := by
  have hs := le_posFloor hε s
  have hp := (hε.trans_le (posFloor_ge hε s)).le
  linarith

lemma beta_floor_sign {σ q ε : ℝ} {β : ℝ → ℝ} (hβ : IsAdmissiblePenalty σ q β)
    (hε : 0 < ε) (s : ℝ) :
    -(s - 1) * β (posFloor ε s) ≤ (1 - σ) * β (posFloor ε s) := by
  have hp_pos : 0 < posFloor ε s := hε.trans_le (posFloor_ge hε s)
  have hb_nonpos : β (posFloor ε s) ≤ 0 := hβ.2.1 _ hp_pos
  by_cases hcmp : σ ≤ s
  · have hge : σ ≤ posFloor ε s := hcmp.trans (le_posFloor hε s)
    simp [hβ.2.2.2.2 _ hge]
  · push Not at hcmp
    nlinarith

lemma log_floor_sign {ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε ≤ 1) (s : ℝ) :
    -(s - 1) * Real.log (posFloor ε s) ≤ 0 := by
  have hp_pos : 0 < posFloor ε s := hε.trans_le (posFloor_ge hε s)
  by_cases hs : s ≤ 1
  · have hle1 : posFloor ε s ≤ 1 := (posFloor_le_max hε s).trans (max_le hs h2ε)
    have hlog : Real.log (posFloor ε s) ≤ 0 := Real.log_nonpos hp_pos.le hle1
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog
  · push Not at hs
    have h1 : 1 < posFloor ε s := hs.trans_le (le_posFloor hε s)
    have hlog : 0 ≤ Real.log (posFloor ε s) := (Real.log_pos h1).le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog

end PosFloorAndPointwiseSigns

/-! ### 3. Truncated Fixed-Point Operator `TEps` on `H^{2k} × H^{2k}` -/

section TruncatedFixedPointOperator

/-- Untruncated regularized RHS 1 for `σ (m + Δ^{2k} m) = rhs1Log P β m u`. -/
@[expose] def rhs1Log {d : ℕ} (P : LogQuadraticProblem d) (β : ℝ → ℝ)
    (m u : Euc d → ℝ) (x : Euc d) : ℝ :=
  u x - spatialDiv (fun y ↦ P.a y • ∇ u y) x + ⟪P.b x, ∇ u x⟫_ℝ +
    ‖∇ u x‖ ^ 2 / 2 + P.V x - β (m x) - Real.log (m x)

/-- Untruncated regularized RHS 2 for `σ (u + Δ^{2k} u) = rhs2Log P m u`. -/
@[expose] def rhs2Log {d : ℕ} (P : LogQuadraticProblem d)
    (m u : Euc d → ℝ) (x : Euc d) : ℝ :=
  1 - m x + spatialDiv (fun y ↦ P.a y • ∇ m y) x +
    spatialDiv (fun y ↦ m y • P.b y) x + spatialDiv (fun y ↦ m y • ∇ u y) x

/-- Truncated regularized RHS 1 for `(m, u)` using `posFloor ε m`. -/
@[expose] def rhs1Eps {d : ℕ} (P : LogQuadraticProblem d) (β : ℝ → ℝ) (ε : ℝ)
    (m u : Euc d → ℝ) (x : Euc d) : ℝ :=
  rhs1Log P β (fun y ↦ posFloor ε (m y)) u x

/-- Truncated regularized RHS 2 for `(m, u)` using `posFloor ε m`. -/
@[expose] def rhs2Eps {d : ℕ} (P : LogQuadraticProblem d) (ε : ℝ)
    (m u : Euc d → ℝ) (x : Euc d) : ℝ :=
  1 - m x + spatialDiv (fun y ↦ P.a y • ∇ m y) x +
    spatialDiv (fun y ↦ m y • P.b y) x + spatialDiv (fun y ↦ posFloor ε (m y) • ∇ u y) x

lemma isPer_zero_beta_pos {d : ℕ} {σ q : ℝ} {β : ℝ → ℝ}
    (hβ : IsAdmissiblePenalty σ q β) {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff 0 f) (hf_pos : ∀ x, 0 < f x) :
    IsPeriodicContDiff 0 (fun x ↦ β (f x)) :=
  ⟨contDiff_zero.mpr (hβ.1.continuousOn.comp_continuous hf.1.continuous hf_pos),
    fun x k ↦ congrArg β (hf.2 x k)⟩

lemma isPer_zero_log_pos {d : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff 0 f) (hf_pos : ∀ x, 0 < f x) :
    IsPeriodicContDiff 0 (fun x ↦ Real.log (f x)) :=
  ⟨contDiff_zero.mpr
    (Real.continuousOn_log.comp_continuous hf.1.continuous fun x ↦ (hf_pos x).ne'),
    fun x k ↦ congrArg Real.log (hf.2 x k)⟩

private lemma spatialDiv_gradient_eq_laplacian {d : ℕ} {u : Euc d → ℝ}
    (hu : ContDiff ℝ (↑(2 : ℕ)) u) (x : Euc d) :
    spatialDiv (gradient u) x = Δ u x := by
  have hu' : ContDiff ℝ 2 u := by simpa only [Nat.cast_ofNat] using hu
  rw [spatialDiv_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt hu'.contDiffAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn : (fun y ↦ ∇ u y i) = partialDeriv i u :=
    funext fun y ↦ gradient_apply_eq_partialDeriv u y i
  rw [hfn]

private lemma spatialDiv_comp_smul_grad {d : ℕ} {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {m u : Euc d → ℝ} (hm : Differentiable ℝ m) (hu2 : ContDiff ℝ (↑(2 : ℕ)) u)
    (hgrad_u : Differentiable ℝ (gradient u)) (x : Euc d) :
    spatialDiv (fun y ↦ φ (m y) • ∇ u y) x =
      deriv φ (m x) * ⟪∇ m x, ∇ u x⟫_ℝ + φ (m x) * Δ u x := by
  have hcomp : Differentiable ℝ (fun y ↦ φ (m y)) := hφ.comp hm
  rw [spatialDiv_smul_eq hcomp hgrad_u x]
  have hgrad : ∇ (fun y ↦ φ (m y)) x = deriv φ (m x) • ∇ m x := by
    have hf : HasFDerivAt (fun y ↦ φ (m y)) (deriv φ (m x) • fderiv ℝ m x) x :=
      (hφ (m x)).hasDerivAt.comp_hasFDerivAt x (hm x).hasFDerivAt
    change (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (fun y ↦ φ (m y)) x) =
      deriv φ (m x) • (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ m x)
    rw [hf.fderiv, map_smul]
  rw [hgrad, real_inner_smul_left, spatialDiv_gradient_eq_laplacian hu2 x]

lemma isPer_zero_rhs1Eps {d : ℕ} (P : LogQuadraticProblem d)
    {σ q ε : ℝ} {β : ℝ → ℝ} (hβ : IsAdmissiblePenalty σ q β) (hε : 0 < ε)
    {m u : Euc d → ℝ} (hm : IsPeriodicContDiff 2 m) (hu : IsPeriodicContDiff 2 u) :
    IsPeriodicContDiff 0 (rhs1Eps P β ε m u) := by
  have hu0 : IsPeriodicContDiff 0 u := hu.of_le bot_le
  have hu11 : IsPeriodicContDiff (↑(1 + 1 : ℕ)) u := hu
  simp only [Nat.cast_add, Nat.cast_one] at hu11
  have hgrad_u : IsPeriodicContDiff 1 (gradient u) := hu11.gradient_periodic
  have ha1 : IsPeriodicContDiff 1 P.a := isPer_coe 1 P.ha
  have ha_gu : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ u y) :=
    ⟨ha1.1.smul hgrad_u.1, ha1.2.comp₂ hgrad_u.2 (· • ·)⟩
  have ha_gu01 : IsPeriodicContDiff (↑(0 + 1 : ℕ)) (fun y ↦ P.a y • ∇ u y) := ha_gu
  simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one] at ha_gu01
  have hdiv : IsPeriodicContDiff 0 (spatialDiv (fun y ↦ P.a y • ∇ u y)) :=
    ha_gu01.spatialDiv_periodic
  have hgrad_u0 : IsPeriodicContDiff 0 (gradient u) := hgrad_u.of_le bot_le
  have hbu : IsPeriodicContDiff 0 (fun x ↦ ⟪P.b x, ∇ u x⟫_ℝ) :=
    (isPer_coe 0 P.hb).inner hgrad_u0
  have hsq : IsPeriodicContDiff 0 (fun x ↦ ‖∇ u x‖ ^ 2 / 2) := by
    have hns : IsPeriodicContDiff 0 (fun x ↦ ‖∇ u x‖ ^ 2) :=
      ⟨contDiff_zero.mpr (hgrad_u0.1.continuous.norm.pow 2),
        fun x k ↦ by dsimp only; rw [hgrad_u0.2 x k]⟩
    exact ⟨hns.1.div_const 2, fun x k ↦ by dsimp only; rw [hgrad_u0.2 x k]⟩
  have hm0 : IsPeriodicContDiff 0 m := hm.of_le bot_le
  have hmfl : IsPeriodicContDiff 0 (fun x ↦ posFloor ε (m x)) :=
    ⟨contDiff_zero.mpr (contDiff_posFloor.continuous.comp hm0.1.continuous),
      fun x k ↦ congrArg (posFloor ε) (hm0.2 x k)⟩
  have hfl_pos : ∀ x, 0 < posFloor ε (m x) := fun x ↦ hε.trans_le (posFloor_ge hε _)
  have hbeta := isPer_zero_beta_pos hβ hmfl hfl_pos
  have hlog := isPer_zero_log_pos hmfl hfl_pos
  exact ((((((hu0.sub hdiv).add hbu).add hsq).add (isPer_coe 0 P.hV)).sub hbeta).sub hlog)

lemma isPer_zero_rhs2Eps {d : ℕ} (P : LogQuadraticProblem d) {ε : ℝ}
    {m u : Euc d → ℝ} (hm : IsPeriodicContDiff 2 m) (hu : IsPeriodicContDiff 2 u) :
    IsPeriodicContDiff 0 (rhs2Eps P ε m u) := by
  have hm0 : IsPeriodicContDiff 0 m := hm.of_le bot_le
  have hm1 : IsPeriodicContDiff 1 m := hm.of_le (by simp)
  have hm11 : IsPeriodicContDiff (↑(1 + 1 : ℕ)) m := hm
  have hu11 : IsPeriodicContDiff (↑(1 + 1 : ℕ)) u := hu
  simp only [Nat.cast_add, Nat.cast_one] at hm11 hu11
  have hgrad_m : IsPeriodicContDiff 1 (gradient m) := hm11.gradient_periodic
  have hgrad_u : IsPeriodicContDiff 1 (gradient u) := hu11.gradient_periodic
  have ha1 : IsPeriodicContDiff 1 P.a := isPer_coe 1 P.ha
  have hb1 : IsPeriodicContDiff 1 P.b := isPer_coe 1 P.hb
  have ha_gm : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ m y) :=
    ⟨ha1.1.smul hgrad_m.1, ha1.2.comp₂ hgrad_m.2 (· • ·)⟩
  have hmb : IsPeriodicContDiff 1 (fun y ↦ m y • P.b y) :=
    ⟨hm1.1.smul hb1.1, hm1.2.comp₂ hb1.2 (· • ·)⟩
  have hmfl1 : IsPeriodicContDiff 1 (fun y ↦ posFloor ε (m y)) :=
    ⟨(contDiff_posFloor.of_le (by simp)).comp hm1.1,
      fun x k ↦ congrArg (posFloor ε) (hm1.2 x k)⟩
  have hfl_gu : IsPeriodicContDiff 1 (fun y ↦ posFloor ε (m y) • ∇ u y) :=
    ⟨hmfl1.1.smul hgrad_u.1, hmfl1.2.comp₂ hgrad_u.2 (· • ·)⟩
  have hc1 : IsPeriodicContDiff 0 (fun _ : Euc d ↦ (1 : ℝ)) :=
    isPer_coe 0 ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have ha_gm01 : IsPeriodicContDiff (↑(0 + 1 : ℕ)) (fun y ↦ P.a y • ∇ m y) := ha_gm
  have hmb01 : IsPeriodicContDiff (↑(0 + 1 : ℕ)) (fun y ↦ m y • P.b y) := hmb
  have hfl_gu01 : IsPeriodicContDiff (↑(0 + 1 : ℕ)) (fun y ↦ posFloor ε (m y) • ∇ u y) := hfl_gu
  simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one] at ha_gm01 hmb01 hfl_gu01
  have hd1 := ha_gm01.spatialDiv_periodic
  have hd2 := hmb01.spatialDiv_periodic
  have hd3 := hfl_gu01.spatialDiv_periodic
  exact (((hc1.sub hm0).add hd1).add hd2).add hd3

/-- Embed a `C^0_per(𝕋^d)` function into the periodic Sobolev space `H^0(𝕋^d) = L²(𝕋^d)`. -/
@[expose] def toSob0 {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff 0 f) :
    UnitAddTorus.PeriodicSobolev d 1 0 :=
  ⟨torusL2Equiv d ((hf.memLp 2).toLp f), memPeriodicSobolev_of_isPeriodicContDiff 0 hf⟩

private theorem norm_toSob0_sub_le {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 0 f) (hg : IsPeriodicContDiff 0 g)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ unitCube d, |f x - g x| ≤ M) :
    ‖toSob0 hf - toSob0 hg‖ ≤ M := by
  have heq : toSob0 hf - toSob0 hg = toSob0 (hf.sub hg) := by
    refine UnitAddTorus.PeriodicSobolev.ext ?_
    dsimp only [toSob0]
    have hlp : (hf.memLp 2).toLp f - (hg.memLp 2).toLp g =
        ((hf.sub hg).memLp 2).toLp (fun x ↦ f x - g x) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub ((hf.memLp 2).toLp f) ((hg.memLp 2).toLp g),
        (hf.memLp 2).coeFn_toLp, (hg.memLp 2).coeFn_toLp,
        ((hf.sub hg).memLp 2).coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h4, Pi.sub_apply, h2, h3]
    rw [UnitAddTorus.PeriodicSobolev.val_sub, ← map_sub, hlp]
  rw [heq, norm_periodicSobolev_zero_eq_toL2, UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact norm_torusL2Equiv_le_of_bound ((hf.sub hg).memLp 2) hM hb

private theorem norm_toSob0_le {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff 0 f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ unitCube d, |f x| ≤ M) :
    ‖toSob0 hf‖ ≤ M := by
  rw [norm_periodicSobolev_zero_eq_toL2, UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact norm_torusL2Equiv_le_of_bound (hf.memLp 2) hM hb

/-- Transparent compact inverse resolvent `[σ(I + Δ^{2k})]⁻¹ : L² →L[ℝ] H^{2k}` (`k ≥ 1`). -/
@[expose] def regResolventCLM (d k : ℕ) (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    UnitAddTorus.PeriodicSobolev d 1 0 →L[ℝ] UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
  (UnitAddTorus.PeriodicSobolev.toLower (d := d) (L := 1) (by omega : 2 * k ≤ 0 + 4 * k)).comp
    ((regEllipticCLE d 0 k hk hσ).symm : _ →L[ℝ] _)

theorem regResolventCLM_apply (d k : ℕ) (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (f : UnitAddTorus.PeriodicSobolev d 1 0) :
    regResolventCLM d k hk hσ f =
      ((regEllipticCLE d 0 k hk hσ).symm f).toLower (by omega : 2 * k ≤ 0 + 4 * k) := rfl

theorem isCompactOperator_regResolventCLM (d k : ℕ) (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    IsCompactOperator (regResolventCLM d k hk hσ) :=
  (UnitAddTorus.PeriodicSobolev.isCompactOperator_toLower (d := d) (L := 1)
    (by omega : 2 * k < 0 + 4 * k)).comp_clm _

/-- Truncated fixed-point operator `TEps` on `H^{2k}(𝕋^d) × H^{2k}(𝕋^d)`. -/
@[expose] def TEps {d k : ℕ} (hk : d + 4 < 4 * k) (P : LogQuadraticProblem d)
    {σ q : ℝ} {β : ℝ → ℝ} (hσ : 0 < σ) (hβ : IsAdmissiblePenalty σ q β) {ε : ℝ} (hε : 0 < ε)
    (w : UnitAddTorus.PeriodicSobolev d 1 (2 * k) ×
      UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    UnitAddTorus.PeriodicSobolev d 1 (2 * k) × UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
  let m := fourierEval w.1
  let u := fourierEval w.2
  have hm2 : IsPeriodicContDiff 2 m :=
    fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.1
  have hu2 : IsPeriodicContDiff 2 u :=
    fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.2
  have h1 := isPer_zero_rhs1Eps P hβ hε hm2 hu2
  have h2 := isPer_zero_rhs2Eps P (ε := ε) hm2 hu2
  let S := regResolventCLM d k (by omega) hσ
  (S (toSob0 h1), S (toSob0 h2))

private theorem grad_fourierEval_sub {d k : ℕ} (hk : d + 4 < 4 * k)
    (a b : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) (x : Euc d) :
    ∇ (fourierEval (a - b)) x = ∇ (fourierEval a) x - ∇ (fourierEval b) x := by
  have ha_cd := fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega) a
  have hb_cd := fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega) b
  have heq_f : fourierEval (a - b) = fun y ↦ fourierEval a y - fourierEval b y :=
    funext (fourierEval_sub (by omega) (by omega) a b)
  rw [heq_f]
  change (InnerProductSpace.toDual ℝ (Euc d)).symm
      (fderiv ℝ (fourierEval a - fourierEval b) x) = _
  rw [fderiv_sub (ha_cd.1.differentiable (by simp) x)
    (hb_cd.1.differentiable (by simp) x), map_sub]
  rfl

private theorem laplacian_fourierEval_sub {d k : ℕ} (hk : d + 4 < 4 * k)
    (a b : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) (x : Euc d) :
    Δ (fourierEval (a - b)) x = Δ (fourierEval a) x - Δ (fourierEval b) x := by
  rw [laplacian_fourierEval (d := d) (m := 2 * k) (r := 0) (by omega) (by omega) (a - b),
    laplacian_fourierEval (d := d) (m := 2 * k) (r := 0) (by omega) (by omega) a,
    laplacian_fourierEval (d := d) (m := 2 * k) (r := 0) (by omega) (by omega) b,
    map_sub, map_sub]
  exact fourierEval_sub (by omega : 0 < 2 * k - 2) (by omega : d < 2 * (2 * k - 2)) _ _ x

theorem continuous_TEps {d k : ℕ} (hk : d + 4 < 4 * k)
    (P : LogQuadraticProblem d) {σ q : ℝ} {β : ℝ → ℝ} (hσ : 0 < σ)
    (hβ : IsAdmissiblePenalty σ q β) {ε : ℝ} (hε : 0 < ε) :
    Continuous (TEps hk P hσ hβ hε) := by
  rw [Metric.continuous_iff]
  intro w₀ η_out hη_out
  obtain ⟨Ce, hCe_pos, hCe⟩ := exists_fourierEval_C2_bounds hk
  obtain ⟨Ma, hMa0, hMa⟩ := (isPer_coe 0 P.ha).bounded
  obtain ⟨Mgrad_a, hMgrad_a0, hMgrad_a⟩ := (isPer_coe 0 (isPer_top_gradient P.ha)).bounded
  obtain ⟨Mb, hMb0, hMb⟩ := (isPer_coe 0 P.hb).bounded
  obtain ⟨Mdb, hMdb0, hMdb⟩ := (isPer_coe 0 (isPer_top_spatialDiv P.hb)).bounded
  let S := regResolventCLM d k (by omega) hσ
  let Cs : ℝ := ‖S‖ + 1
  have hCs_pos : 0 < Cs := by positivity
  let Rw : ℝ := ‖w₀‖ + 1
  have hRw_pos : 0 < Rw := by positivity
  let Bw : ℝ := Ce * Rw
  have hBw_pos : 0 < Bw := mul_pos hCe_pos hRw_pos
  let K : Set ℝ := Icc (-Bw) Bw
  have hK : IsCompact K := isCompact_Icc
  let φ₁ : ℝ → ℝ := fun s ↦ β (posFloor ε s) + Real.log (posFloor ε s)
  let φ₂ : ℝ → ℝ := fun s ↦ posFloor ε s
  let φ₃ : ℝ → ℝ := fun s ↦ deriv (posFloor ε) s
  have hφ₁_cont : Continuous φ₁ :=
    (hβ.1.continuousOn.comp_continuous contDiff_posFloor.continuous
      fun s ↦ hε.trans_le (posFloor_ge hε s)).add
      (Real.continuousOn_log.comp_continuous contDiff_posFloor.continuous
        fun s ↦ (hε.trans_le (posFloor_ge hε s)).ne')
  have hφ₂_cont : Continuous φ₂ := contDiff_posFloor.continuous
  have hφ₃_cont : Continuous φ₃ := contDiff_posFloor.continuous_deriv (by simp)
  obtain ⟨Mφ₁, _⟩ := hK.exists_bound_of_continuousOn hφ₁_cont.continuousOn
  obtain ⟨Mφ₂, hMφ₂⟩ := hK.exists_bound_of_continuousOn hφ₂_cont.continuousOn
  obtain ⟨Mφ₃, hMφ₃⟩ := hK.exists_bound_of_continuousOn hφ₃_cont.continuousOn
  let Mφ : ℝ := max (|Mφ₁|) (max (|Mφ₂|) (|Mφ₃|)) + 1
  have hMφ_pos : 0 < Mφ := by positivity
  have hφ₂_bd : ∀ s ∈ K, |φ₂ s| ≤ Mφ := fun s hs ↦
    (hMφ₂ s hs).trans ((le_abs_self _).trans ((le_max_left _ _ |>.trans (le_max_right _ _)).trans
      (by linarith)))
  have hφ₃_bd : ∀ s ∈ K, |φ₃ s| ≤ Mφ := fun s hs ↦
    (hMφ₃ s hs).trans ((le_abs_self _).trans ((le_max_right _ _ |>.trans (le_max_right _ _)).trans
      (by linarith)))
  let tol : ℝ := η_out / (2 * Cs)
  have htol_pos : 0 < tol := by positivity
  let uc_tol : ℝ := tol / (4 * (Bw ^ 2 + Bw + 1))
  have huc_tol : 0 < uc_tol := by positivity
  have huc₁ := hK.uniformContinuousOn_of_continuous hφ₁_cont.continuousOn
  have huc₂ := hK.uniformContinuousOn_of_continuous hφ₂_cont.continuousOn
  have huc₃ := hK.uniformContinuousOn_of_continuous hφ₃_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc₁ huc₂ huc₃
  obtain ⟨δ₁, hδ₁_pos, huc₁⟩ := huc₁ uc_tol huc_tol
  obtain ⟨δ₂, hδ₂_pos, huc₂⟩ := huc₂ uc_tol huc_tol
  obtain ⟨δ₃, hδ₃_pos, huc₃⟩ := huc₃ uc_tol huc_tol
  let K_lin : ℝ := Ce * (2 + 2 * Mgrad_a + 2 * Ma + Mb + Mdb + 2 * Bw + 2 * Mφ * Bw + 2 * Mφ + 1)
  have hK_lin_pos : 0 < K_lin := by positivity
  let δ_in : ℝ := min 1 (min (min δ₁ (min δ₂ δ₃) / (Ce + 1)) (tol / (2 * K_lin)))
  have hδ_in_pos : 0 < δ_in := by positivity
  refine ⟨δ_in, hδ_in_pos, fun {w} hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  have hw1 : ‖w - w₀‖ ≤ 1 := hw.le.trans (min_le_left _ _)
  have hnw : ‖w‖ ≤ Rw := calc ‖w‖ = ‖(w - w₀) + w₀‖ := by congr 1; abel
    _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
    _ ≤ 1 + ‖w₀‖ := by linarith [hw1]
    _ = Rw := by ring
  have hm_bd : ‖w.1‖ ≤ Rw := (le_max_left _ _).trans (hnw : max ‖w.1‖ ‖w.2‖ ≤ Rw)
  have hu_bd : ‖w.2‖ ≤ Rw := (le_max_right _ _).trans (hnw : max ‖w.1‖ ‖w.2‖ ≤ Rw)
  have hm₀_bd : ‖w₀.1‖ ≤ Rw := by have : ‖w₀.1‖ ≤ ‖w₀‖ := le_max_left _ _; linarith
  have hu₀_bd : ‖w₀.2‖ ≤ Rw := by have : ‖w₀.2‖ ≤ ‖w₀‖ := le_max_right _ _; linarith
  have hdm : ‖w.1 - w₀.1‖ ≤ ‖w - w₀‖ := le_max_left _ _
  have hdu : ‖w.2 - w₀.2‖ ≤ ‖w - w₀‖ := le_max_right _ _
  have hlin1 : ‖w.1 - w₀.1‖ < min δ₁ (min δ₂ δ₃) / (Ce + 1) :=
    hdm.trans_lt (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hlin2 : ‖w - w₀‖ < tol / (2 * K_lin) :=
    hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpt_bd : ∀ x : Euc d,
      |rhs1Eps P β ε (fourierEval w.1) (fourierEval w.2) x -
          rhs1Eps P β ε (fourierEval w₀.1) (fourierEval w₀.2) x| ≤ tol ∧
      |rhs2Eps P ε (fourierEval w.1) (fourierEval w.2) x -
          rhs2Eps P ε (fourierEval w₀.1) (fourierEval w₀.2) x| ≤ tol := by
    intro x
    set m := fourierEval w.1; set u := fourierEval w.2
    set m₀ := fourierEval w₀.1; set u₀ := fourierEval w₀.2
    obtain ⟨hm_x, hgrad_m_x, _, _⟩ := hCe w.1 x x
    obtain ⟨_, hgrad_u_x, _, hΔu_x⟩ := hCe w.2 x x
    obtain ⟨hm₀_x, hgrad_m₀_x, _, _⟩ := hCe w₀.1 x x
    obtain ⟨_, hgrad_u₀_x, _, _⟩ := hCe w₀.2 x x
    obtain ⟨hdm_x, hgrad_dm_x, _, hΔdm_x⟩ := hCe (w.1 - w₀.1) x x
    obtain ⟨hdu_x, hgrad_du_x, _, hΔdu_x⟩ := hCe (w.2 - w₀.2) x x
    have hm_K : m x ∈ K := abs_le.mp (hm_x.trans (mul_le_mul_of_nonneg_left hm_bd hCe_pos.le))
    have hm₀_K : m₀ x ∈ K :=
      abs_le.mp (hm₀_x.trans (mul_le_mul_of_nonneg_left hm₀_bd hCe_pos.le))
    have hdist_m : dist (m x) (m₀ x) < min δ₁ (min δ₂ δ₃) := by
      rw [Real.dist_eq, ← fourierEval_sub (by omega) (by omega) w.1 w₀.1 x]
      calc |fourierEval (w.1 - w₀.1) x| ≤ Ce * ‖w.1 - w₀.1‖ := hdm_x
        _ < (Ce + 1) * (min δ₁ (min δ₂ δ₃) / (Ce + 1)) := by
            have : Ce * ‖w.1 - w₀.1‖ ≤ (Ce + 1) * ‖w.1 - w₀.1‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            exact this.trans_lt (mul_lt_mul_of_pos_left hlin1 (by positivity))
        _ = min δ₁ (min δ₂ δ₃) := by field_simp
    have hφ₁_d : |φ₁ (m x) - φ₁ (m₀ x)| < uc_tol :=
      huc₁ (m x) hm_K (m₀ x) hm₀_K (hdist_m.trans_le (min_le_left _ _))
    have hφ₂_d : |φ₂ (m x) - φ₂ (m₀ x)| < uc_tol :=
      huc₂ (m x) hm_K (m₀ x) hm₀_K
        (hdist_m.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hφ₃_d : |φ₃ (m x) - φ₃ (m₀ x)| < uc_tol :=
      huc₃ (m x) hm_K (m₀ x) hm₀_K
        (hdist_m.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hm_d : |m x - m₀ x| ≤ Ce * ‖w - w₀‖ := by
      rw [← fourierEval_sub (by omega) (by omega) w.1 w₀.1 x]
      exact hdm_x.trans (mul_le_mul_of_nonneg_left hdm hCe_pos.le)
    have hu_d : |u x - u₀ x| ≤ Ce * ‖w - w₀‖ := by
      rw [← fourierEval_sub (by omega) (by omega) w.2 w₀.2 x]
      exact hdu_x.trans (mul_le_mul_of_nonneg_left hdu hCe_pos.le)
    have hgrad_m_d : ‖∇ m x - ∇ m₀ x‖ ≤ Ce * ‖w - w₀‖ := by
      rw [← grad_fourierEval_sub hk w.1 w₀.1 x]
      exact hgrad_dm_x.trans (mul_le_mul_of_nonneg_left hdm hCe_pos.le)
    have hgrad_u_d : ‖∇ u x - ∇ u₀ x‖ ≤ Ce * ‖w - w₀‖ := by
      rw [← grad_fourierEval_sub hk w.2 w₀.2 x]
      exact hgrad_du_x.trans (mul_le_mul_of_nonneg_left hdu hCe_pos.le)
    have hΔm_d : |Δ m x - Δ m₀ x| ≤ Ce * ‖w - w₀‖ := by
      rw [← laplacian_fourierEval_sub hk w.1 w₀.1 x]
      exact hΔdm_x.trans (mul_le_mul_of_nonneg_left hdm hCe_pos.le)
    have hΔu_d : |Δ u x - Δ u₀ x| ≤ Ce * ‖w - w₀‖ := by
      rw [← laplacian_fourierEval_sub hk w.2 w₀.2 x]
      exact hΔdu_x.trans (mul_le_mul_of_nonneg_left hdu hCe_pos.le)
    have hgrad_m_B : ‖∇ m x‖ ≤ Bw := hgrad_m_x.trans (mul_le_mul_of_nonneg_left hm_bd hCe_pos.le)
    have hgrad_u_B : ‖∇ u x‖ ≤ Bw := hgrad_u_x.trans (mul_le_mul_of_nonneg_left hu_bd hCe_pos.le)
    have hgrad_m₀_B : ‖∇ m₀ x‖ ≤ Bw :=
      hgrad_m₀_x.trans (mul_le_mul_of_nonneg_left hm₀_bd hCe_pos.le)
    have hΔu_B : |Δ u x| ≤ Bw := hΔu_x.trans (mul_le_mul_of_nonneg_left hu_bd hCe_pos.le)
    have hm2_cd := fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega) w.1
    have hu2_cd := fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega) w.2
    have hm₀2_cd := fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega) w₀.1
    have hu₀2_cd := fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega) w₀.2
    have hgrad_u_df := (isPer_one_grad_fourierEval hk w.2).1.differentiable one_ne_zero
    have hgrad_u₀_df := (isPer_one_grad_fourierEval hk w₀.2).1.differentiable one_ne_zero
    have hgrad_m_df := (isPer_one_grad_fourierEval hk w.1).1.differentiable one_ne_zero
    have hgrad_m₀_df := (isPer_one_grad_fourierEval hk w₀.1).1.differentiable one_ne_zero
    have ha_df := P.ha.1.differentiable (by simp)
    have hb_df := P.hb.1.differentiable (by simp)
    have hm_df := hm2_cd.1.differentiable (by simp)
    have hm₀_df := hm₀2_cd.1.differentiable (by simp)
    have hfl_df : Differentiable ℝ (posFloor ε) := contDiff_posFloor.differentiable (by simp)
    have ha_x : |P.a x| ≤ Ma := by simpa [Real.norm_eq_abs] using hMa x
    have hgrad_a_x : ‖∇ P.a x‖ ≤ Mgrad_a := hMgrad_a x
    have hb_x : ‖P.b x‖ ≤ Mb := hMb x
    have hdb_x : |spatialDiv P.b x| ≤ Mdb := by simpa [Real.norm_eq_abs] using hMdb x
    have hgrad_u₀_B : ‖∇ u₀ x‖ ≤ Bw :=
      hgrad_u₀_x.trans (mul_le_mul_of_nonneg_left hu₀_bd hCe_pos.le)
    have hr1 : |rhs1Eps P β ε m u x - rhs1Eps P β ε m₀ u₀ x| ≤ tol := by
      dsimp only [rhs1Eps, rhs1Log]
      rw [spatialDiv_smul_eq ha_df hgrad_u_df x, spatialDiv_smul_eq ha_df hgrad_u₀_df x,
        spatialDiv_gradient_eq_laplacian hu2_cd.1 x,
        spatialDiv_gradient_eq_laplacian hu₀2_cd.1 x]
      change |((u x - (⟪∇ P.a x, ∇ u x⟫_ℝ + P.a x * Δ u x) + ⟪P.b x, ∇ u x⟫_ℝ +
          ‖∇ u x‖ ^ 2 / 2 + P.V x - β (posFloor ε (m x)) - Real.log (posFloor ε (m x))) -
          (u₀ x - (⟪∇ P.a x, ∇ u₀ x⟫_ℝ + P.a x * Δ u₀ x) + ⟪P.b x, ∇ u₀ x⟫_ℝ +
          ‖∇ u₀ x‖ ^ 2 / 2 + P.V x - β (posFloor ε (m₀ x)) - Real.log (posFloor ε (m₀ x))))| ≤ tol
      have hre : ((u x - (⟪∇ P.a x, ∇ u x⟫_ℝ + P.a x * Δ u x) + ⟪P.b x, ∇ u x⟫_ℝ +
            ‖∇ u x‖ ^ 2 / 2 + P.V x - β (posFloor ε (m x)) - Real.log (posFloor ε (m x))) -
            (u₀ x - (⟪∇ P.a x, ∇ u₀ x⟫_ℝ + P.a x * Δ u₀ x) + ⟪P.b x, ∇ u₀ x⟫_ℝ +
            ‖∇ u₀ x‖ ^ 2 / 2 + P.V x - β (posFloor ε (m₀ x)) - Real.log (posFloor ε (m₀ x)))) =
          (u x - u₀ x) - ⟪∇ P.a x, ∇ u x - ∇ u₀ x⟫_ℝ - P.a x * (Δ u x - Δ u₀ x) +
            ⟪P.b x, ∇ u x - ∇ u₀ x⟫_ℝ + (‖∇ u x‖ ^ 2 - ‖∇ u₀ x‖ ^ 2) / 2 -
            (φ₁ (m x) - φ₁ (m₀ x)) := by
        simp only [inner_sub_right, φ₁]; ring
      rw [hre]
      have t_grad_a : |⟪∇ P.a x, ∇ u x - ∇ u₀ x⟫_ℝ| ≤ Mgrad_a * (Ce * ‖w - w₀‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hgrad_a_x hgrad_u_d (norm_nonneg _) hMgrad_a0)
      have t_a : |P.a x * (Δ u x - Δ u₀ x)| ≤ Ma * (Ce * ‖w - w₀‖) := by
        rw [abs_mul]; exact mul_le_mul ha_x hΔu_d (abs_nonneg _) hMa0
      have t_b : |⟪P.b x, ∇ u x - ∇ u₀ x⟫_ℝ| ≤ Mb * (Ce * ‖w - w₀‖) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hb_x hgrad_u_d (norm_nonneg _) hMb0)
      have t_q : |(‖∇ u x‖ ^ 2 - ‖∇ u₀ x‖ ^ 2) / 2| ≤ Bw * (Ce * ‖w - w₀‖) := by
        have hid : (‖∇ u x‖ ^ 2 - ‖∇ u₀ x‖ ^ 2) / 2 =
            (‖∇ u x‖ - ‖∇ u₀ x‖) * ((‖∇ u x‖ + ‖∇ u₀ x‖) / 2) := by ring
        have hpos : 0 ≤ (‖∇ u x‖ + ‖∇ u₀ x‖) / 2 := by positivity
        rw [hid, abs_mul, abs_of_nonneg hpos, mul_comm Bw]
        exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans hgrad_u_d)
          (by linarith only [hgrad_u_B, hgrad_u₀_B]) hpos
          (mul_nonneg hCe_pos.le (norm_nonneg _))
      have htri :
          |(u x - u₀ x) - ⟪∇ P.a x, ∇ u x - ∇ u₀ x⟫_ℝ - P.a x * (Δ u x - Δ u₀ x) +
              ⟪P.b x, ∇ u x - ∇ u₀ x⟫_ℝ + (‖∇ u x‖ ^ 2 - ‖∇ u₀ x‖ ^ 2) / 2 -
              (φ₁ (m x) - φ₁ (m₀ x))| ≤
            |u x - u₀ x| + |⟪∇ P.a x, ∇ u x - ∇ u₀ x⟫_ℝ| + |P.a x * (Δ u x - Δ u₀ x)| +
              |⟪P.b x, ∇ u x - ∇ u₀ x⟫_ℝ| + |(‖∇ u x‖ ^ 2 - ‖∇ u₀ x‖ ^ 2) / 2| +
              |φ₁ (m x) - φ₁ (m₀ x)| := by
        have h5 := abs_sub ((u x - u₀ x) - ⟪∇ P.a x, ∇ u x - ∇ u₀ x⟫_ℝ -
          P.a x * (Δ u x - Δ u₀ x) + ⟪P.b x, ∇ u x - ∇ u₀ x⟫_ℝ +
          (‖∇ u x‖ ^ 2 - ‖∇ u₀ x‖ ^ 2) / 2) (φ₁ (m x) - φ₁ (m₀ x))
        have h4 := abs_add_le ((u x - u₀ x) - ⟪∇ P.a x, ∇ u x - ∇ u₀ x⟫_ℝ -
          P.a x * (Δ u x - Δ u₀ x) + ⟪P.b x, ∇ u x - ∇ u₀ x⟫_ℝ)
          ((‖∇ u x‖ ^ 2 - ‖∇ u₀ x‖ ^ 2) / 2)
        have h3 := abs_add_le ((u x - u₀ x) - ⟪∇ P.a x, ∇ u x - ∇ u₀ x⟫_ℝ -
          P.a x * (Δ u x - Δ u₀ x)) ⟪P.b x, ∇ u x - ∇ u₀ x⟫_ℝ
        have h2 := abs_sub ((u x - u₀ x) - ⟪∇ P.a x, ∇ u x - ∇ u₀ x⟫_ℝ)
          (P.a x * (Δ u x - Δ u₀ x))
        have h1 := abs_sub (u x - u₀ x) ⟪∇ P.a x, ∇ u x - ∇ u₀ x⟫_ℝ
        linarith only [h1, h2, h3, h4, h5]
      have hlin_bd : K_lin * ‖w - w₀‖ ≤ tol / 2 := by
        calc K_lin * ‖w - w₀‖ ≤ K_lin * (tol / (2 * K_lin)) :=
              mul_le_mul_of_nonneg_left hlin2.le hK_lin_pos.le
          _ = tol / 2 := by field_simp
      have hsum_lin :
          Ce * ‖w - w₀‖ + Mgrad_a * (Ce * ‖w - w₀‖) + Ma * (Ce * ‖w - w₀‖) +
            Mb * (Ce * ‖w - w₀‖) + Bw * (Ce * ‖w - w₀‖) ≤ K_lin * ‖w - w₀‖ := by
        have hce_nn : 0 ≤ Ce * ‖w - w₀‖ := mul_nonneg hCe_pos.le (norm_nonneg _)
        have hMφBw : 0 ≤ Mφ * Bw := mul_nonneg hMφ_pos.le hBw_pos.le
        have hc_le : 1 + Mgrad_a + Ma + Mb + Bw ≤
            2 + 2 * Mgrad_a + 2 * Ma + Mb + Mdb + 2 * Bw + 2 * Mφ * Bw + 2 * Mφ + 1 :=
          by linarith only [hMgrad_a0, hMa0, hMdb0, hBw_pos, hMφ_pos, hMφBw]
        calc Ce * ‖w - w₀‖ + Mgrad_a * (Ce * ‖w - w₀‖) + Ma * (Ce * ‖w - w₀‖) +
              Mb * (Ce * ‖w - w₀‖) + Bw * (Ce * ‖w - w₀‖)
            = (1 + Mgrad_a + Ma + Mb + Bw) * (Ce * ‖w - w₀‖) := by ring
          _ ≤ (2 + 2 * Mgrad_a + 2 * Ma + Mb + Mdb + 2 * Bw + 2 * Mφ * Bw + 2 * Mφ + 1) *
              (Ce * ‖w - w₀‖) := mul_le_mul_of_nonneg_right hc_le hce_nn
          _ = K_lin * ‖w - w₀‖ := by dsimp only [K_lin]; ring
      have huc1_bd : uc_tol ≤ tol / 2 := by
        dsimp only [uc_tol]
        have hden : (2 : ℝ) ≤ 4 * (Bw ^ 2 + Bw + 1) := by nlinarith only [sq_nonneg Bw, hBw_pos]
        exact div_le_div_of_nonneg_left htol_pos.le (by positivity) hden
      linarith only [htri, hu_d, t_grad_a, t_a, t_b, t_q, hφ₁_d, hsum_lin, hlin_bd, huc1_bd]
    have hr2 : |rhs2Eps P ε m u x - rhs2Eps P ε m₀ u₀ x| ≤ tol := by
      dsimp only [rhs2Eps]
      rw [spatialDiv_smul_eq ha_df hgrad_m_df x, spatialDiv_smul_eq ha_df hgrad_m₀_df x,
        spatialDiv_gradient_eq_laplacian hm2_cd.1 x,
        spatialDiv_gradient_eq_laplacian hm₀2_cd.1 x,
        spatialDiv_smul_eq hm_df hb_df x, spatialDiv_smul_eq hm₀_df hb_df x,
        spatialDiv_comp_smul_grad hfl_df hm_df hu2_cd.1 hgrad_u_df x,
        spatialDiv_comp_smul_grad hfl_df hm₀_df hu₀2_cd.1 hgrad_u₀_df x]
      change |((1 - m x + (⟪∇ P.a x, ∇ m x⟫_ℝ + P.a x * Δ m x) +
          (⟪∇ m x, P.b x⟫_ℝ + m x * spatialDiv P.b x) +
          (φ₃ (m x) * ⟪∇ m x, ∇ u x⟫_ℝ + φ₂ (m x) * Δ u x)) -
          (1 - m₀ x + (⟪∇ P.a x, ∇ m₀ x⟫_ℝ + P.a x * Δ m₀ x) +
          (⟪∇ m₀ x, P.b x⟫_ℝ + m₀ x * spatialDiv P.b x) +
          (φ₃ (m₀ x) * ⟪∇ m₀ x, ∇ u₀ x⟫_ℝ + φ₂ (m₀ x) * Δ u₀ x)))| ≤ tol
      have hre : ((1 - m x + (⟪∇ P.a x, ∇ m x⟫_ℝ + P.a x * Δ m x) +
            (⟪∇ m x, P.b x⟫_ℝ + m x * spatialDiv P.b x) +
            (φ₃ (m x) * ⟪∇ m x, ∇ u x⟫_ℝ + φ₂ (m x) * Δ u x)) -
            (1 - m₀ x + (⟪∇ P.a x, ∇ m₀ x⟫_ℝ + P.a x * Δ m₀ x) +
            (⟪∇ m₀ x, P.b x⟫_ℝ + m₀ x * spatialDiv P.b x) +
            (φ₃ (m₀ x) * ⟪∇ m₀ x, ∇ u₀ x⟫_ℝ + φ₂ (m₀ x) * Δ u₀ x))) =
          -(m x - m₀ x) + ⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ + P.a x * (Δ m x - Δ m₀ x) +
            ⟪∇ m x - ∇ m₀ x, P.b x⟫_ℝ + (m x - m₀ x) * spatialDiv P.b x +
            ((φ₃ (m x) - φ₃ (m₀ x)) * ⟪∇ m x, ∇ u x⟫_ℝ +
              φ₃ (m₀ x) * (⟪∇ m x - ∇ m₀ x, ∇ u x⟫_ℝ + ⟪∇ m₀ x, ∇ u x - ∇ u₀ x⟫_ℝ)) +
            ((φ₂ (m x) - φ₂ (m₀ x)) * Δ u x + φ₂ (m₀ x) * (Δ u x - Δ u₀ x)) := by
        simp only [inner_sub_right, inner_sub_left]; ring
      rw [hre]
      have t_grad_a : |⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ| ≤ Mgrad_a * (Ce * ‖w - w₀‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hgrad_a_x hgrad_m_d (norm_nonneg _) hMgrad_a0)
      have t_a : |P.a x * (Δ m x - Δ m₀ x)| ≤ Ma * (Ce * ‖w - w₀‖) := by
        rw [abs_mul]; exact mul_le_mul ha_x hΔm_d (abs_nonneg _) hMa0
      have t_b : |⟪∇ m x - ∇ m₀ x, P.b x⟫_ℝ| ≤ Mb * (Ce * ‖w - w₀‖) :=
        (abs_real_inner_le_norm _ _).trans
          (by rw [mul_comm]; exact mul_le_mul hb_x hgrad_m_d (norm_nonneg _) hMb0)
      have t_db : |(m x - m₀ x) * spatialDiv P.b x| ≤ Mdb * (Ce * ‖w - w₀‖) := by
        rw [abs_mul, mul_comm]; exact mul_le_mul hdb_x hm_d (abs_nonneg _) hMdb0
      have t_φ3a : |(φ₃ (m x) - φ₃ (m₀ x)) * ⟪∇ m x, ∇ u x⟫_ℝ| ≤ uc_tol * Bw ^ 2 := by
        rw [abs_mul]
        have hin : |⟪∇ m x, ∇ u x⟫_ℝ| ≤ Bw ^ 2 :=
          (abs_real_inner_le_norm _ _).trans
            (by rw [sq]; exact mul_le_mul hgrad_m_B hgrad_u_B (norm_nonneg _) hBw_pos.le)
        exact mul_le_mul hφ₃_d.le hin (abs_nonneg _) huc_tol.le
      have t_φ3b :
          |φ₃ (m₀ x) * (⟪∇ m x - ∇ m₀ x, ∇ u x⟫_ℝ + ⟪∇ m₀ x, ∇ u x - ∇ u₀ x⟫_ℝ)| ≤
            Mφ * (2 * Bw * (Ce * ‖w - w₀‖)) := by
        rw [abs_mul]
        have h1 : |⟪∇ m x - ∇ m₀ x, ∇ u x⟫_ℝ| ≤ Bw * (Ce * ‖w - w₀‖) :=
          (abs_real_inner_le_norm _ _).trans
            (by rw [mul_comm]; exact mul_le_mul hgrad_u_B hgrad_m_d (norm_nonneg _) hBw_pos.le)
        have h2 : |⟪∇ m₀ x, ∇ u x - ∇ u₀ x⟫_ℝ| ≤ Bw * (Ce * ‖w - w₀‖) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hgrad_m₀_B hgrad_u_d (norm_nonneg _) hBw_pos.le)
        exact mul_le_mul (hφ₃_bd _ hm₀_K) ((abs_add_le _ _).trans (by linarith only [h1, h2]))
          (abs_nonneg _) hMφ_pos.le
      have t_φ2a : |(φ₂ (m x) - φ₂ (m₀ x)) * Δ u x| ≤ uc_tol * Bw := by
        rw [abs_mul]; exact mul_le_mul hφ₂_d.le hΔu_B (abs_nonneg _) huc_tol.le
      have t_φ2b : |φ₂ (m₀ x) * (Δ u x - Δ u₀ x)| ≤ Mφ * (Ce * ‖w - w₀‖) := by
        rw [abs_mul]; exact mul_le_mul (hφ₂_bd _ hm₀_K) hΔu_d (abs_nonneg _) hMφ_pos.le
      have hlin_bd : K_lin * ‖w - w₀‖ ≤ tol / 2 := by
        calc K_lin * ‖w - w₀‖ ≤ K_lin * (tol / (2 * K_lin)) :=
              mul_le_mul_of_nonneg_left hlin2.le hK_lin_pos.le
          _ = tol / 2 := by field_simp
      have hsum_lin :
          |-(m x - m₀ x)| + |⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ| + |P.a x * (Δ m x - Δ m₀ x)| +
            |⟪∇ m x - ∇ m₀ x, P.b x⟫_ℝ| + |(m x - m₀ x) * spatialDiv P.b x| +
            |φ₃ (m₀ x) * (⟪∇ m x - ∇ m₀ x, ∇ u x⟫_ℝ + ⟪∇ m₀ x, ∇ u x - ∇ u₀ x⟫_ℝ)| +
            |φ₂ (m₀ x) * (Δ u x - Δ u₀ x)| ≤ K_lin * ‖w - w₀‖ := by
        have hce_nn : 0 ≤ Ce * ‖w - w₀‖ := mul_nonneg hCe_pos.le (norm_nonneg _)
        have hc_le : 1 + Mgrad_a + Ma + Mb + Mdb + Mφ * (2 * Bw) + Mφ ≤
            2 + 2 * Mgrad_a + 2 * Ma + Mb + Mdb + 2 * Bw + 2 * Mφ * Bw + 2 * Mφ + 1 :=
          by linarith only [hMgrad_a0, hMa0, hBw_pos, hMφ_pos]
        have hsum_ce : Ce * ‖w - w₀‖ + Mgrad_a * (Ce * ‖w - w₀‖) + Ma * (Ce * ‖w - w₀‖) +
            Mb * (Ce * ‖w - w₀‖) + Mdb * (Ce * ‖w - w₀‖) + Mφ * (2 * Bw * (Ce * ‖w - w₀‖)) +
            Mφ * (Ce * ‖w - w₀‖) ≤ K_lin * ‖w - w₀‖ := by
          calc _ = (1 + Mgrad_a + Ma + Mb + Mdb + Mφ * (2 * Bw) + Mφ) * (Ce * ‖w - w₀‖) :=
                by ring
            _ ≤ (2 + 2 * Mgrad_a + 2 * Ma + Mb + Mdb + 2 * Bw + 2 * Mφ * Bw + 2 * Mφ + 1) *
                (Ce * ‖w - w₀‖) := mul_le_mul_of_nonneg_right hc_le hce_nn
            _ = K_lin * ‖w - w₀‖ := by dsimp only [K_lin]; ring
        rw [abs_neg]
        linarith only [hm_d, t_grad_a, t_a, t_b, t_db, t_φ3b, t_φ2b, hsum_ce]
      have huc2_bd : uc_tol * Bw ^ 2 + uc_tol * Bw ≤ tol / 2 := by
        dsimp only [uc_tol]
        have heq : tol / (4 * (Bw ^ 2 + Bw + 1)) * Bw ^ 2 +
            tol / (4 * (Bw ^ 2 + Bw + 1)) * Bw =
            (tol / 4) * ((Bw ^ 2 + Bw) / (Bw ^ 2 + Bw + 1)) := by field_simp
        rw [heq]
        have hfrac : (Bw ^ 2 + Bw) / (Bw ^ 2 + Bw + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only
        have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ tol / 4)
        linarith only [hmul, htol_pos]
      have htri :
          |-(m x - m₀ x) + ⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ + P.a x * (Δ m x - Δ m₀ x) +
              ⟪∇ m x - ∇ m₀ x, P.b x⟫_ℝ + (m x - m₀ x) * spatialDiv P.b x +
              ((φ₃ (m x) - φ₃ (m₀ x)) * ⟪∇ m x, ∇ u x⟫_ℝ +
                φ₃ (m₀ x) * (⟪∇ m x - ∇ m₀ x, ∇ u x⟫_ℝ + ⟪∇ m₀ x, ∇ u x - ∇ u₀ x⟫_ℝ)) +
              ((φ₂ (m x) - φ₂ (m₀ x)) * Δ u x + φ₂ (m₀ x) * (Δ u x - Δ u₀ x))| ≤
            |-(m x - m₀ x)| + |⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ| + |P.a x * (Δ m x - Δ m₀ x)| +
              |⟪∇ m x - ∇ m₀ x, P.b x⟫_ℝ| + |(m x - m₀ x) * spatialDiv P.b x| +
              |(φ₃ (m x) - φ₃ (m₀ x)) * ⟪∇ m x, ∇ u x⟫_ℝ| +
              |φ₃ (m₀ x) * (⟪∇ m x - ∇ m₀ x, ∇ u x⟫_ℝ + ⟪∇ m₀ x, ∇ u x - ∇ u₀ x⟫_ℝ)| +
              |(φ₂ (m x) - φ₂ (m₀ x)) * Δ u x| + |φ₂ (m₀ x) * (Δ u x - Δ u₀ x)| := by
        have h7 := abs_add_le (-(m x - m₀ x) + ⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ +
          P.a x * (Δ m x - Δ m₀ x) + ⟪∇ m x - ∇ m₀ x, P.b x⟫_ℝ +
          (m x - m₀ x) * spatialDiv P.b x +
          ((φ₃ (m x) - φ₃ (m₀ x)) * ⟪∇ m x, ∇ u x⟫_ℝ +
            φ₃ (m₀ x) * (⟪∇ m x - ∇ m₀ x, ∇ u x⟫_ℝ + ⟪∇ m₀ x, ∇ u x - ∇ u₀ x⟫_ℝ)))
          ((φ₂ (m x) - φ₂ (m₀ x)) * Δ u x + φ₂ (m₀ x) * (Δ u x - Δ u₀ x))
        have h6 := abs_add_le ((φ₂ (m x) - φ₂ (m₀ x)) * Δ u x) (φ₂ (m₀ x) * (Δ u x - Δ u₀ x))
        have h5 := abs_add_le (-(m x - m₀ x) + ⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ +
          P.a x * (Δ m x - Δ m₀ x) + ⟪∇ m x - ∇ m₀ x, P.b x⟫_ℝ +
          (m x - m₀ x) * spatialDiv P.b x)
          ((φ₃ (m x) - φ₃ (m₀ x)) * ⟪∇ m x, ∇ u x⟫_ℝ +
            φ₃ (m₀ x) * (⟪∇ m x - ∇ m₀ x, ∇ u x⟫_ℝ + ⟪∇ m₀ x, ∇ u x - ∇ u₀ x⟫_ℝ))
        have h4 := abs_add_le ((φ₃ (m x) - φ₃ (m₀ x)) * ⟪∇ m x, ∇ u x⟫_ℝ)
          (φ₃ (m₀ x) * (⟪∇ m x - ∇ m₀ x, ∇ u x⟫_ℝ + ⟪∇ m₀ x, ∇ u x - ∇ u₀ x⟫_ℝ))
        have h3 := abs_add_le (-(m x - m₀ x) + ⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ +
          P.a x * (Δ m x - Δ m₀ x) + ⟪∇ m x - ∇ m₀ x, P.b x⟫_ℝ)
          ((m x - m₀ x) * spatialDiv P.b x)
        have h2 := abs_add_le (-(m x - m₀ x) + ⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ +
          P.a x * (Δ m x - Δ m₀ x)) ⟪∇ m x - ∇ m₀ x, P.b x⟫_ℝ
        have h1 := abs_add_le (-(m x - m₀ x) + ⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ)
          (P.a x * (Δ m x - Δ m₀ x))
        have h0 := abs_add_le (-(m x - m₀ x)) ⟪∇ P.a x, ∇ m x - ∇ m₀ x⟫_ℝ
        linarith only [h0, h1, h2, h3, h4, h5, h6, h7]
      linarith only [htri, hsum_lin, hlin_bd, t_φ3a, t_φ2a, huc2_bd]
    exact ⟨hr1, hr2⟩
  have hm_norm : ‖(TEps hk P hσ hβ hε w).1 - (TEps hk P hσ hβ hε w₀).1‖ < η_out := by
    dsimp only [TEps]
    rw [← map_sub S]
    have hdiff := norm_toSob0_sub_le
      (isPer_zero_rhs1Eps P hβ hε
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.1)
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.2))
      (isPer_zero_rhs1Eps P hβ hε
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w₀.1)
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w₀.2))
      htol_pos.le fun x _ ↦ (hpt_bd x).1
    calc ‖S (_ - _)‖ ≤ ‖S‖ * ‖_ - _‖ := S.le_opNorm _
      _ ≤ ‖S‖ * tol := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
      _ < Cs * tol := mul_lt_mul_of_pos_right (by linarith) htol_pos
      _ = η_out / 2 := by dsimp only [tol]; field_simp
      _ < η_out := half_lt_self hη_out
  have hu_norm : ‖(TEps hk P hσ hβ hε w).2 - (TEps hk P hσ hβ hε w₀).2‖ < η_out := by
    dsimp only [TEps]
    rw [← map_sub S]
    have hdiff := norm_toSob0_sub_le
      (isPer_zero_rhs2Eps P (ε := ε)
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.1)
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.2))
      (isPer_zero_rhs2Eps P (ε := ε)
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w₀.1)
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w₀.2))
      htol_pos.le fun x _ ↦ (hpt_bd x).2
    calc ‖S (_ - _)‖ ≤ ‖S‖ * ‖_ - _‖ := S.le_opNorm _
      _ ≤ ‖S‖ * tol := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
      _ < Cs * tol := mul_lt_mul_of_pos_right (by linarith) htol_pos
      _ = η_out / 2 := by dsimp only [tol]; field_simp
      _ < η_out := half_lt_self hη_out
  exact max_lt hm_norm hu_norm

theorem compact_image_TEps {d k : ℕ} (hk : d + 4 < 4 * k)
    (P : LogQuadraticProblem d) {σ q : ℝ} {β : ℝ → ℝ} (hσ : 0 < σ)
    (hβ : IsAdmissiblePenalty σ q β) {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    ∃ K : Set (UnitAddTorus.PeriodicSobolev d 1 (2 * k) ×
        UnitAddTorus.PeriodicSobolev d 1 (2 * k)),
      IsCompact K ∧ ∀ w ∈ closedBall 0 (R + 1), TEps hk P hσ hβ hε w ∈ K := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := exists_fourierEval_C2_bounds hk
  obtain ⟨Ma, hMa0, hMa⟩ := (isPer_coe 0 P.ha).bounded
  obtain ⟨Mgrad_a, hMgrad_a0, hMgrad_a⟩ := (isPer_coe 0 (isPer_top_gradient P.ha)).bounded
  obtain ⟨Mb, hMb0, hMb⟩ := (isPer_coe 0 P.hb).bounded
  obtain ⟨Mdb, hMdb0, hMdb⟩ := (isPer_coe 0 (isPer_top_spatialDiv P.hb)).bounded
  obtain ⟨MV, hMV0, hMV⟩ := (isPer_coe 0 P.hV).bounded
  let B := Ce * (R + 1)
  have hB_pos : 0 < B := by positivity
  let J : Set ℝ := Icc (-B) B
  let φ₁ : ℝ → ℝ := fun s ↦ β (posFloor ε s) + Real.log (posFloor ε s)
  let φ₂ : ℝ → ℝ := fun s ↦ posFloor ε s
  let φ₃ : ℝ → ℝ := fun s ↦ deriv (posFloor ε) s
  have hφ₁_cont : Continuous φ₁ :=
    (hβ.1.continuousOn.comp_continuous contDiff_posFloor.continuous
      fun s ↦ hε.trans_le (posFloor_ge hε s)).add
      (Real.continuousOn_log.comp_continuous contDiff_posFloor.continuous
        fun s ↦ (hε.trans_le (posFloor_ge hε s)).ne')
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc : IsCompact J).exists_bound_of_continuousOn
    hφ₁_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc : IsCompact J).exists_bound_of_continuousOn
    contDiff_posFloor.continuous.continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc : IsCompact J).exists_bound_of_continuousOn
    (contDiff_posFloor.continuous_deriv (by simp)).continuousOn
  let MR : ℝ := 1 + B + Mgrad_a * B + Ma * B + Mb * B + B ^ 2 / 2 + MV + |M₁| +
    Mdb * B + |M₃| * B ^ 2 + |M₂| * B + 1
  have hMR_pos : 0 < MR := by positivity
  let S := regResolventCLM d k (by omega) hσ
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := isCompactOperator_regResolventCLM d k (by omega) hσ
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hK₀_nhds
  let c : ℝ := (MR + 1) / (δ / 2)
  have hc_pos : 0 < c := by positivity
  refine ⟨((c • ·) '' K₀) ×ˢ ((c • ·) '' K₀),
    (hK₀_comp.image (continuous_const_smul c)).prod
      (hK₀_comp.image (continuous_const_smul c)), fun w hw ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hw
  have hw1 : ‖w.1‖ ≤ R + 1 := (le_max_left _ _).trans hw
  have hw2 : ‖w.2‖ ≤ R + 1 := (le_max_right _ _).trans hw
  set m := fourierEval w.1; set u := fourierEval w.2
  have hm2_cd := fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega) w.1
  have hu2_cd := fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega) w.2
  have hm_df := hm2_cd.1.differentiable (by simp)
  have hgrad_m_df := (isPer_one_grad_fourierEval hk w.1).1.differentiable one_ne_zero
  have hgrad_u_df := (isPer_one_grad_fourierEval hk w.2).1.differentiable one_ne_zero
  have ha_df := P.ha.1.differentiable (by simp)
  have hb_df := P.hb.1.differentiable (by simp)
  have hfl_df : Differentiable ℝ (posFloor ε) := contDiff_posFloor.differentiable (by simp)
  have hbd_pt : ∀ x : Euc d, |rhs1Eps P β ε m u x| ≤ MR ∧ |rhs2Eps P ε m u x| ≤ MR := by
    intro x
    obtain ⟨hm_x, hgrad_m_x, _, hΔm_x⟩ := hCe w.1 x x
    obtain ⟨hu_x, hgrad_u_x, _, hΔu_x⟩ := hCe w.2 x x
    have hmB : |m x| ≤ B := hm_x.trans (mul_le_mul_of_nonneg_left hw1 hCe_pos.le)
    have huB : |u x| ≤ B := hu_x.trans (mul_le_mul_of_nonneg_left hw2 hCe_pos.le)
    have hgrad_mB : ‖∇ m x‖ ≤ B := hgrad_m_x.trans (mul_le_mul_of_nonneg_left hw1 hCe_pos.le)
    have hgrad_uB : ‖∇ u x‖ ≤ B := hgrad_u_x.trans (mul_le_mul_of_nonneg_left hw2 hCe_pos.le)
    have hΔmB : |Δ m x| ≤ B := hΔm_x.trans (mul_le_mul_of_nonneg_left hw1 hCe_pos.le)
    have hΔuB : |Δ u x| ≤ B := hΔu_x.trans (mul_le_mul_of_nonneg_left hw2 hCe_pos.le)
    have hm_J : m x ∈ J := abs_le.mp hmB
    have hφ₁B : |φ₁ (m x)| ≤ |M₁| := (hM₁ _ hm_J).trans (le_abs_self _)
    have hφ₂B : |φ₂ (m x)| ≤ |M₂| := (hM₂ _ hm_J).trans (le_abs_self _)
    have hφ₃B : |φ₃ (m x)| ≤ |M₃| := (hM₃ _ hm_J).trans (le_abs_self _)
    have haB : |P.a x| ≤ Ma := by simpa [Real.norm_eq_abs] using hMa x
    have hgrad_aB : ‖∇ P.a x‖ ≤ Mgrad_a := hMgrad_a x
    have hbB : ‖P.b x‖ ≤ Mb := hMb x
    have hdbB : |spatialDiv P.b x| ≤ Mdb := by simpa [Real.norm_eq_abs] using hMdb x
    have hVB : |P.V x| ≤ MV := by simpa [Real.norm_eq_abs] using hMV x
    have hr1 : |rhs1Eps P β ε m u x| ≤ MR := by
      dsimp only [rhs1Eps, rhs1Log]
      rw [spatialDiv_smul_eq ha_df hgrad_u_df x, spatialDiv_gradient_eq_laplacian hu2_cd.1 x]
      change |u x - (⟪∇ P.a x, ∇ u x⟫_ℝ + P.a x * Δ u x) + ⟪P.b x, ∇ u x⟫_ℝ +
          ‖∇ u x‖ ^ 2 / 2 + P.V x - β (posFloor ε (m x)) - Real.log (posFloor ε (m x))| ≤ MR
      have hre : u x - (⟪∇ P.a x, ∇ u x⟫_ℝ + P.a x * Δ u x) + ⟪P.b x, ∇ u x⟫_ℝ +
            ‖∇ u x‖ ^ 2 / 2 + P.V x - β (posFloor ε (m x)) - Real.log (posFloor ε (m x)) =
          u x - ⟪∇ P.a x, ∇ u x⟫_ℝ - P.a x * Δ u x + ⟪P.b x, ∇ u x⟫_ℝ +
            ‖∇ u x‖ ^ 2 / 2 + P.V x - φ₁ (m x) := by dsimp only [φ₁]; ring
      rw [hre]
      have t1 : |⟪∇ P.a x, ∇ u x⟫_ℝ| ≤ Mgrad_a * B :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hgrad_aB hgrad_uB (norm_nonneg _) hMgrad_a0)
      have t2 : |P.a x * Δ u x| ≤ Ma * B := by
        rw [abs_mul]; exact mul_le_mul haB hΔuB (abs_nonneg _) hMa0
      have t3 : |⟪P.b x, ∇ u x⟫_ℝ| ≤ Mb * B :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hbB hgrad_uB (norm_nonneg _) hMb0)
      have t4 : |‖∇ u x‖ ^ 2 / 2| ≤ B ^ 2 / 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hgrad_uB 2)
          (by norm_num)
      have htri : |u x - ⟪∇ P.a x, ∇ u x⟫_ℝ - P.a x * Δ u x + ⟪P.b x, ∇ u x⟫_ℝ +
            ‖∇ u x‖ ^ 2 / 2 + P.V x - φ₁ (m x)| ≤
          |u x| + |⟪∇ P.a x, ∇ u x⟫_ℝ| + |P.a x * Δ u x| + |⟪P.b x, ∇ u x⟫_ℝ| +
            |‖∇ u x‖ ^ 2 / 2| + |P.V x| + |φ₁ (m x)| := by
        have h6 := abs_sub (u x - ⟪∇ P.a x, ∇ u x⟫_ℝ - P.a x * Δ u x + ⟪P.b x, ∇ u x⟫_ℝ +
          ‖∇ u x‖ ^ 2 / 2 + P.V x) (φ₁ (m x))
        have h5 := abs_add_le (u x - ⟪∇ P.a x, ∇ u x⟫_ℝ - P.a x * Δ u x + ⟪P.b x, ∇ u x⟫_ℝ +
          ‖∇ u x‖ ^ 2 / 2) (P.V x)
        have h4 := abs_add_le (u x - ⟪∇ P.a x, ∇ u x⟫_ℝ - P.a x * Δ u x + ⟪P.b x, ∇ u x⟫_ℝ)
          (‖∇ u x‖ ^ 2 / 2)
        have h3 := abs_add_le (u x - ⟪∇ P.a x, ∇ u x⟫_ℝ - P.a x * Δ u x) ⟪P.b x, ∇ u x⟫_ℝ
        have h2 := abs_sub (u x - ⟪∇ P.a x, ∇ u x⟫_ℝ) (P.a x * Δ u x)
        have h1 := abs_sub (u x) ⟪∇ P.a x, ∇ u x⟫_ℝ
        linarith only [h1, h2, h3, h4, h5, h6]
      have hrem1 : 0 ≤ 1 + Mdb * B + |M₃| * B ^ 2 + |M₂| * B + 1 := by positivity
      dsimp only [MR]
      linarith only [htri, huB, t1, t2, t3, t4, hVB, hφ₁B, hrem1]
    have hr2 : |rhs2Eps P ε m u x| ≤ MR := by
      dsimp only [rhs2Eps]
      rw [spatialDiv_smul_eq ha_df hgrad_m_df x, spatialDiv_gradient_eq_laplacian hm2_cd.1 x,
        spatialDiv_smul_eq hm_df hb_df x,
        spatialDiv_comp_smul_grad hfl_df hm_df hu2_cd.1 hgrad_u_df x]
      change |1 - m x + (⟪∇ P.a x, ∇ m x⟫_ℝ + P.a x * Δ m x) +
          (⟪∇ m x, P.b x⟫_ℝ + m x * spatialDiv P.b x) +
          (φ₃ (m x) * ⟪∇ m x, ∇ u x⟫_ℝ + φ₂ (m x) * Δ u x)| ≤ MR
      have t1 : |⟪∇ P.a x, ∇ m x⟫_ℝ| ≤ Mgrad_a * B :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hgrad_aB hgrad_mB (norm_nonneg _) hMgrad_a0)
      have t2 : |P.a x * Δ m x| ≤ Ma * B := by
        rw [abs_mul]; exact mul_le_mul haB hΔmB (abs_nonneg _) hMa0
      have t3 : |⟪∇ m x, P.b x⟫_ℝ| ≤ Mb * B :=
        (abs_real_inner_le_norm _ _).trans
          (by rw [mul_comm]; exact mul_le_mul hbB hgrad_mB (norm_nonneg _) hMb0)
      have t4 : |m x * spatialDiv P.b x| ≤ Mdb * B := by
        rw [abs_mul, mul_comm]; exact mul_le_mul hdbB hmB (abs_nonneg _) hMdb0
      have t5 : |φ₃ (m x) * ⟪∇ m x, ∇ u x⟫_ℝ| ≤ |M₃| * B ^ 2 := by
        rw [abs_mul]
        have hin : |⟪∇ m x, ∇ u x⟫_ℝ| ≤ B ^ 2 :=
          (abs_real_inner_le_norm _ _).trans
            (by rw [sq]; exact mul_le_mul hgrad_mB hgrad_uB (norm_nonneg _) hB_pos.le)
        exact mul_le_mul hφ₃B hin (abs_nonneg _) (abs_nonneg _)
      have t6 : |φ₂ (m x) * Δ u x| ≤ |M₂| * B := by
        rw [abs_mul]; exact mul_le_mul hφ₂B hΔuB (abs_nonneg _) (abs_nonneg _)
      have htri : |1 - m x + (⟪∇ P.a x, ∇ m x⟫_ℝ + P.a x * Δ m x) +
            (⟪∇ m x, P.b x⟫_ℝ + m x * spatialDiv P.b x) +
            (φ₃ (m x) * ⟪∇ m x, ∇ u x⟫_ℝ + φ₂ (m x) * Δ u x)| ≤
          1 + |m x| + (|⟪∇ P.a x, ∇ m x⟫_ℝ| + |P.a x * Δ m x|) +
            (|⟪∇ m x, P.b x⟫_ℝ| + |m x * spatialDiv P.b x|) +
            (|φ₃ (m x) * ⟪∇ m x, ∇ u x⟫_ℝ| + |φ₂ (m x) * Δ u x|) := by
        have h7 := abs_add_le (1 - m x + (⟪∇ P.a x, ∇ m x⟫_ℝ + P.a x * Δ m x) +
          (⟪∇ m x, P.b x⟫_ℝ + m x * spatialDiv P.b x))
          (φ₃ (m x) * ⟪∇ m x, ∇ u x⟫_ℝ + φ₂ (m x) * Δ u x)
        have h6 := abs_add_le (φ₃ (m x) * ⟪∇ m x, ∇ u x⟫_ℝ) (φ₂ (m x) * Δ u x)
        have h5 := abs_add_le (1 - m x + (⟪∇ P.a x, ∇ m x⟫_ℝ + P.a x * Δ m x))
          (⟪∇ m x, P.b x⟫_ℝ + m x * spatialDiv P.b x)
        have h4 := abs_add_le ⟪∇ m x, P.b x⟫_ℝ (m x * spatialDiv P.b x)
        have h3 := abs_add_le (1 - m x) (⟪∇ P.a x, ∇ m x⟫_ℝ + P.a x * Δ m x)
        have h2 := abs_add_le ⟪∇ P.a x, ∇ m x⟫_ℝ (P.a x * Δ m x)
        have h1 := abs_sub (1 : ℝ) (m x)
        rw [abs_one] at h1
        linarith only [h1, h2, h3, h4, h5, h6, h7]
      have hrem2 : 0 ≤ B ^ 2 / 2 + MV + |M₁| + 1 := by positivity
      dsimp only [MR]
      linarith only [htri, hmB, t1, t2, t3, t4, t5, t6, hrem2]
    exact ⟨hr1, hr2⟩
  have hmap_in : ∀ {y : UnitAddTorus.PeriodicSobolev d 1 0}, ‖y‖ ≤ MR →
      S y ∈ (c • ·) '' K₀ := fun {y} hy ↦ by
    have hnorm_sc : ‖c⁻¹ • y‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      calc c⁻¹ * ‖y‖ ≤ c⁻¹ * MR := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hc_pos.le)
        _ = (δ / 2) * (MR / (MR + 1)) := by dsimp only [c]; field_simp
        _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith))
            (by linarith)
        _ < δ := by linarith
    have hmem : S (c⁻¹ • y) ∈ K₀ := hball (by simpa [mem_ball, dist_zero_right] using hnorm_sc)
    refine ⟨S (c⁻¹ • y), hmem, ?_⟩
    dsimp only
    rw [← S.map_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  dsimp only [TEps]
  refine ⟨hmap_in (norm_toSob0_le _ hMR_pos.le fun x _ ↦ (hbd_pt x).1),
    hmap_in (norm_toSob0_le _ hMR_pos.le fun x _ ↦ (hbd_pt x).2)⟩

@[simp] theorem toSob0_val {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff 0 f) :
    (toSob0 hf).val = torusL2Equiv d ((hf.memLp 2).toLp f) := rfl

theorem rhs1Eps_apply {d : ℕ} (P : LogQuadraticProblem d) (β : ℝ → ℝ) (ε : ℝ)
    (m u : Euc d → ℝ) (x : Euc d) :
    rhs1Eps P β ε m u x = rhs1Log P β (fun y ↦ posFloor ε (m y)) u x := rfl

theorem rhs2Eps_apply {d : ℕ} (P : LogQuadraticProblem d) (ε : ℝ)
    (m u : Euc d → ℝ) (x : Euc d) :
    rhs2Eps P ε m u x = 1 - m x + spatialDiv (fun y ↦ P.a y • ∇ m y) x +
      spatialDiv (fun y ↦ m y • P.b y) x + spatialDiv (fun y ↦ posFloor ε (m y) • ∇ u y) x :=
  rfl

theorem TEps_fst {d k : ℕ} (hk : d + 4 < 4 * k) (P : LogQuadraticProblem d)
    {σ q : ℝ} {β : ℝ → ℝ} (hσ : 0 < σ) (hβ : IsAdmissiblePenalty σ q β) {ε : ℝ} (hε : 0 < ε)
    (w : UnitAddTorus.PeriodicSobolev d 1 (2 * k) ×
      UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    (TEps hk P hσ hβ hε w).1 = regResolventCLM d k (by omega) hσ
      (toSob0 (isPer_zero_rhs1Eps P hβ hε
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.1)
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.2))) := rfl

theorem TEps_snd {d k : ℕ} (hk : d + 4 < 4 * k) (P : LogQuadraticProblem d)
    {σ q : ℝ} {β : ℝ → ℝ} (hσ : 0 < σ) (hβ : IsAdmissiblePenalty σ q β) {ε : ℝ} (hε : 0 < ε)
    (w : UnitAddTorus.PeriodicSobolev d 1 (2 * k) ×
      UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    (TEps hk P hσ hβ hε w).2 = regResolventCLM d k (by omega) hσ
      (toSob0 (isPer_zero_rhs2Eps P (ε := ε)
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.1)
        (fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.2))) := rfl

end TruncatedFixedPointOperator

end Papers.arxiv_2604_00681
