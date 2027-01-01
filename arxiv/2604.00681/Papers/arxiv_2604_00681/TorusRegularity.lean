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

public import Papers.arxiv_2604_00681.AdaptedMollifiers

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Instances.Matrix

/-!
# Periodic `W^{2,p}(𝕋^d)` Calderón–Zygmund Regularity (Remark 2.5 / Section 2.1)

This module lifts periodic `W^{2,p}(𝕋^d)` functions to `TauCeti.Wkp ... 2` on the enlarged cube
`Ω = (-3/2, 3/2)^d` via coordinatewise `wrapUnit` application of
`TorusEmbeddings.hasWeakFDerivOn_wrapUnit`, and proves:

* `wrapUnit_isUnitPeriodic_comp`: periodicity invariance under period wrapping.
* `uniform_pos_min_of_isPeriodicContDiff`: positive compact minimum on `𝕋^d` for strictly positive
  periodic continuous functions.
* `exists_eLpNorm_hessian_le_of_elliptic`: global periodic `W^{2,p}` Calderón–Zygmund Hessian
  estimate (`1 < p < ∞`) for uniformly elliptic operators
  `a(x) Δu + ⟪b(x), ∇u⟫ + c(x) u = f` via `TauCeti.PDE` interior Hessian estimates.
* `exists_eLpNorm_grad_le_of_W2p`, `exists_periodicW2pNorm_le_of_elliptic`,
  `exists_periodicW2pNorm_le_of_laplacian`: global periodic gradient interpolation (via
  `TauCeti.Wkp.lpNorm_gradient_le_of_cutoff`) and full `W^{2,p}` a priori estimates.
* `memPeriodicW2p_of_weak_laplacian`, `memPeriodicW2p_of_div_elliptic_weak`: upgrading `L^p`
  distributional solutions (`Δu = g` or `a(x) Δu = g` in `𝒟'(𝕋^d)`, `1 < p < ∞`) to `MemPeriodicW2p`
  via periodic mollification and `Lp` Cauchy completeness.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_00681

open Filter MeasureTheory Metric Module Set Topology TauCeti
open PaperLib.Analysis.PDE
open TopologicalSpace (Opens)
open scoped ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

/-! ### 1. Wrapping Invariance and Null-Set Transfer -/

section WrappingHelpers

private lemma unitCube_subset_enlargedCube (d : ℕ) :
    unitCube d ⊆ (enlargedCubeOpen d : Set (Euc d)) := by
  rw [coe_enlargedCubeOpen]
  exact subset_closure.trans (closure_unitCube_subset_enlargedCube d)

theorem wrapUnit_isUnitPeriodic_comp {d : ℕ} {F : Type*} {f : Euc d → F}
    (hf : IsUnitPeriodic f) (x : Euc d) : f (wrapUnit x) = f x := by
  let k : Fin d → ℤ := fun i ↦ -⌊x i + 1 / 2⌋
  have hwrap : wrapUnit x = x + intVec k := by
    ext i
    simp only [wrapUnit_apply, wrapCoord, PiLp.add_apply, intVec_apply, k]
    push_cast
    ring
  rw [hwrap]
  exact hf x k

private lemma ae_wrapUnit_enlarged {d : ℕ} {P : Euc d → Prop}
    (hP : ∀ᵐ y ∂torusMeasure d, P y) :
    ∀ᵐ x ∂(volume.restrict (enlargedCubeOpen d : Set (Euc d))), P (wrapUnit x) := by
  classical
  have hzero : (fun y ↦ if P y then (0 : ℝ) else 1) =ᵐ[torusMeasure d] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hP] with y hy
    simp [hy]
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_wrapUnit_of_ae_torusMeasure hzero] with x hx
  by_contra hn
  simp [hn] at hx

private lemma aesm_wrapUnit {d : ℕ} {F : Type*} [NormedAddCommGroup F] {f : Euc d → F}
    (hf : AEStronglyMeasurable f (torusMeasure d)) :
    AEStronglyMeasurable (f ∘ wrapUnit) volume :=
  ⟨hf.mk f ∘ wrapUnit, hf.stronglyMeasurable_mk.comp_measurable measurable_wrapUnit,
    ae_wrapUnit_of_ae_torusMeasure hf.ae_eq_mk⟩

private lemma enlargedCube_mem_bound {d : ℕ} {x : Euc d}
    (hx : x ∈ (enlargedCubeOpen d : Set (Euc d))) (i : Fin d) :
    |x i| ≤ ((2 : ℕ) : ℝ) + 1 / 2 := by
  rw [coe_enlargedCubeOpen, enlargedCube, Set.mem_ofPred_eq] at hx
  have hxi := hx i
  rw [Set.mem_Ioo] at hxi
  norm_num
  exact abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

private lemma eLpNorm_wrapUnit_enlarged_le {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euc d → F} (hf : AEStronglyMeasurable f (torusMeasure d)) :
    eLpNorm (f ∘ wrapUnit) p (volume.restrict (enlargedCubeOpen d : Set (Euc d))) ≤
      ((cubeBoxFinset d 3).card : ℝ≥0∞) * eLpNorm f p (torusMeasure d) := by
  rw [coe_enlargedCubeOpen]
  refine eLpNorm_wrapUnit_le_card_mul (M := 2) hp hf (isOpen_enlargedCube d).measurableSet ?_
  intro x hx i
  rw [← coe_enlargedCubeOpen] at hx
  exact enlargedCube_mem_bound hx i

private lemma memLp_wrapUnit_enlarged {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euc d → F} (hf : MemLp f p (torusMeasure d)) :
    MemLp (f ∘ wrapUnit) p (volume.restrict (enlargedCubeOpen d : Set (Euc d))) :=
  (eLpNorm_wrapUnit_enlarged_le hp hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hf.eLpNorm_lt_top)

private lemma one_le_card_cubeBoxFinset (d M : ℕ) : 1 ≤ (cubeBoxFinset d M).card := by
  rw [Finset.one_le_card]
  refine ⟨0, ?_⟩
  rw [mem_cubeBoxFinset_iff]
  intro i
  simp

theorem uniform_pos_min_of_isPeriodicContDiff {d : ℕ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 0 a) (ha_pos : ∀ x : Euc d, 0 < a x) :
    ∃ c_a : ℝ, 0 < c_a ∧ ∀ x : Euc d, c_a ≤ a x := by
  have hne : (closure (unitCube d)).Nonempty :=
    ⟨0, subset_closure fun i ↦ by norm_num⟩
  obtain ⟨x₀, _, hx₀_min⟩ :=
    (isCompact_closure_unitCube d).exists_isMinOn hne ha.1.continuous.continuousOn
  refine ⟨a x₀, ha_pos x₀, fun x ↦ ?_⟩
  rw [← wrapUnit_isUnitPeriodic_comp ha.2 x]
  refine hx₀_min ?_
  rw [closure_unitCube]
  intro i
  simp only [wrapUnit_apply, wrapCoord, Set.mem_Icc]
  have hfl : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
  have hlt : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨by linarith, by linarith⟩

end WrappingHelpers

/-! ### 2. Hessian Matrix-Operator Bridge and Lifting `W^{2,p}(𝕋^d)` to `TauCeti.Wkp ... 2` -/

section WkpLift

private def singleCLM {d : ℕ} (i : Fin d) : ℝ →L[ℝ] Euc d :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))

private lemma singleCLM_apply {d : ℕ} (i : Fin d) (t : ℝ) :
    singleCLM i t = t • EuclideanSpace.single i (1 : ℝ) := rfl

private def rowVec {d : ℕ} (M : Fin d → Fin d → ℝ) (i : Fin d) : Euc d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (M i)

private def rowVecLM {d : ℕ} (i : Fin d) : (Fin d → Fin d → ℝ) →ₗ[ℝ] Euc d where
  toFun M := rowVec M i
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

private def rowVecCLM {d : ℕ} (i : Fin d) : (Fin d → Fin d → ℝ) →L[ℝ] Euc d :=
  (rowVecLM i).toContinuousLinearMap

private lemma rowVecCLM_apply {d : ℕ} (i : Fin d) (M : Fin d → Fin d → ℝ) :
    rowVecCLM i M = rowVec M i := rfl

private lemma norm_euclideanSingle_one_le {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

private def hessToMatLM (d : ℕ) : (Fin d → Fin d → ℝ) →ₗ[ℝ] (Euc d →L[ℝ] Euc d) where
  toFun M := ∑ i : Fin d, (singleCLM i).comp (innerSL ℝ (rowVec M i))
  map_add' M N := by
    ext v j
    simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, singleCLM_apply,
      innerSL_apply_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : rowVec (M + N) i = rowVec M i + rowVec N i := by ext k; rfl
    rw [hrow, inner_add_left]; ring
  map_smul' c M := by
    ext v j
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, singleCLM_apply,
      innerSL_apply_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : rowVec (c • M) i = c • rowVec M i := by ext k; rfl
    rw [hrow, inner_smul_left, conj_trivial]; ring

private def hessToMatCLM (d : ℕ) : (Fin d → Fin d → ℝ) →L[ℝ] (Euc d →L[ℝ] Euc d) :=
  (hessToMatLM d).toContinuousLinearMap

private lemma hessToMatCLM_apply {d : ℕ} (M : Fin d → Fin d → ℝ) :
    hessToMatCLM d M = ∑ i : Fin d, (singleCLM i).comp (innerSL ℝ (rowVec M i)) := rfl

private lemma inner_hessToMatCLM_single {d : ℕ} (M : Fin d → Fin d → ℝ) (i j : Fin d) :
    ⟪hessToMatCLM d M (EuclideanSpace.single j (1 : ℝ)),
      EuclideanSpace.single i (1 : ℝ)⟫_ℝ = M i j := by
  rw [hessToMatCLM_apply, sum_apply, sum_inner]
  have hterm : ∀ k : Fin d,
      ⟪((singleCLM k).comp (innerSL ℝ (rowVec M k))) (EuclideanSpace.single j (1 : ℝ)),
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      if k = i then M i j else 0 := fun k ↦ by
    rw [ContinuousLinearMap.comp_apply, singleCLM_apply, innerSL_apply_apply,
      real_inner_smul_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    by_cases hk : k = i
    · subst hk; simp [rowVec]
    · simp [hk]
  simp_rw [hterm]
  simp

private lemma norm_le_norm_hessToMatCLM (d : ℕ) (M : Fin d → Fin d → ℝ) :
    ‖M‖ ≤ ‖hessToMatCLM d M‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  rw [← inner_hessToMatCLM_single M i j, Real.norm_eq_abs]
  calc |⟪hessToMatCLM d M (EuclideanSpace.single j (1 : ℝ)),
          EuclideanSpace.single i (1 : ℝ)⟫_ℝ|
      ≤ ‖hessToMatCLM d M (EuclideanSpace.single j (1 : ℝ))‖ *
          ‖EuclideanSpace.single i (1 : ℝ)‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖hessToMatCLM d M‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) *
          ‖EuclideanSpace.single i (1 : ℝ)‖ := by
        gcongr
        exact (hessToMatCLM d M).le_opNorm _
    _ ≤ (‖hessToMatCLM d M‖ * 1) * 1 := by
        gcongr
        · exact norm_euclideanSingle_one_le j
        · exact norm_euclideanSingle_one_le i
    _ = ‖hessToMatCLM d M‖ := by ring

private lemma hasPeriodicWeakGrad_grad_coord {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    {H : Euc d → Fin d → Fin d → ℝ} (h : HasPeriodicWeakHessian u g H) (i : Fin d) :
    HasPeriodicWeakGrad (fun y ↦ g y i) (fun y ↦ rowVec (H y) i) := by
  have hg_int : Integrable (fun y ↦ g y i) (torusMeasure d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp
      h.hasPeriodicWeakGrad.integrable_grad
  have hH_int : Integrable (fun y ↦ rowVec (H y) i) (torusMeasure d) := by
    simpa only [rowVecCLM_apply] using (rowVecCLM i).integrable_comp h.integrable
  refine hasPeriodicWeakGrad_of_forall_partialDeriv hg_int hH_int fun φ hφ j ↦ ?_
  exact h.integral_mul_partialDeriv hφ i j

private lemma hasWeakFDerivOn_grad_wrapUnit {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    {H : Euc d → Fin d → Fin d → ℝ} (h : HasPeriodicWeakHessian u g H) :
    HasWeakFDerivOn volume (enlargedCubeOpen d) (g ∘ wrapUnit)
      (fun x ↦ hessToMatCLM d (H (wrapUnit x))) := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasWeakFDerivOn volume (enlargedCubeOpen d) (fun x ↦ singleCLM i (g (wrapUnit x) i))
        (fun x ↦ (singleCLM i).comp (innerSL ℝ (rowVec (H (wrapUnit x)) i))) := fun i _ ↦
    (hasWeakFDerivOn_wrapUnit (hasPeriodicWeakGrad_grad_coord h i)).clm_comp (singleCLM i)
  have hsum := HasWeakFDerivOn.sum (Finset.univ : Finset (Fin d)) hcoord
  have hfun_eq : (fun x ↦ ∑ i : Fin d, singleCLM i (g (wrapUnit x) i)) = g ∘ wrapUnit := by
    funext x
    change (∑ i : Fin d, g (wrapUnit x) i • EuclideanSpace.single i (1 : ℝ)) = g (wrapUnit x)
    exact (euc_eq_sum_single (g (wrapUnit x))).symm
  have hder_eq :
      (fun x ↦ ∑ i : Fin d, (singleCLM i).comp (innerSL ℝ (rowVec (H (wrapUnit x)) i))) =
        fun x ↦ hessToMatCLM d (H (wrapUnit x)) := by
    funext x
    exact (hessToMatCLM_apply (H (wrapUnit x))).symm
  rwa [hfun_eq, hder_eq] at hsum

private lemma eLpNorm_hessToMat_wrapUnit_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {H : Euc d → Fin d → Fin d → ℝ} (hH : MemLp H p (torusMeasure d)) :
    eLpNorm (fun x ↦ hessToMatCLM d (H (wrapUnit x))) p
        (volume.restrict (enlargedCubeOpen d : Set (Euc d))) ≤
      ‖hessToMatCLM d‖ₑ * (((cubeBoxFinset d 3).card : ℝ≥0∞) *
        eLpNorm H p (torusMeasure d)) := by
  have hm : AEStronglyMeasurable (fun x ↦ hessToMatCLM d (H (wrapUnit x)))
      (volume.restrict (enlargedCubeOpen d : Set (Euc d))) :=
    (hessToMatCLM d).continuous.comp_aestronglyMeasurable
      (aesm_wrapUnit hH.aestronglyMeasurable).restrict
  have hpt : eLpNorm (fun x ↦ hessToMatCLM d (H (wrapUnit x))) p
        (volume.restrict (enlargedCubeOpen d : Set (Euc d))) ≤
      ‖hessToMatCLM d‖ₑ *
        eLpNorm (H ∘ wrapUnit) p (volume.restrict (enlargedCubeOpen d : Set (Euc d))) := by
    calc eLpNorm (fun x ↦ hessToMatCLM d (H (wrapUnit x))) p
          (volume.restrict (enlargedCubeOpen d : Set (Euc d)))
        ≤ eLpNorm (fun x ↦ ‖hessToMatCLM d‖ • H (wrapUnit x)) p
            (volume.restrict (enlargedCubeOpen d : Set (Euc d))) := by
          refine eLpNorm_mono_eNorm_ae hm (ae_of_all _ fun x ↦ ?_)
          rw [← ofReal_norm, ← ofReal_norm, norm_smul,
            Real.norm_of_nonneg (norm_nonneg (hessToMatCLM d))]
          exact ENNReal.ofReal_le_ofReal ((hessToMatCLM d).le_opNorm _)
      _ = ‖hessToMatCLM d‖ₑ *
            eLpNorm (H ∘ wrapUnit) p (volume.restrict (enlargedCubeOpen d : Set (Euc d))) := by
          change eLpNorm (‖hessToMatCLM d‖ • (H ∘ wrapUnit)) p
            (volume.restrict (enlargedCubeOpen d : Set (Euc d))) = _
          rw [eLpNorm_const_smul, ← ofReal_norm,
            Real.norm_of_nonneg (norm_nonneg (hessToMatCLM d)), ofReal_norm]
  exact hpt.trans (mul_le_mul_of_nonneg_left
    (eLpNorm_wrapUnit_enlarged_le hp hH.aestronglyMeasurable) bot_le)

private lemma memLp_hessToMat_wrapUnit {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {H : Euc d → Fin d → Fin d → ℝ} (hH : MemLp H p (torusMeasure d)) :
    MemLp (fun x ↦ hessToMatCLM d (H (wrapUnit x))) p
      (volume.restrict (enlargedCubeOpen d : Set (Euc d))) :=
  (eLpNorm_hessToMat_wrapUnit_le hp hH).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hH.eLpNorm_lt_top))

private def toW1pEnlargedReg {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p)) {u : Euc d → ℝ}
    (hu : MemPeriodicW2p p u) : Wkp volume (enlargedCubeOpen d) p 1 :=
  let hu_mem := memLp_wrapUnit_enlarged hp.out hu.memLp
  let hg_mem := memLp_wrapUnit_enlarged hp.out hu.memLp_grad
  (W1p.mk (hu_mem.toLp (u ∘ wrapUnit)) (hg_mem.toLp (periodicWeakGrad u ∘ wrapUnit)) <| by
    have hw := hasWeakFDerivOn_wrapUnit hu.hasPeriodicWeakHessian.hasPeriodicWeakGrad
    refine (hw.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [hx]; rfl : W1p volume (enlargedCubeOpen d) p)

private def toW2pEnlarged {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p)) {u : Euc d → ℝ}
    (hu : MemPeriodicW2p p u) : Wkp volume (enlargedCubeOpen d) p 2 :=
  let w1 := toW1pEnlargedReg hp hu
  let hg_mem := memLp_wrapUnit_enlarged hp.out hu.memLp_grad
  let hH_mem := memLp_hessToMat_wrapUnit hp.out hu.memLp_hessian
  let hweak : HasWeakFDerivOn volume (enlargedCubeOpen d)
      (Wkp.iteratedGradient 0 w1) (hH_mem.toLp _) := by
    have hw := hasWeakFDerivOn_grad_wrapUnit hu.hasPeriodicWeakHessian
    have h_g_ae :
        (periodicWeakGrad u ∘ wrapUnit) =ᵐ[volume.restrict (enlargedCubeOpen d : Set (Euc d))]
          (Wkp.iteratedGradient 0 w1 : Euc d → Euc d) := by
      rw [Wkp.iteratedGradient_zero]
      dsimp only [w1, toW1pEnlargedReg]
      rw [W1p.gradient_mk]
      exact hg_mem.coeFn_toLp.symm
    exact (hw.congr_ae h_g_ae).congr_ae_deriv hH_mem.coeFn_toLp.symm
  Wkp.mk 0 w1 (hH_mem.toLp _) hweak

private lemma value_toW2pEnlarged_ae {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p)) {u : Euc d → ℝ}
    (hu : MemPeriodicW2p p u) :
    (Wkp.value 2 (toW2pEnlarged hp hu) : Euc d → ℝ)
      =ᵐ[volume.restrict (enlargedCubeOpen d : Set (Euc d))] (u ∘ wrapUnit) := by
  dsimp only [toW2pEnlarged]
  rw [Wkp.value_mk, Wkp.value_one]
  dsimp only [toW1pEnlargedReg]
  rw [W1p.value_mk]
  exact (memLp_wrapUnit_enlarged hp.out hu.memLp).coeFn_toLp

private lemma grad_toW2pEnlarged_ae {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p)) {u : Euc d → ℝ}
    (hu : MemPeriodicW2p p u) :
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (toW2pEnlarged hp hu)) : Euc d → Euc d)
      =ᵐ[volume.restrict (enlargedCubeOpen d : Set (Euc d))]
      (periodicWeakGrad u ∘ wrapUnit) := by
  dsimp only [toW2pEnlarged]
  rw [Wkp.lowerOrder_mk, Wkp.iteratedGradient_zero]
  dsimp only [toW1pEnlargedReg]
  rw [W1p.gradient_mk]
  exact (memLp_wrapUnit_enlarged hp.out hu.memLp_grad).coeFn_toLp

private lemma hess_toW2pEnlarged_ae {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p)) {u : Euc d → ℝ}
    (hu : MemPeriodicW2p p u) :
    (Wkp.iteratedGradient 1 (toW2pEnlarged hp hu) : Euc d → (Euc d →L[ℝ] Euc d))
      =ᵐ[volume.restrict (enlargedCubeOpen d : Set (Euc d))]
      (fun x ↦ hessToMatCLM d (periodicWeakHessian u (wrapUnit x))) := by
  dsimp only [toW2pEnlarged]
  rw [Wkp.iteratedGradient_mk]
  exact (memLp_hessToMat_wrapUnit hp.out hu.memLp_hessian).coeFn_toLp

private lemma toReal_eLpNorm_wrapUnit_le {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euc d → F} (hf : MemLp f p (torusMeasure d)) :
    (eLpNorm (f ∘ wrapUnit) p (volume.restrict (enlargedCubeOpen d : Set (Euc d)))).toReal ≤
      ((cubeBoxFinset d 3).card : ℝ) * (eLpNorm f p (torusMeasure d)).toReal := by
  have hle := eLpNorm_wrapUnit_enlarged_le hp hf.aestronglyMeasurable
  have hfin : ((cubeBoxFinset d 3).card : ℝ≥0∞) * eLpNorm f p (torusMeasure d) ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hf.eLpNorm_lt_top).ne
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.toReal_mono hfin hle

private lemma norm_value_toW2pEnlarged_le {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p)) (_hp_top : p ≠ ∞)
    {u : Euc d → ℝ} (hu : MemPeriodicW2p p u) :
    ‖Wkp.value 2 (toW2pEnlarged hp hu)‖ ≤
      ((cubeBoxFinset d 3).card : ℝ) * (eLpNorm u p (torusMeasure d)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (value_toW2pEnlarged_ae hp hu)]
  exact toReal_eLpNorm_wrapUnit_le hp.out hu.memLp

private lemma norm_grad_toW2pEnlarged_le {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p)) (_hp_top : p ≠ ∞)
    {u : Euc d → ℝ} (hu : MemPeriodicW2p p u) :
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (toW2pEnlarged hp hu))‖ ≤
      ((cubeBoxFinset d 3).card : ℝ) *
        (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (grad_toW2pEnlarged_ae hp hu)]
  exact toReal_eLpNorm_wrapUnit_le hp.out hu.memLp_grad

private lemma norm_hess_toW2pEnlarged_le {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p)) (_hp_top : p ≠ ∞)
    {u : Euc d → ℝ} (hu : MemPeriodicW2p p u) :
    ‖Wkp.iteratedGradient 1 (toW2pEnlarged hp hu)‖ ≤
      ‖hessToMatCLM d‖ * ((cubeBoxFinset d 3).card : ℝ) *
        (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (hess_toW2pEnlarged_ae hp hu)]
  have hle := eLpNorm_hessToMat_wrapUnit_le hp.out hu.memLp_hessian
  have hfin : ‖hessToMatCLM d‖ₑ * (((cubeBoxFinset d 3).card : ℝ≥0∞) *
      eLpNorm (periodicWeakHessian u) p (torusMeasure d)) ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hu.memLp_hessian.eLpNorm_lt_top)).ne
  have htr := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _)] at htr
  linarith

private lemma eLpNorm_hessian_le_lpNorm_closure {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p))
    {u : Euc d → ℝ} (hu : MemPeriodicW2p p u) :
    (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal ≤
      lpNorm (Wkp.iteratedGradient 1 (toW2pEnlarged hp hu)) p
        (volume.restrict (closure (unitCube d))) := by
  have h_ae_cube : ∀ᵐ x ∂torusMeasure d,
      ‖periodicWeakHessian u x‖ₑ ≤ ‖Wkp.iteratedGradient 1 (toW2pEnlarged hp hu) x‖ₑ := by
    have hae := ae_restrict_of_ae_restrict_of_subset (unitCube_subset_enlargedCube d)
      (hess_toW2pEnlarged_ae hp hu)
    rw [← torusMeasure_eq] at hae
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d), hae]
      with x hx hxw
    rw [hxw, wrapUnit_eq_self hx, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_norm_hessToMatCLM d (periodicWeakHessian u x))
  have hm_hess : AEStronglyMeasurable (periodicWeakHessian u) (torusMeasure d) :=
    hu.memLp_hessian.aestronglyMeasurable
  have hle1 : eLpNorm (periodicWeakHessian u) p (torusMeasure d) ≤
      eLpNorm (Wkp.iteratedGradient 1 (toW2pEnlarged hp hu)) p (torusMeasure d) :=
    eLpNorm_mono_eNorm_ae hm_hess h_ae_cube
  have hle2 : eLpNorm (Wkp.iteratedGradient 1 (toW2pEnlarged hp hu)) p (torusMeasure d) ≤
      eLpNorm (Wkp.iteratedGradient 1 (toW2pEnlarged hp hu)) p
        (volume.restrict (closure (unitCube d))) := by
    rw [torusMeasure_eq]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono subset_closure le_rfl)
  have hfin : eLpNorm (Wkp.iteratedGradient 1 (toW2pEnlarged hp hu)) p
      (volume.restrict (closure (unitCube d))) ≠ ∞ := by
    have hsub : closure (unitCube d) ⊆ (enlargedCubeOpen d : Set (Euc d)) := by
      rw [coe_enlargedCubeOpen]; exact closure_unitCube_subset_enlargedCube d
    have hle3 : eLpNorm (Wkp.iteratedGradient 1 (toW2pEnlarged hp hu)) p
          (volume.restrict (closure (unitCube d))) ≤
        eLpNorm (Wkp.iteratedGradient 1 (toW2pEnlarged hp hu)) p
          (volume.restrict (enlargedCubeOpen d : Set (Euc d))) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
    exact (hle3.trans_lt (Lp.eLpNorm_lt_top (Wkp.iteratedGradient 1 (toW2pEnlarged hp hu)))).ne
  rw [← toReal_eLpNorm]
  exact ENNReal.toReal_mono hfin (hle1.trans hle2)

end WkpLift

/-! ### 3. Global Periodic Calderón–Zygmund `W^{2,p}` Hessian Estimate (`1 < p < ∞`) -/

section CalderonZygmund

private lemma quadraticForm_smul_one_eq {d : ℕ} (α : ℝ) (ξ : Euc d) :
    (α • (1 : Matrix (Fin d) (Fin d) ℝ)).toQuadraticForm' ξ = α * ‖ξ‖ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, dotProduct]
  have hrow : ∀ i : Fin d,
      (Matrix.mulVec (α • (1 : Matrix (Fin d) (Fin d) ℝ)) fun k ↦ ξ k) i = α * ξ i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp [ite_mul]
  have hsum :
      ∑ i : Fin d, (fun k ↦ ξ k) i *
          (Matrix.mulVec (α • (1 : Matrix (Fin d) (Fin d) ℝ)) fun k ↦ ξ k) i =
        α * ∑ i : Fin d, ‖ξ i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrow i]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [hsum, EuclideanSpace.norm_sq_eq]

/-- **Periodic `W^{2,p}(𝕋^d)` Calderón–Zygmund Hessian estimate (`1 < p < ∞`)**.
For `a ∈ C^0_per(𝕋^d)` strictly positive, measurable bounded `b` (`‖b‖ ≤ β`) and `c` (`|c| ≤ γ`),
every `u ∈ W^{2,p}(𝕋^d)` solving `a Δ_w u + ⟪b, ∇_w u⟫ + c u = f ∈ L^p(𝕋^d)` a.e. on `unitCube d`
satisfies `‖D²_w u‖_{L^p} ≤ C (‖f‖_{L^p} + ‖u‖_{L^p})`. -/
theorem exists_eLpNorm_hessian_le_of_elliptic {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 0 a) (ha_pos : ∀ x : Euc d, 0 < a x)
    {b : Euc d → Euc d} {β : ℝ} (hb_m : AEStronglyMeasurable b (torusMeasure d))
    (hb_bdd : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ β)
    {c : Euc d → ℝ} {γ : ℝ} (hc_m : AEStronglyMeasurable c (torusMeasure d))
    (hc_bdd : ∀ᵐ x ∂torusMeasure d, |c x| ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : Euc d → ℝ},
      MemPeriodicW2p p u → MemLp f p (torusMeasure d) →
      (∀ᵐ x ∂torusMeasure d,
        a x * periodicWeakLaplacian u x + ⟪b x, periodicWeakGrad u x⟫_ℝ + c x * u x = f x) →
      (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal ≤
        C * ((eLpNorm f p (torusMeasure d)).toReal + (eLpNorm u p (torusMeasure d)).toReal) := by
  have hp : Fact (1 ≤ p) := ⟨hp1.le⟩
  let amat : Euc d → Matrix (Fin d) (Fin d) ℝ := fun x ↦ a x • (1 : Matrix (Fin d) (Fin d) ℝ)
  have ha_cont : Continuous amat := ha.1.continuous.smul continuous_const
  have ha_aesm : AEStronglyMeasurable amat
      (volume.restrict (enlargedCubeOpen d : Set (Euc d))) :=
    ha_cont.aestronglyMeasurable
  have ha_ell : ∀ x ∈ closure (unitCube d), ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : Euc d, lam * ‖ξ‖ ^ 2 ≤ (amat x).toQuadraticForm' ξ := fun x _ ↦
    ⟨a x, ha_pos x, fun ξ ↦ by rw [quadraticForm_smul_one_eq]⟩
  have hb_en_m : AEStronglyMeasurable (b ∘ wrapUnit)
      (volume.restrict (enlargedCubeOpen d : Set (Euc d))) :=
    (aesm_wrapUnit hb_m).restrict
  have hc_en_m : AEStronglyMeasurable (c ∘ wrapUnit)
      (volume.restrict (enlargedCubeOpen d : Set (Euc d))) :=
    (aesm_wrapUnit hc_m).restrict
  have hb_en_bdd : ∀ᵐ x ∂(volume.restrict (enlargedCubeOpen d : Set (Euc d))),
      ‖(b ∘ wrapUnit) x‖ ≤ β := ae_wrapUnit_enlarged hb_bdd
  have hc_en_bdd : ∀ᵐ x ∂(volume.restrict (enlargedCubeOpen d : Set (Euc d))),
      |(c ∘ wrapUnit) x| ≤ γ := ae_wrapUnit_enlarged hc_bdd
  have hK_sub : closure (unitCube d) ⊆ (enlargedCubeOpen d : Set (Euc d)) :=
    coe_enlargedCubeOpen d ▸ closure_unitCube_subset_enlargedCube d
  obtain ⟨C₀, hC₀⟩ :=
    PDE.exists_lpNorm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_continuousAt
    hp1 hp_top (isCompact_closure_unitCube d) hK_sub ha_aesm
    (fun x _ ↦ ha_cont.continuousAt) ha_ell hb_en_m hb_en_bdd hc_en_m hc_en_bdd
  let M_card : ℝ := ((cubeBoxFinset d 3).card : ℝ)
  refine ⟨max C₀ 0 * M_card, mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _), ?_⟩
  intro u f hu hf hpde
  let w2 := toW2pEnlarged hp hu
  let f_mem := memLp_wrapUnit_enlarged hp.out hf
  let fLp : Lp ℝ p (volume.restrict (enlargedCubeOpen d : Set (Euc d))) := f_mem.toLp (f ∘ wrapUnit)
  have hpde_en : ∀ᵐ x ∂(volume.restrict (enlargedCubeOpen d : Set (Euc d))),
      ∑ i : Fin d, ∑ j : Fin d, amat x i j *
          ⟪Wkp.iteratedGradient 1 w2 x (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.single j (1 : ℝ)⟫_ℝ +
        ⟪(b ∘ wrapUnit) x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w2) x⟫_ℝ +
        (c ∘ wrapUnit) x * Wkp.value 2 w2 x = fLp x := by
    filter_upwards [ae_wrapUnit_enlarged hpde, value_toW2pEnlarged_ae hp hu,
      grad_toW2pEnlarged_ae hp hu, hess_toW2pEnlarged_ae hp hu, f_mem.coeFn_toLp]
      with x hpx huv hgv hHv hfv
    rw [huv, hgv, hHv, hfv]
    change ∑ i : Fin d, ∑ j : Fin d, (a x • (1 : Matrix (Fin d) (Fin d) ℝ)) i j *
        ⟪hessToMatCLM d (periodicWeakHessian u (wrapUnit x)) (EuclideanSpace.single i (1 : ℝ)),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ +
        ⟪b (wrapUnit x), periodicWeakGrad u (wrapUnit x)⟫_ℝ +
        c (wrapUnit x) * u (wrapUnit x) = f (wrapUnit x)
    have hsum : ∑ i : Fin d, ∑ j : Fin d, (a x • (1 : Matrix (Fin d) (Fin d) ℝ)) i j *
        ⟪hessToMatCLM d (periodicWeakHessian u (wrapUnit x)) (EuclideanSpace.single i (1 : ℝ)),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        a (wrapUnit x) * periodicWeakLaplacian u (wrapUnit x) := by
      have hterm : ∀ i j : Fin d, (a x • (1 : Matrix (Fin d) (Fin d) ℝ)) i j *
          ⟪hessToMatCLM d (periodicWeakHessian u (wrapUnit x)) (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
          if j = i then a x * periodicWeakHessian u (wrapUnit x) i i else 0 := fun i j ↦ by
        rw [inner_hessToMatCLM_single]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [hterm, Finset.sum_ite_eq']
      simp [← Finset.mul_sum, wrapUnit_isUnitPeriodic_comp ha.2 x, periodicWeakLaplacian_def]
    rw [hsum]
    exact hpx
  have hcz := hC₀ w2 fLp hpde_en
  have hfLp_le : ‖fLp‖ ≤ M_card * (eLpNorm f p (torusMeasure d)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae f_mem.coeFn_toLp]
    exact toReal_eLpNorm_wrapUnit_le hp.out hf
  have hu_le : ‖Wkp.value 2 w2‖ ≤ M_card * (eLpNorm u p (torusMeasure d)).toReal :=
    norm_value_toW2pEnlarged_le hp hp_top hu
  calc (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal
      ≤ lpNorm (Wkp.iteratedGradient 1 w2) p (volume.restrict (closure (unitCube d))) :=
        eLpNorm_hessian_le_lpNorm_closure hp hu
    _ ≤ C₀ * (‖fLp‖ + ‖Wkp.value 2 w2‖) := hcz
    _ ≤ max C₀ 0 * (‖fLp‖ + ‖Wkp.value 2 w2‖) := by
        gcongr; exact le_max_left _ _
    _ ≤ max C₀ 0 * (M_card * (eLpNorm f p (torusMeasure d)).toReal +
          M_card * (eLpNorm u p (torusMeasure d)).toReal) := by
        gcongr
    _ = max C₀ 0 * M_card *
          ((eLpNorm f p (torusMeasure d)).toReal + (eLpNorm u p (torusMeasure d)).toReal) := by
        ring

/-- Divergence-form corollary for `C^1_per` diffusion `a > 0`:
`div_w(a ∇u) + ⟪b, ∇u⟫ + c u = f` expands as `a Δ_w u + ⟪∇a + b, ∇_w u⟫ + c u = f`. -/
theorem exists_eLpNorm_hessian_le_of_div_elliptic {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 1 a) (ha_pos : ∀ x : Euc d, 0 < a x)
    {b : Euc d → Euc d} {β : ℝ} (hb_m : AEStronglyMeasurable b (torusMeasure d))
    (hb_bdd : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ β)
    {c : Euc d → ℝ} {γ : ℝ} (hc_m : AEStronglyMeasurable c (torusMeasure d))
    (hc_bdd : ∀ᵐ x ∂torusMeasure d, |c x| ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : Euc d → ℝ},
      MemPeriodicW2p p u → MemLp f p (torusMeasure d) →
      (∀ᵐ x ∂torusMeasure d,
        a x * periodicWeakLaplacian u x + ⟪∇ a x + b x, periodicWeakGrad u x⟫_ℝ +
          c x * u x = f x) →
      (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal ≤
        C * ((eLpNorm f p (torusMeasure d)).toReal + (eLpNorm u p (torusMeasure d)).toReal) := by
  obtain ⟨Ma, _, hMa⟩ := ha.gradient_of_one.bounded
  have hm : AEStronglyMeasurable (fun x ↦ ∇ a x + b x) (torusMeasure d) :=
    ha.gradient_of_one.1.continuous.aestronglyMeasurable.add hb_m
  have hbdd : ∀ᵐ x ∂torusMeasure d, ‖∇ a x + b x‖ ≤ Ma + β :=
    hb_bdd.mono fun _ hx ↦ (norm_add_le _ _).trans (add_le_add (hMa _) hx)
  exact exists_eLpNorm_hessian_le_of_elliptic hp1 hp_top (ha.of_le bot_le) ha_pos hm hbdd
    hc_m hc_bdd

theorem exists_eLpNorm_hessian_le_of_laplacian {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Euc d → ℝ}, MemPeriodicW2p p u →
      (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal ≤
        C * ((eLpNorm (periodicWeakLaplacian u) p (torusMeasure d)).toReal +
          (eLpNorm u p (torusMeasure d)).toReal) := by
  obtain ⟨C, hC0, hCZ⟩ := exists_eLpNorm_hessian_le_of_elliptic (d := d) hp1 hp_top
    (a := fun _ ↦ (1 : ℝ)) ⟨contDiff_const, IsUnitPeriodic.const 1⟩ (fun _ ↦ zero_lt_one)
    (b := 0) (β := 0) aestronglyMeasurable_zero (ae_of_all _ fun _ ↦ by simp)
    (c := 0) (γ := 0) aestronglyMeasurable_zero (ae_of_all _ fun _ ↦ by simp)
  exact ⟨C, hC0, fun {u} hu ↦ hCZ hu hu.memLp_laplacian (ae_of_all _ fun x ↦ by simp)⟩

end CalderonZygmund

/-! ### 4. Global Periodic Gradient Interpolation and Full `W^{2,p}` Estimate -/

section GradientInterpolationAndFullW2p

/-- **Global periodic `W^{2,p}` gradient interpolation (`1 ≤ p < ∞`)**:
`‖∇_w u‖_{L^p(𝕋^d)} ≤ C (‖D²_w u‖_{L^p(𝕋^d)} + ‖u‖_{L^p(𝕋^d)})`. -/
theorem exists_eLpNorm_grad_le_of_W2p {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Euc d → ℝ}, MemPeriodicW2p p u →
      (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal ≤
        C * ((eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal +
          (eLpNorm u p (torusMeasure d)).toReal) := by
  have hK_sub : closure (unitCube d) ⊆ (enlargedCubeOpen d : Set (Euc d)) := by
    rw [coe_enlargedCubeOpen]; exact closure_unitCube_subset_enlargedCube d
  obtain ⟨η, hη_sm, hη_rng, hη_one, hη_hcs, hη_supp⟩ :=
    (isCompact_closure_unitCube d).exists_contDiff_cutoff_eventuallyEq_one
      (isOpen_enlargedCube d) (closure_unitCube_subset_enlargedCube d)
  have hη_sm2 : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) η :=
    hη_sm.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hη_abs : ∀ x : Euc d, |η x| ≤ 1 := fun x ↦ by
    have hr := Set.mem_Icc.mp (hη_rng (Set.mem_range_self x))
    exact abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
  have hη_eqOn : Set.EqOn η 1 (unitCube d) := fun x hx ↦
    (hη_one x (subset_closure hx)).self_of_nhds
  have hg_sm : ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) (∇ η) := by
    have h : (∇ η) = fun x ↦ (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ η x) := rfl
    rw [h]
    exact (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap.contDiff.comp
      (hη_sm2.fderiv_right (by rfl : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((2 : ℕ∞) : WithTop ℕ∞)))
  have hg_cont : Continuous (∇ η) := hg_sm.continuous
  have hg_hcs : HasCompactSupport (∇ η) :=
    hη_hcs.fderiv (𝕜 := ℝ) |>.comp_left (map_zero _)
  have hhg_cont : Continuous (fderiv ℝ (∇ η)) := hg_sm.continuous_fderiv one_ne_zero
  have hhg_hcs : HasCompactSupport (fderiv ℝ (∇ η)) := hg_hcs.fderiv (𝕜 := ℝ)
  obtain ⟨c₁_raw, hc₁_raw⟩ := hg_cont.bounded_above_of_compact_support hg_hcs
  obtain ⟨c₂_raw, hc₂_raw⟩ := hhg_cont.bounded_above_of_compact_support hhg_hcs
  let c₁ : ℝ := max c₁_raw 0
  let c₂ : ℝ := max c₂_raw 0
  have hc₁ : ∀ x, ‖∇ η x‖ ≤ c₁ := fun x ↦ (hc₁_raw x).trans (le_max_left _ _)
  have hc₂ : ∀ x, ‖fderiv ℝ (∇ η) x‖ ≤ c₂ := fun x ↦ (hc₂_raw x).trans (le_max_left _ _)
  let M_card : ℝ := ((cubeBoxFinset d 3).card : ℝ)
  have hM_ge : 1 ≤ M_card := by dsimp only [M_card]; exact_mod_cast one_le_card_cubeBoxFinset d 3
  let ε : ℝ := 1 / (4 * M_card * max c₁ 1)
  have hε_pos : 0 < ε := by positivity
  let C_hess : ℝ := 2 * ε * ‖hessToMatCLM d‖ * M_card
  let C_val : ℝ := 2 * (ε * c₂ + (Module.finrank ℝ (Euc d) : ℝ) ^ 2 / ε) * M_card
  refine ⟨max C_hess C_val, le_max_of_le_left (by positivity), fun {u} hu ↦ ?_⟩
  have hp : Fact (1 ≤ p) := ⟨hp1⟩
  let w2 := toW2pEnlarged hp hu
  have hint := Wkp.lpNorm_gradient_le_of_cutoff hp_top (u := w2) (isOpen_unitCube d) hη_sm
    hη_hcs (by rw [coe_enlargedCubeOpen]; exact hη_supp) hη_abs hη_eqOn hc₁ hc₂ hε_pos
  have h_lhs : (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal ≤
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w2)) p
        (volume.restrict (unitCube d)) := by
    have hae := ae_restrict_of_ae_restrict_of_subset (unitCube_subset_enlargedCube d)
      (grad_toW2pEnlarged_ae hp hu)
    rw [← torusMeasure_eq] at hae
    have h_eq : periodicWeakGrad u =ᵐ[torusMeasure d]
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w2) : Euc d → Euc d) := by
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d), hae] with x hx hxw
      dsimp only [Function.comp_def] at hxw
      rw [hxw, wrapUnit_eq_self hx]
    rw [torusMeasure_eq] at h_eq
    rw [← toReal_eLpNorm, torusMeasure_eq, eLpNorm_congr_ae h_eq]
  have h_grad_norm := norm_grad_toW2pEnlarged_le hp hp_top hu
  have h_hess_norm := norm_hess_toW2pEnlarged_le hp hp_top hu
  have h_val_norm := norm_value_toW2pEnlarged_le hp hp_top hu
  have h_absorb : ε * (2 * c₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w2)‖) ≤
      (1 / 2 : ℝ) * (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal := by
    calc ε * (2 * c₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w2)‖)
        ≤ ε * (2 * max c₁ 1 *
            (M_card * (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal)) := by
          gcongr
          exact le_max_left _ _
      _ = (1 / 2 : ℝ) * (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal := by
          dsimp only [ε]; field_simp; ring
  have h_step : (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal ≤
      ε * (‖hessToMatCLM d‖ * M_card *
            (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal +
          c₂ * (M_card * (eLpNorm u p (torusMeasure d)).toReal)) +
        (1 / 2 : ℝ) * (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal +
        (Module.finrank ℝ (Euc d) : ℝ) ^ 2 / ε *
          (M_card * (eLpNorm u p (torusMeasure d)).toReal) := by
    calc (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal
        ≤ lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w2)) p
            (volume.restrict (unitCube d)) := h_lhs
      _ ≤ ε * (‖Wkp.iteratedGradient 1 w2‖ +
            (2 * c₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w2)‖ +
              c₂ * ‖Wkp.value 2 w2‖)) +
            (Module.finrank ℝ (Euc d) : ℝ) ^ 2 / ε * ‖Wkp.value 2 w2‖ := hint
      _ ≤ ε * (‖hessToMatCLM d‖ * M_card *
              (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal +
            (2 * c₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w2)‖ +
              c₂ * (M_card * (eLpNorm u p (torusMeasure d)).toReal))) +
            (Module.finrank ℝ (Euc d) : ℝ) ^ 2 / ε *
              (M_card * (eLpNorm u p (torusMeasure d)).toReal) := by
          have hc₂0 : 0 ≤ c₂ := le_max_right _ _
          have hc₁0 : 0 ≤ c₁ := le_max_right _ _
          gcongr
      _ = ε * (‖hessToMatCLM d‖ * M_card *
              (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal +
            c₂ * (M_card * (eLpNorm u p (torusMeasure d)).toReal)) +
          ε * (2 * c₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w2)‖) +
          (Module.finrank ℝ (Euc d) : ℝ) ^ 2 / ε *
            (M_card * (eLpNorm u p (torusMeasure d)).toReal) := by ring
      _ ≤ _ := by linarith [h_absorb]
  have h_half : (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal ≤
      C_hess * (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal +
        C_val * (eLpNorm u p (torusMeasure d)).toReal := by
    dsimp only [C_hess, C_val]
    linarith
  calc (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal
      ≤ max C_hess C_val * (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal +
          max C_hess C_val * (eLpNorm u p (torusMeasure d)).toReal := by
        refine h_half.trans ?_
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max C_hess C_val * ((eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal +
          (eLpNorm u p (torusMeasure d)).toReal) := by ring

/-- **Full periodic `W^{2,p}` a priori estimate** for `a Δ_w u + ⟪b, ∇_w u⟫ + c u = f`. -/
theorem exists_periodicW2pNorm_le_of_elliptic {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 0 a) (ha_pos : ∀ x : Euc d, 0 < a x)
    {b : Euc d → Euc d} {β : ℝ} (hb_m : AEStronglyMeasurable b (torusMeasure d))
    (hb_bdd : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ β)
    {c : Euc d → ℝ} {γ : ℝ} (hc_m : AEStronglyMeasurable c (torusMeasure d))
    (hc_bdd : ∀ᵐ x ∂torusMeasure d, |c x| ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : Euc d → ℝ},
      MemPeriodicW2p p u → MemLp f p (torusMeasure d) →
      (∀ᵐ x ∂torusMeasure d,
        a x * periodicWeakLaplacian u x + ⟪b x, periodicWeakGrad u x⟫_ℝ + c x * u x = f x) →
      periodicW2pNorm d p u ≤
        C * ((eLpNorm f p (torusMeasure d)).toReal + (eLpNorm u p (torusMeasure d)).toReal) := by
  obtain ⟨C_H, hCH0, hCZ⟩ :=
    exists_eLpNorm_hessian_le_of_elliptic hp1 hp_top ha ha_pos hb_m hb_bdd hc_m hc_bdd
  obtain ⟨C_G, hCG0, hGN⟩ := exists_eLpNorm_grad_le_of_W2p (d := d) hp1.le hp_top
  refine ⟨(1 + C_G) * C_H + C_G + 1, by positivity, fun {u f} hu hf hpde ↦ ?_⟩
  have hH := hCZ hu hf hpde
  have hG := hGN hu
  rw [periodicW2pNorm_def, periodicW1pNorm_def]
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f p (torusMeasure d)),
    ENNReal.toReal_nonneg (a := eLpNorm u p (torusMeasure d))]

theorem exists_periodicW2pNorm_le_of_div_elliptic {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 1 a) (ha_pos : ∀ x : Euc d, 0 < a x)
    {b : Euc d → Euc d} {β : ℝ} (hb_m : AEStronglyMeasurable b (torusMeasure d))
    (hb_bdd : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ β)
    {c : Euc d → ℝ} {γ : ℝ} (hc_m : AEStronglyMeasurable c (torusMeasure d))
    (hc_bdd : ∀ᵐ x ∂torusMeasure d, |c x| ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : Euc d → ℝ},
      MemPeriodicW2p p u → MemLp f p (torusMeasure d) →
      (∀ᵐ x ∂torusMeasure d,
        a x * periodicWeakLaplacian u x + ⟪∇ a x + b x, periodicWeakGrad u x⟫_ℝ +
          c x * u x = f x) →
      periodicW2pNorm d p u ≤
        C * ((eLpNorm f p (torusMeasure d)).toReal + (eLpNorm u p (torusMeasure d)).toReal) := by
  obtain ⟨Ma, _, hMa⟩ := ha.gradient_of_one.bounded
  have hm : AEStronglyMeasurable (fun x ↦ ∇ a x + b x) (torusMeasure d) :=
    ha.gradient_of_one.1.continuous.aestronglyMeasurable.add hb_m
  have hbdd : ∀ᵐ x ∂torusMeasure d, ‖∇ a x + b x‖ ≤ Ma + β :=
    hb_bdd.mono fun _ hx ↦ (norm_add_le _ _).trans (add_le_add (hMa _) hx)
  exact exists_periodicW2pNorm_le_of_elliptic hp1 hp_top (ha.of_le bot_le) ha_pos hm hbdd
    hc_m hc_bdd

theorem exists_periodicW2pNorm_le_of_laplacian {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Euc d → ℝ}, MemPeriodicW2p p u →
      periodicW2pNorm d p u ≤
        C * ((eLpNorm (periodicWeakLaplacian u) p (torusMeasure d)).toReal +
          (eLpNorm u p (torusMeasure d)).toReal) := by
  obtain ⟨C, hC0, hCZ⟩ := exists_periodicW2pNorm_le_of_elliptic (d := d) hp1 hp_top
    (a := fun _ ↦ (1 : ℝ)) ⟨contDiff_const, IsUnitPeriodic.const 1⟩ (fun _ ↦ zero_lt_one)
    (b := 0) (β := 0) aestronglyMeasurable_zero (ae_of_all _ fun _ ↦ by simp)
    (c := 0) (γ := 0) aestronglyMeasurable_zero (ae_of_all _ fun _ ↦ by simp)
  exact ⟨C, hC0, fun {u} hu ↦ hCZ hu hu.memLp_laplacian (ae_of_all _ fun x ↦ by simp)⟩

end GradientInterpolationAndFullW2p

/-! ### 5. Upgrading `L^p` Distributional Solutions to `W^{2,p}(𝕋^d)` (Remark 2.5) -/

section DistributionalUpgrade

private lemma classicalHessian_ae_eq {d : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 2 u) :
    periodicWeakHessian u =ᵐ[torusMeasure d]
      fun x i j ↦ partialDeriv j (partialDeriv i u) x :=
  ((hu.memPeriodicW2p (p := 2)).hasPeriodicWeakHessian.ae_eq hu.hasPeriodicWeakHessian)

private lemma classicalLaplacian_ae_eq {d : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 2 u) :
    periodicWeakLaplacian u =ᵐ[torusMeasure d] Δ u := by
  filter_upwards [classicalHessian_ae_eq hu] with x hx
  rw [periodicWeakLaplacian_def]
  have h1 : (∑ i : Fin d, periodicWeakHessian u x i i) =
      ∑ i : Fin d, partialDeriv i (partialDeriv i u) x :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hx]
  rw [h1, laplacian_eq_sum_partialDeriv_of_contDiffAt (hu.1.contDiffAt.of_le (by simp))]

private lemma classicalGrad_ae_eq {d : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 1 u) :
    periodicWeakGrad u =ᵐ[torusMeasure d] ∇ u :=
  hu.periodicWeakGrad_ae_eq

private lemma isPeriodicContDiff_hessMat {d : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 2 u) :
    IsPeriodicContDiff 0 (fun x (i j : Fin d) ↦ partialDeriv j (partialDeriv i u) x) := by
  have hu2 : IsPeriodicContDiff (1 + 1 : WithTop ℕ∞) u := by
    rwa [show (1 : WithTop ℕ∞) + 1 = 2 by rfl]
  refine ⟨contDiff_zero.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦
    ((hu2.partialDeriv_periodic i).partialDeriv_of_one j).1.continuous), ?_⟩
  intro x k
  funext i j
  exact ((hu2.partialDeriv_periodic i).partialDeriv_of_one j).2 x k

private lemma dist_toLp_sub_eq {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : Euc d → F}
    (hf : MemLp f p (torusMeasure d)) (hg : MemLp g p (torusMeasure d)) :
    dist (hf.toLp f) (hg.toLp g) =
      (eLpNorm (fun x ↦ f x - g x) p (torusMeasure d)).toReal := by
  rw [dist_eq_norm, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with x hx1 hx2 hx3
  rw [Pi.sub_apply] at hx1
  rw [hx1, hx2, hx3]

private lemma setIntegral_unitCube_eq_torus {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Euc d → F) :
    ∫ x in unitCube d, f x = ∫ x, f x ∂torusMeasure d := by rw [torusMeasure_eq]

private lemma tendsto_integral_smul_of_tendsto_Lp {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ℝ≥0∞} [hpFact : Fact (1 ≤ p)]
    {ψ : Euc d → ℝ} (hψ : IsPeriodicContDiff 0 ψ) {X : ℕ → Euc d → F}
    (hX : ∀ n, MemLp (X n) p (torusMeasure d)) {XLim : Lp F p (torusMeasure d)}
    (hconv : Tendsto (fun n ↦ (hX n).toLp (X n)) atTop (𝓝 XLim)) :
    Tendsto (fun n ↦ ∫ x in unitCube d, ψ x • X n x) atTop
      (𝓝 (∫ x in unitCube d, ψ x • XLim x)) := by
  have hp : 1 ≤ p := hpFact.out
  obtain ⟨Mψ, _, hMψ⟩ := hψ.bounded
  rw [Metric.tendsto_atTop] at hconv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hconv (ε / (max Mψ 1)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdn : dist ((hX n).toLp (X n)) XLim < ε / max Mψ 1 := hN n hn
  have hXLim : MemLp (XLim : Euc d → F) p (torusMeasure d) := Lp.memLp XLim
  have hi1 : Integrable (fun x ↦ ψ x • X n x) (torusMeasure d) :=
    integrable_periodicContDiff_smul hψ (memLp_one_iff_integrable.mp ((hX n).mono_exponent hp))
  have hi2 : Integrable (fun x ↦ ψ x • XLim x) (torusMeasure d) :=
    integrable_periodicContDiff_smul hψ (memLp_one_iff_integrable.mp (hXLim.mono_exponent hp))
  have hlp1 : eLpNorm (fun x ↦ X n x - XLim x) 1 (torusMeasure d) ≤
      eLpNorm (fun x ↦ X n x - XLim x) p (torusMeasure d) :=
    eLpNorm_mono_exponent_torusMeasure hp
      ((hX n).aestronglyMeasurable.sub hXLim.aestronglyMeasurable)
  have hdn_norm : (eLpNorm (fun x ↦ X n x - XLim x) p (torusMeasure d)).toReal =
      dist ((hX n).toLp (X n)) XLim := by
    rw [dist_eq_norm, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [(hX n).coeFn_toLp, Lp.coeFn_sub ((hX n).toLp (X n)) XLim] with x hx1 hx2
    rw [Pi.sub_apply] at hx2
    rw [hx2, hx1]
  have hp_fin : eLpNorm (fun x ↦ X n x - XLim x) p (torusMeasure d) ≠ ∞ :=
    ((hX n).sub hXLim).eLpNorm_lt_top.ne
  have hl1_real : (eLpNorm (fun x ↦ X n x - XLim x) 1 (torusMeasure d)).toReal ≤
      dist ((hX n).toLp (X n)) XLim := by
    rw [← hdn_norm]
    exact ENNReal.toReal_mono hp_fin hlp1
  have hl1_int : Integrable (fun x ↦ ‖X n x - XLim x‖) (torusMeasure d) :=
    ((hX n).sub hXLim).mono_exponent hp |> memLp_one_iff_integrable.mp |>.norm
  rw [dist_eq_norm, setIntegral_unitCube_eq_torus, setIntegral_unitCube_eq_torus,
    ← integral_sub hi1 hi2]
  calc ‖∫ x, ψ x • X n x - ψ x • XLim x ∂torusMeasure d‖
      ≤ ∫ x, Mψ * ‖X n x - XLim x‖ ∂torusMeasure d := by
        refine norm_integral_le_of_norm_le (hl1_int.const_mul Mψ) (ae_of_all _ fun x ↦ ?_)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMψ x) (norm_nonneg _)
    _ = Mψ * (eLpNorm (fun x ↦ X n x - XLim x) 1 (torusMeasure d)).toReal := by
        rw [integral_const_mul]
        congr 1
        have hsub_fn : (fun x ↦ X n x - XLim x) = X n - ↑↑XLim := rfl
        rw [hsub_fn, eLpNorm_one_eq_lintegral_eNorm
          ((hX n).aestronglyMeasurable.sub hXLim.aestronglyMeasurable),
          ← ofReal_integral_norm_eq_lintegral_eNorm
            (memLp_one_iff_integrable.mp (((hX n).sub hXLim).mono_exponent hp)),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        rfl
    _ ≤ max Mψ 1 * dist ((hX n).toLp (X n)) XLim :=
        mul_le_mul (le_max_left _ _) hl1_real ENNReal.toReal_nonneg (by positivity)
    _ < max Mψ 1 * (ε / max Mψ 1) := mul_lt_mul_of_pos_left hdn (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma tendsto_integral_mul_proj_of_tendsto_Lp {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} [hpFact : Fact (1 ≤ p)]
    {ψ : Euc d → ℝ} (hψ : IsPeriodicContDiff 0 ψ) (L : F →L[ℝ] ℝ) {X : ℕ → Euc d → F}
    (hX : ∀ n, MemLp (X n) p (torusMeasure d)) {XLim : Lp F p (torusMeasure d)}
    (hconv : Tendsto (fun n ↦ (hX n).toLp (X n)) atTop (𝓝 XLim)) :
    Tendsto (fun n ↦ ∫ x in unitCube d, ψ x * L (X n x)) atTop
      (𝓝 (∫ x in unitCube d, ψ x * L (XLim x))) := by
  have hp : 1 ≤ p := hpFact.out
  have h1 := (L.continuous.tendsto _).comp (tendsto_integral_smul_of_tendsto_Lp hψ hX hconv)
  have hint_n : ∀ n, Integrable (fun x ↦ ψ x • X n x) (torusMeasure d) := fun n ↦
    integrable_periodicContDiff_smul hψ (memLp_one_iff_integrable.mp ((hX n).mono_exponent hp))
  have hint_lim : Integrable (fun x ↦ ψ x • XLim x) (torusMeasure d) :=
    integrable_periodicContDiff_smul hψ
      (memLp_one_iff_integrable.mp ((Lp.memLp XLim).mono_exponent hp))
  have h_eq_n : (fun n ↦ L (∫ x in unitCube d, ψ x • X n x)) =
      fun n ↦ ∫ x in unitCube d, ψ x * L (X n x) := by
    funext n
    rw [setIntegral_unitCube_eq_torus, ← L.integral_comp_comm (hint_n n),
      ← setIntegral_unitCube_eq_torus]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have h_eq_lim : L (∫ x in unitCube d, ψ x • XLim x) =
      ∫ x in unitCube d, ψ x * L (XLim x) := by
    rw [setIntegral_unitCube_eq_torus, ← L.integral_comp_comm hint_lim,
      ← setIntegral_unitCube_eq_torus]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  change Tendsto (fun n ↦ L (∫ x in unitCube d, ψ x • X n x)) atTop
    (𝓝 (L (∫ x in unitCube d, ψ x • XLim x))) at h1
  rwa [h_eq_n, h_eq_lim] at h1

private lemma integral_mul_proj_eq_neg {d : ℕ} {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ₁ ψ₂ : Euc d → ℝ}
    (hψ₁ : IsPeriodicContDiff 0 ψ₁) (hψ₂ : IsPeriodicContDiff 0 ψ₂)
    (L₁ : F₁ →L[ℝ] ℝ) (L₂ : F₂ →L[ℝ] ℝ)
    {X₁ : ℕ → Euc d → F₁} (hX₁ : ∀ n, MemLp (X₁ n) p (torusMeasure d))
    {X₁Lim : Lp F₁ p (torusMeasure d)}
    (hc₁ : Tendsto (fun n ↦ (hX₁ n).toLp (X₁ n)) atTop (𝓝 X₁Lim))
    {X₂ : ℕ → Euc d → F₂} (hX₂ : ∀ n, MemLp (X₂ n) p (torusMeasure d))
    {X₂Lim : Lp F₂ p (torusMeasure d)}
    (hc₂ : Tendsto (fun n ↦ (hX₂ n).toLp (X₂ n)) atTop (𝓝 X₂Lim))
    (heq_n : ∀ n,
      ∫ x in unitCube d, ψ₁ x * L₁ (X₁ n x) = -∫ x in unitCube d, ψ₂ x * L₂ (X₂ n x)) :
    ∫ x in unitCube d, ψ₁ x * L₁ (X₁Lim x) = -∫ x in unitCube d, ψ₂ x * L₂ (X₂Lim x) := by
  have h1 := tendsto_integral_mul_proj_of_tendsto_Lp hψ₁ L₁ hX₁ hc₁
  have h2 := tendsto_integral_mul_proj_of_tendsto_Lp hψ₂ L₂ hX₂ hc₂
  have h1' : Tendsto (fun n ↦ -∫ x in unitCube d, ψ₂ x * L₂ (X₂ n x)) atTop
      (𝓝 (∫ x in unitCube d, ψ₁ x * L₁ (X₁Lim x))) := by
    simpa only [heq_n] using h1
  exact tendsto_nhds_unique h1' h2.neg

private lemma partialDeriv_sub_of_contDiff {d : ℕ} {f g : Euc d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d) :
    partialDeriv i (fun y ↦ f y - g y) = fun y ↦ partialDeriv i f y - partialDeriv i g y := by
  funext y
  have hfun : (fun y ↦ f y - g y) = f - g := rfl
  rw [hfun, partialDeriv_apply,
    ((hf.differentiable one_ne_zero y).hasFDerivAt.sub
      (hg.differentiable one_ne_zero y).hasFDerivAt).fderiv,
    sub_apply, partialDeriv_apply, partialDeriv_apply]

private lemma laplacian_sub_of_contDiff {d : ℕ} {f g : Euc d → ℝ}
    (hf : ContDiff ℝ (2 : WithTop ℕ∞) f) (hg : ContDiff ℝ (2 : WithTop ℕ∞) g) (x : Euc d) :
    Δ (fun y ↦ f y - g y) x = Δ f x - Δ g x := by
  have hsub : ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦ f y - g y) := hf.sub hg
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hsub.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hg.contDiffAt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf1 := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hg1 := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hf2 : ContDiff ℝ 1 (partialDeriv i f) :=
    ((hf.fderiv_right (le_refl (2 : WithTop ℕ∞))).clm_apply contDiff_const).of_le le_rfl
  have hg2 : ContDiff ℝ 1 (partialDeriv i g) :=
    ((hg.fderiv_right (le_refl (2 : WithTop ℕ∞))).clm_apply contDiff_const).of_le le_rfl
  rw [partialDeriv_sub_of_contDiff hf1 hg1 i, partialDeriv_sub_of_contDiff hf2 hg2 i]

private lemma tendsto_periodicMollify_seq {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {u : Euc d → ℝ} (hu : MemLp u p (torusMeasure d)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      eLpNorm (periodicMollify ((n : ℝ) + 1)⁻¹ (by positivity) u - u) p
        (torusMeasure d) ≤ ε :=
  fun ε hε ↦ by
    obtain ⟨δ₀, hδ₀, hconv⟩ := tendsto_periodicMollify_eLpNorm hp hp_top hu ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ₀
    refine ⟨N, fun n hn ↦ hconv ((n : ℝ) + 1)⁻¹ (by positivity) ?_⟩
    calc ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) + 1) := (one_div _).symm
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < δ₀ := hN

private lemma eLpNorm_mollify_diff_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {u : Euc d → ℝ}
    {C₁ ε : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) {u_n : ℕ → Euc d → ℝ} {n m : ℕ}
    (hn : eLpNorm (u_n n - u) p (torusMeasure d) ≤ ENNReal.ofReal (ε / (8 * C₁)))
    (hm : eLpNorm (u_n m - u) p (torusMeasure d) ≤ ENNReal.ofReal (ε / (8 * C₁))) :
    (eLpNorm (fun x ↦ u_n n x - u_n m x) p (torusMeasure d)).toReal ≤ ε / (4 * C₁) := by
  have hsub : (fun x ↦ u_n n x - u_n m x) = (u_n n - u) - (u_n m - u) := by
    funext x; simp only [Pi.sub_apply]; ring
  have htri : eLpNorm ((u_n n - u) - (u_n m - u)) p (torusMeasure d) ≤
      eLpNorm (u_n n - u) p (torusMeasure d) + eLpNorm (u_n m - u) p (torusMeasure d) :=
    eLpNorm_sub_le hp
  rw [hsub]
  have hle := htri.trans (add_le_add hn hm)
  have htr := ENNReal.toReal_mono
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩).ne hle
  rw [ENNReal.toReal_add ENNReal.ofReal_lt_top.ne ENNReal.ofReal_lt_top.ne,
    ENNReal.toReal_ofReal (by positivity)] at htr
  exact htr.trans_eq (by field_simp; ring)

/-- **Upgrading `L^p` distributional Laplacians (`1 < p < ∞`) to `W^{2,p}(𝕋^d)`**:
If `u, g ∈ L^p(𝕋^d)` satisfy `∫_Q u Δφ = ∫_Q g φ` for all `φ ∈ C^∞_per(𝕋^d)`, then
`u ∈ W^{2,p}(𝕋^d)` and `Δ_w u = g` almost everywhere on `𝕋^d`. -/
theorem memPeriodicW2p_of_weak_laplacian {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {u g : Euc d → ℝ}
    (hu : MemLp u p (torusMeasure d)) (hg : MemLp g p (torusMeasure d))
    (hweak : ∀ φ : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      ∫ x in unitCube d, u x * Δ φ x = ∫ x in unitCube d, g x * φ x) :
    MemPeriodicW2p p u ∧ periodicWeakLaplacian u =ᵐ[torusMeasure d] g := by
  have hp : 1 ≤ p := hp1.le
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hu_int : Integrable u (torusMeasure d) := memLp_one_iff_integrable.mp (hu.mono_exponent hp)
  have hg_int : Integrable g (torusMeasure d) := memLp_one_iff_integrable.mp (hg.mono_exponent hp)
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  let u_n : ℕ → Euc d → ℝ := fun n ↦ periodicMollify (δ n) (hδ n) u
  let g_n : ℕ → Euc d → ℝ := fun n ↦ periodicMollify (δ n) (hδ n) g
  let H_n : ℕ → Euc d → Fin d → Fin d → ℝ := fun n x i j ↦
    partialDeriv j (partialDeriv i (u_n n)) x
  have hu_sm : ∀ n, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (u_n n) := fun n ↦
    isPeriodicContDiff_periodicMollify (hδ n) hu_int
  have hu2 : ∀ n, IsPeriodicContDiff 2 (u_n n) := fun n ↦
    (hu_sm n).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hu1 : ∀ n, IsPeriodicContDiff 1 (u_n n) := fun n ↦
    (hu2 n).of_le (by norm_num)
  have hu_mem : ∀ n, MemLp (u_n n) p (torusMeasure d) := fun n ↦
    ((hu2 n).memPeriodicW2p (p := p)).memLp
  have hg_grad_mem : ∀ n, MemLp (∇ (u_n n)) p (torusMeasure d) := fun n ↦
    (hu1 n).gradient_of_one.memLp p
  have hH_mem : ∀ n, MemLp (H_n n) p (torusMeasure d) := fun n ↦
    (isPeriodicContDiff_hessMat (hu2 n)).memLp p
  have hlap_eq : ∀ n, Δ (u_n n) = g_n n := fun n ↦
    laplacian_periodicMollify_eq (hδ n) hu_int hg_int hweak
  obtain ⟨C_est, _, hEst⟩ := exists_periodicW2pNorm_le_of_laplacian (d := d) hp1 hp_top
  have hw2p_diff_bound : ∀ n m : ℕ,
      periodicW2pNorm d p (fun x ↦ u_n n x - u_n m x) ≤
        C_est * ((eLpNorm (fun x ↦ g_n n x - g_n m x) p (torusMeasure d)).toReal +
          (eLpNorm (fun x ↦ u_n n x - u_n m x) p (torusMeasure d)).toReal) := fun n m ↦ by
    have hdiff2 : IsPeriodicContDiff 2 (fun x ↦ u_n n x - u_n m x) := (hu2 n).sub (hu2 m)
    have hdiff_lap : periodicWeakLaplacian (fun x ↦ u_n n x - u_n m x) =ᵐ[torusMeasure d]
        fun x ↦ g_n n x - g_n m x := by
      filter_upwards [classicalLaplacian_ae_eq hdiff2] with x hx
      rw [hx, laplacian_sub_of_contDiff (hu2 n).1 (hu2 m).1 x, hlap_eq n, hlap_eq m]
    have hle := hEst (hdiff2.memPeriodicW2p (p := p))
    rwa [eLpNorm_congr_ae hdiff_lap] at hle
  let unLp : ℕ → Lp ℝ p (torusMeasure d) := fun n ↦ (hu_mem n).toLp (u_n n)
  let gnLp : ℕ → Lp (Euc d) p (torusMeasure d) := fun n ↦ (hg_grad_mem n).toLp (∇ (u_n n))
  let HnLp : ℕ → Lp (Fin d → Fin d → ℝ) p (torusMeasure d) := fun n ↦ (hH_mem n).toLp (H_n n)
  have htend_u := tendsto_periodicMollify_seq hp hp_top hu
  have htend_g := tendsto_periodicMollify_seq hp hp_top hg
  have hcauchy_w2p : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      periodicW2pNorm d p (fun x ↦ u_n n x - u_n m x) < ε := fun ε hε ↦ by
    let C₁ : ℝ := max C_est 1
    have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let tol : ℝ≥0∞ := ENNReal.ofReal (ε / (8 * C₁))
    have htol : 0 < tol := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨Nu, hNu⟩ := htend_u tol htol
    obtain ⟨Ng, hNg⟩ := htend_g tol htol
    dsimp only [tol] at hNu hNg
    refine ⟨max Nu Ng, fun n hn m hm ↦ ?_⟩
    have hdu := eLpNorm_mollify_diff_le hp (u_n := u_n) hC₁ hε
      (hNu n ((le_max_left _ _).trans hn)) (hNu m ((le_max_left _ _).trans hm))
    have hdg := eLpNorm_mollify_diff_le hp (u_n := g_n) hC₁ hε
      (hNg n ((le_max_right _ _).trans hn)) (hNg m ((le_max_right _ _).trans hm))
    calc periodicW2pNorm d p (fun x ↦ u_n n x - u_n m x)
        ≤ C_est * ((eLpNorm (fun x ↦ g_n n x - g_n m x) p (torusMeasure d)).toReal +
            (eLpNorm (fun x ↦ u_n n x - u_n m x) p (torusMeasure d)).toReal) :=
          hw2p_diff_bound n m
      _ ≤ C₁ * (ε / (4 * C₁) + ε / (4 * C₁)) := by gcongr; exact le_max_left _ _
      _ = ε / 2 := by field_simp; ring
      _ < ε := half_lt_self hε
  have hcauchy_gn : CauchySeq gnLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_w2p ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hdiff2 : IsPeriodicContDiff 2 (fun x ↦ u_n n x - u_n m x) := (hu2 n).sub (hu2 m)
    have hgrad_ae : periodicWeakGrad (fun x ↦ u_n n x - u_n m x) =ᵐ[torusMeasure d]
        fun x ↦ ∇ (u_n n) x - ∇ (u_n m) x := by
      filter_upwards [classicalGrad_ae_eq (hdiff2.of_le (by norm_num))] with x hx
      rw [hx]
      have hsub_eq : (fun y ↦ u_n n y - u_n m y) = u_n n - u_n m := rfl
      have hf1 := ((hu1 n).1.differentiable one_ne_zero x).hasFDerivAt
      have hf2 := ((hu1 m).1.differentiable one_ne_zero x).hasFDerivAt
      have heq : fderiv ℝ (u_n n - u_n m) x = fderiv ℝ (u_n n) x - fderiv ℝ (u_n m) x :=
        (hf1.sub hf2).fderiv
      simp [hsub_eq, gradient, heq]
    calc dist (gnLp n) (gnLp m)
        = (eLpNorm (fun x ↦ ∇ (u_n n) x - ∇ (u_n m) x) p (torusMeasure d)).toReal :=
          dist_toLp_sub_eq (hg_grad_mem n) (hg_grad_mem m)
      _ = (eLpNorm (periodicWeakGrad (fun x ↦ u_n n x - u_n m x)) p (torusMeasure d)).toReal :=
          congrArg ENNReal.toReal (eLpNorm_congr_ae hgrad_ae.symm)
      _ ≤ periodicW2pNorm d p (fun x ↦ u_n n x - u_n m x) := by
          rw [periodicW2pNorm_def, periodicW1pNorm_def]
          linarith
            [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ u_n n x - u_n m x) p (torusMeasure d)),
            ENNReal.toReal_nonneg
              (a := eLpNorm (periodicWeakHessian (fun x ↦ u_n n x - u_n m x)) p (torusMeasure d))]
      _ < ε := hN n hn m hm
  have hcauchy_Hn : CauchySeq HnLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_w2p ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hdiff2 : IsPeriodicContDiff 2 (fun x ↦ u_n n x - u_n m x) := (hu2 n).sub (hu2 m)
    have hhess_ae : periodicWeakHessian (fun x ↦ u_n n x - u_n m x) =ᵐ[torusMeasure d]
        fun x ↦ H_n n x - H_n m x := by
      filter_upwards [classicalHessian_ae_eq hdiff2] with x hx
      rw [hx]
      ext i j
      have h21 := (IsPeriodicContDiff.partialDeriv_periodic (n := 1)
        (by simpa [show (1 : WithTop ℕ∞) + 1 = 2 by rfl] using hu2 n) i).1
      have h22 := (IsPeriodicContDiff.partialDeriv_periodic (n := 1)
        (by simpa [show (1 : WithTop ℕ∞) + 1 = 2 by rfl] using hu2 m) i).1
      dsimp only [H_n, Pi.sub_apply]
      rw [partialDeriv_sub_of_contDiff (hu1 n).1 (hu1 m).1 i,
        partialDeriv_sub_of_contDiff h21 h22 j]
    calc dist (HnLp n) (HnLp m)
        = (eLpNorm (fun x ↦ H_n n x - H_n m x) p (torusMeasure d)).toReal :=
          dist_toLp_sub_eq (hH_mem n) (hH_mem m)
      _ = (eLpNorm (periodicWeakHessian (fun x ↦ u_n n x - u_n m x)) p
            (torusMeasure d)).toReal :=
          congrArg ENNReal.toReal (eLpNorm_congr_ae hhess_ae.symm)
      _ ≤ periodicW2pNorm d p (fun x ↦ u_n n x - u_n m x) := by
          rw [periodicW2pNorm_def]
          linarith [periodicW1pNorm_nonneg d p (fun x ↦ u_n n x - u_n m x)]
      _ < ε := hN n hn m hm
  obtain ⟨gLim, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_gn
  obtain ⟨HLim, hH_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_Hn
  have hu_lim : Tendsto unLp atTop (𝓝 (hu.toLp u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := htend_u (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [show dist (unLp n) (hu.toLp u) = (eLpNorm (u_n n - u) p (torusMeasure d)).toReal from
      dist_toLp_sub_eq (hu_mem n) hu]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hN n hn)
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    linarith
  have hgLim_int : Integrable (fun x ↦ gLim x) (torusMeasure d) :=
    memLp_one_iff_integrable.mp ((Lp.memLp gLim).mono_exponent hp)
  have hHLim_int : Integrable (fun x ↦ HLim x) (torusMeasure d) :=
    memLp_one_iff_integrable.mp ((Lp.memLp HLim).mono_exponent hp)
  have hweak_g : HasPeriodicWeakGrad u (fun x ↦ gLim x) := by
    refine hasPeriodicWeakGrad_of_forall_partialDeriv hu_int hgLim_int fun φ hφ i ↦ ?_
    have hlim := integral_mul_proj_eq_neg (hφ.partialDeriv_of_one i) (hφ.of_le bot_le)
      (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)
      hu_mem hu_lim hg_grad_mem hg_lim fun n ↦ by
        simp only [ContinuousLinearMap.id_apply, EuclideanSpace.proj, PiLp.proj_apply]
        rw [show (fun x ↦ partialDeriv i φ x * u_n n x) = fun x ↦ u_n n x * partialDeriv i φ x by
          funext x; ring]
        exact (hu1 n).hasPeriodicWeakGrad.integral_mul_partialDeriv hφ i
    simp only [ContinuousLinearMap.id_apply, EuclideanSpace.proj, PiLp.proj_apply] at hlim
    have hL_ae : (fun x ↦ u x * partialDeriv i φ x) =ᵐ[torusMeasure d]
        fun x ↦ partialDeriv i φ x * (hu.toLp u) x :=
      hu.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm]
    rw [setIntegral_unitCube_eq_torus, integral_congr_ae hL_ae,
      ← setIntegral_unitCube_eq_torus, hlim]
  have hweak_H : HasPeriodicWeakHessian u (fun x ↦ gLim x) (fun x ↦ HLim x) := by
    refine hasPeriodicWeakHessian_mk hweak_g hHLim_int fun φ hφ i j ↦ ?_
    have hlim := integral_mul_proj_eq_neg (hφ.partialDeriv_of_one j) (hφ.of_le bot_le)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) (hessEntryCLM i j)
      hg_grad_mem hg_lim hH_mem hH_lim fun n ↦ by
        simp only [EuclideanSpace.proj, PiLp.proj_apply, hessEntryCLM_apply]
        rw [show (fun x ↦ partialDeriv j φ x * (∇ (u_n n) x i)) =
            fun x ↦ (∇ (u_n n) x i) * partialDeriv j φ x by funext x; ring]
        exact (hu2 n).hasPeriodicWeakHessian.integral_mul_partialDeriv hφ i j
    simp only [EuclideanSpace.proj, PiLp.proj_apply, hessEntryCLM_apply] at hlim
    have hcomm : ∫ x in unitCube d, gLim x i * partialDeriv j φ x =
        ∫ x in unitCube d, partialDeriv j φ x * gLim x i :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
    rw [hcomm, hlim]
  have hu_W2p : MemPeriodicW2p p u :=
    memPeriodicW2p_mk (memPeriodicW1p_mk hu (Lp.memLp gLim) hweak_g)
      (Lp.memLp gLim) (Lp.memLp HLim) hweak_H
  refine ⟨hu_W2p, ?_⟩
  have hint_diff : Integrable (fun x ↦ periodicWeakLaplacian u x - g x) (torusMeasure d) :=
    (hu_W2p.memLp_laplacian.mono_exponent hp |> memLp_one_iff_integrable.mp).sub hg_int
  have hae0 := ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero hint_diff fun φ hφ ↦ ?_
  · filter_upwards [hae0] with x hx; exact sub_eq_zero.mp hx
  have hφ2 : IsPeriodicContDiff 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hφ0 : IsPeriodicContDiff 0 φ := hφ.of_le bot_le
  have hint1 : Integrable (fun x ↦ φ x * periodicWeakLaplacian u x) (torusMeasure d) :=
    integrable_periodicContDiff_smul hφ0
      (hu_W2p.memLp_laplacian.mono_exponent hp |> memLp_one_iff_integrable.mp)
  have hint2 : Integrable (fun x ↦ φ x * g x) (torusMeasure d) :=
    integrable_periodicContDiff_smul hφ0 hg_int
  rw [← torusMeasure_eq,
    show (fun x ↦ φ x * (periodicWeakLaplacian u x - g x)) =
      fun x ↦ φ x * periodicWeakLaplacian u x - φ x * g x from funext fun x ↦ by ring,
    integral_sub hint1 hint2, torusMeasure_eq, ← hu_W2p.integral_mul_laplacian hφ2, hweak φ hφ,
    setIntegral_congr_fun (measurableSet_unitCube d) (fun x _ ↦ mul_comm _ _), sub_self]

private lemma laplacian_mul_of_contDiff {d : ℕ} {a φ : Euc d → ℝ}
    (ha : ContDiff ℝ (2 : WithTop ℕ∞) a) (hφ : ContDiff ℝ (2 : WithTop ℕ∞) φ) (x : Euc d) :
    Δ (fun y ↦ a y * φ y) x = a x * Δ φ x + 2 * ⟪∇ a x, ∇ φ x⟫_ℝ + Δ a x * φ x := by
  have hprod : ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦ a y * φ y) := ha.mul hφ
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hprod.contDiffAt),
    laplacian_eq_sum_partialDeriv_of_contDiffAt (hφ.contDiffAt),
    laplacian_eq_sum_partialDeriv_of_contDiffAt (ha.contDiffAt), PiLp.inner_apply]
  have hcoord : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun y ↦ a y * φ y)) x =
        a x * partialDeriv i (partialDeriv i φ) x +
          2 * (partialDeriv i φ x * partialDeriv i a x) +
          partialDeriv i (partialDeriv i a) x * φ x := fun i ↦ by
    have ha1 := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hφ1 := hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hpd1 : partialDeriv i (fun y ↦ a y * φ y) =
        fun y ↦ a y * partialDeriv i φ y + partialDeriv i a y * φ y := by
      funext y
      have hda := (ha1.differentiable one_ne_zero y).hasFDerivAt
      have hdφ := (hφ1.differentiable one_ne_zero y).hasFDerivAt
      have hfun : (fun y ↦ a y * φ y) = a * φ := rfl
      rw [hfun, partialDeriv_apply, (hda.mul hdφ).fderiv, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, partialDeriv_apply, partialDeriv_apply]
      ring
    have hda1 : ContDiff ℝ 1 (partialDeriv i a) :=
      ((ha.fderiv_right (le_refl (2 : WithTop ℕ∞))).clm_apply contDiff_const).of_le le_rfl
    have hdφ1 : ContDiff ℝ 1 (partialDeriv i φ) :=
      ((hφ.fderiv_right (le_refl (2 : WithTop ℕ∞))).clm_apply contDiff_const).of_le le_rfl
    have h1 := ((ha1.differentiable one_ne_zero x).hasFDerivAt.mul
      (hdφ1.differentiable one_ne_zero x).hasFDerivAt).add
      ((hda1.differentiable one_ne_zero x).hasFDerivAt.mul
      (hφ1.differentiable one_ne_zero x).hasFDerivAt)
    have hfun2 : (fun y ↦ a y * partialDeriv i φ y + partialDeriv i a y * φ y) =
        a * partialDeriv i φ + partialDeriv i a * φ := rfl
    rw [hpd1, hfun2, partialDeriv_apply, h1.fderiv, add_apply, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [← partialDeriv_apply]; ring
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [RCLike.inner_apply, conj_trivial, gradient_apply_eq_partialDeriv]

/-- **Remark 2.5 elliptic distributional upgrade (`1 < p < ∞`)**:
If `a ∈ C^2_per` satisfies `a > 0`, and `u, g ∈ L^p(𝕋^d)` satisfy
`∫_Q u Δ(a φ) = ∫_Q g φ` for all `φ ∈ C^∞_per(𝕋^d)`, then
`u ∈ W^{2,p}(𝕋^d)` and `a Δ_w u = g` almost everywhere on `𝕋^d`. -/
theorem memPeriodicW2p_of_div_elliptic_weak {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x : Euc d, 0 < a x) {u g : Euc d → ℝ}
    (hu : MemLp u p (torusMeasure d)) (hg : MemLp g p (torusMeasure d))
    (hweak : ∀ φ : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      ∫ x in unitCube d, u x * Δ (fun y ↦ a y * φ y) x = ∫ x in unitCube d, g x * φ x) :
    MemPeriodicW2p p u ∧ (fun x ↦ a x * periodicWeakLaplacian u x) =ᵐ[torusMeasure d] g := by
  have hp : 1 ≤ p := hp1.le
  have hu_int : Integrable u (torusMeasure d) := memLp_one_iff_integrable.mp (hu.mono_exponent hp)
  have hg_int : Integrable g (torusMeasure d) := memLp_one_iff_integrable.mp (hg.mono_exponent hp)
  have ha0 : IsPeriodicContDiff 0 a := ha.of_le bot_le
  have ha1 : IsPeriodicContDiff 1 a := ha.of_le (by norm_num)
  obtain ⟨c_a, hca_pos, hca⟩ := uniform_pos_min_of_isPeriodicContDiff ha0 ha_pos
  have ha_inv : IsPeriodicContDiff 2 (fun y ↦ (a y)⁻¹) :=
    ⟨ha.1.inv fun x ↦ (ha_pos x).ne', fun x k ↦ by simp [ha.2 x k]⟩
  have hweak_c2 : ∀ φ : Euc d → ℝ, IsPeriodicContDiff 2 φ →
      ∫ x in unitCube d, u x * Δ (fun y ↦ a y * φ y) x = ∫ x in unitCube d, g x * φ x := by
    intro φ hφ
    have hφ0 : IsPeriodicContDiff 0 φ := hφ.of_le bot_le
    have hφ1 : IsPeriodicContDiff 1 φ := hφ.of_le (by norm_num)
    have hprod2 : IsPeriodicContDiff 2 (fun y ↦ a y * φ y) := ha.mul hφ
    obtain ⟨Ma, hMa0, hMa⟩ := ha0.bounded
    obtain ⟨Mga, hMga0, hMga⟩ := ha1.gradient_of_one.bounded
    obtain ⟨Mla, hMla0, hMla⟩ := (IsPeriodicContDiff.laplacian_periodic (n := 0) ha).bounded
    have hu1_n : Integrable (fun x ↦ ‖u x‖) (torusMeasure d) := hu_int.norm
    have hg1_n : Integrable (fun x ↦ ‖g x‖) (torusMeasure d) := hg_int.norm
    let Iu : ℝ := ∫ x in unitCube d, ‖u x‖
    let Ig : ℝ := ∫ x in unitCube d, ‖g x‖
    have hdiff_0 : ∀ ε > 0, ‖(∫ x in unitCube d, u x * Δ (fun y ↦ a y * φ y) x) -
        (∫ x in unitCube d, g x * φ x)‖ ≤ ε := fun ε hε ↦ by
      let Cw : ℝ := max (Iu * (Ma + 2 * Mga + Mla) + Ig) 1
      have hCw : 0 < Cw := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      obtain ⟨δ₁, hδ₁, huc1⟩ :=
        tendsto_periodicMollify_uniform hφ0.1.continuous hφ0.2 (ε / (2 * Cw)) (by positivity)
      obtain ⟨δ₂, hδ₂, huc2⟩ := tendsto_periodicMollify_uniform
        hφ1.gradient_of_one.1.continuous hφ1.gradient_of_one.2 (ε / (2 * Cw)) (by positivity)
      have hφl := IsPeriodicContDiff.laplacian_periodic (n := 0) hφ
      obtain ⟨δ₃, hδ₃, huc3⟩ :=
        tendsto_periodicMollify_uniform hφl.1.continuous hφl.2 (ε / (2 * Cw)) (by positivity)
      let δ := min δ₁ (min δ₂ δ₃) / 2
      have hδ : 0 < δ := by positivity
      have hδ_lt : δ < min δ₁ (min δ₂ δ₃) := half_lt_self (lt_min hδ₁ (lt_min hδ₂ hδ₃))
      have h1 := huc1 δ hδ (hδ_lt.trans_le (min_le_left _ _))
      have h2 := huc2 δ hδ (hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h3 := huc3 δ hδ (hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      let φ_δ := periodicMollify δ hδ φ
      have hφδ_sm : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φ_δ :=
        isPeriodicContDiff_periodicMollify hδ hφ0.integrable
      have hφδ2 : IsPeriodicContDiff 2 φ_δ :=
        hφδ_sm.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      have hgrad_m : ∇ φ_δ = periodicMollify δ hδ (∇ φ) :=
        gradient_periodicMollify_eq hδ hφ1.hasPeriodicWeakGrad
      have hlap_m : Δ φ_δ = periodicMollify δ hδ (Δ φ) :=
        laplacian_periodicMollify_of_contDiff hδ hφ
      have hlhs_d : ‖(∫ x in unitCube d, u x * Δ (fun y ↦ a y * φ_δ y) x) -
          (∫ x in unitCube d, u x * Δ (fun y ↦ a y * φ y) x)‖ ≤
          Iu * (Ma + 2 * Mga + Mla) * (ε / (2 * Cw)) := by
        have hint_δ : Integrable (fun x ↦ u x * Δ (fun y ↦ a y * φ_δ y) x) (torusMeasure d) := by
          simpa only [smul_eq_mul] using integrable_smul_periodicContDiff hu_int
            (IsPeriodicContDiff.laplacian_periodic (n := 0) (ha.mul hφδ2))
        have hint_0 : Integrable (fun x ↦ u x * Δ (fun y ↦ a y * φ y) x) (torusMeasure d) := by
          simpa only [smul_eq_mul] using integrable_smul_periodicContDiff hu_int
            (IsPeriodicContDiff.laplacian_periodic (n := 0) hprod2)
        rw [← torusMeasure_eq, ← integral_sub hint_δ hint_0]
        calc ‖∫ x, u x * Δ (fun y ↦ a y * φ_δ y) x -
              u x * Δ (fun y ↦ a y * φ y) x ∂torusMeasure d‖
            ≤ ∫ x, ‖u x‖ * ((Ma + 2 * Mga + Mla) * (ε / (2 * Cw))) ∂torusMeasure d := by
              refine norm_integral_le_of_norm_le (hu1_n.mul_const _) (ae_of_all _ fun x ↦ ?_)
              rw [← mul_sub, norm_mul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              rw [laplacian_mul_of_contDiff ha.1 hφδ2.1, laplacian_mul_of_contDiff ha.1 hφ.1,
                hgrad_m, hlap_m, show (a x * periodicMollify δ hδ (Δ φ) x +
                    2 * ⟪∇ a x, periodicMollify δ hδ (∇ φ) x⟫_ℝ + Δ a x * φ_δ x) -
                  (a x * Δ φ x + 2 * ⟪∇ a x, ∇ φ x⟫_ℝ + Δ a x * φ x) =
                  a x * (periodicMollify δ hδ (Δ φ) x - Δ φ x) +
                    2 * ⟪∇ a x, periodicMollify δ hδ (∇ φ) x - ∇ φ x⟫_ℝ +
                    Δ a x * (φ_δ x - φ x) from by rw [inner_sub_right]; ring, Real.norm_eq_abs]
              calc |a x * (periodicMollify δ hδ (Δ φ) x - Δ φ x) +
                      2 * ⟪∇ a x, periodicMollify δ hδ (∇ φ) x - ∇ φ x⟫_ℝ +
                      Δ a x * (φ_δ x - φ x)|
                  ≤ |a x * (periodicMollify δ hδ (Δ φ) x - Δ φ x)| +
                      |2 * ⟪∇ a x, periodicMollify δ hδ (∇ φ) x - ∇ φ x⟫_ℝ| +
                      |Δ a x * (φ_δ x - φ x)| :=
                    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
                _ ≤ Ma * (ε / (2 * Cw)) + 2 * (Mga * (ε / (2 * Cw))) + Mla * (ε / (2 * Cw)) := by
                    gcongr
                    · rw [abs_mul]
                      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMa x)
                        (by simpa [Real.norm_eq_abs] using h3 x) (abs_nonneg _) hMa0
                    · rw [abs_mul, abs_two]
                      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul (hMga x) (h2 x) (norm_nonneg _) hMga0)) two_pos.le
                    · rw [abs_mul]
                      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMla x)
                        (by simpa [Real.norm_eq_abs] using h1 x) (abs_nonneg _) hMla0
                _ = (Ma + 2 * Mga + Mla) * (ε / (2 * Cw)) := by ring
          _ = Iu * (Ma + 2 * Mga + Mla) * (ε / (2 * Cw)) := by
              rw [integral_mul_const, torusMeasure_eq]; ring
      have hrhs_d : ‖(∫ x in unitCube d, g x * φ_δ x) - (∫ x in unitCube d, g x * φ x)‖ ≤
          Ig * (ε / (2 * Cw)) := by
        have hg_δ : Integrable (fun x ↦ g x * φ_δ x) (torusMeasure d) := by
          simpa only [smul_eq_mul] using
            integrable_smul_periodicContDiff hg_int (hφδ_sm.of_le bot_le)
        have hg_0 : Integrable (fun x ↦ g x * φ x) (torusMeasure d) := by
          simpa only [smul_eq_mul] using integrable_smul_periodicContDiff hg_int hφ0
        rw [← torusMeasure_eq, ← integral_sub hg_δ hg_0]
        calc ‖∫ x, g x * φ_δ x - g x * φ x ∂torusMeasure d‖
            ≤ ∫ x, ‖g x‖ * (ε / (2 * Cw)) ∂torusMeasure d := by
              refine norm_integral_le_of_norm_le (hg1_n.mul_const _) (ae_of_all _ fun x ↦ ?_)
              rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg _)
          _ = Ig * (ε / (2 * Cw)) := by rw [integral_mul_const, torusMeasure_eq]
      calc ‖(∫ x in unitCube d, u x * Δ (fun y ↦ a y * φ y) x) - (∫ x in unitCube d, g x * φ x)‖
          = ‖((∫ x in unitCube d, u x * Δ (fun y ↦ a y * φ y) x) -
                (∫ x in unitCube d, u x * Δ (fun y ↦ a y * φ_δ y) x)) +
              ((∫ x in unitCube d, g x * φ_δ x) - (∫ x in unitCube d, g x * φ x))‖ := by
              rw [hweak φ_δ hφδ_sm]; congr 1; ring
        _ ≤ Iu * (Ma + 2 * Mga + Mla) * (ε / (2 * Cw)) + Ig * (ε / (2 * Cw)) :=
            (norm_add_le _ _).trans (add_le_add (by rwa [norm_sub_rev]) hrhs_d)
        _ = (Iu * (Ma + 2 * Mga + Mla) + Ig) * (ε / (2 * Cw)) := by ring
        _ ≤ Cw * (ε / (2 * Cw)) := by gcongr; exact le_max_left _ _
        _ = ε / 2 := by field_simp
        _ ≤ ε := half_le_self hε.le
    exact sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by simpa [zero_add] using hdiff_0 ε hε) (norm_nonneg _)
  have hweak_div : ∀ ψ : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      ∫ x in unitCube d, u x * Δ ψ x = ∫ x in unitCube d, (g x / a x) * ψ x := fun ψ hψ ↦ by
    have hψ2 : IsPeriodicContDiff 2 ψ :=
      hψ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    let φ : Euc d → ℝ := fun y ↦ ψ y / a y
    have hφ : IsPeriodicContDiff 2 φ := by
      simpa only [φ, div_eq_mul_inv] using hψ2.mul ha_inv
    have h_eq := hweak_c2 φ hφ
    rw [show (fun y ↦ a y * φ y) = ψ from funext fun y ↦ mul_div_cancel₀ _ (ha_pos y).ne'] at h_eq
    rw [h_eq]
    exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by simp only [φ]; ring
  have hg_div_mem : MemLp (fun y ↦ g y / a y) p (torusMeasure d) := by
    have ha_inv_c : Continuous (fun x ↦ (a x)⁻¹) :=
      ha0.1.continuous.inv₀ fun x ↦ (ha_pos x).ne'
    have hm : AEStronglyMeasurable (fun y ↦ g y / a y) (torusMeasure d) := by
      rw [show (fun y ↦ g y / a y) = g * (fun x ↦ (a x)⁻¹) from
        funext fun y ↦ div_eq_mul_inv _ _]
      exact hg.aestronglyMeasurable.mul ha_inv_c.aestronglyMeasurable
    have hae : ∀ᵐ y ∂torusMeasure d, ‖g y / a y‖ ≤ ‖c_a⁻¹ • g y‖ :=
      ae_of_all _ fun y ↦ by
        rw [div_eq_mul_inv, mul_comm, ← smul_eq_mul, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (ha_pos y).le),
          Real.norm_of_nonneg (inv_nonneg.mpr hca_pos.le)]
        gcongr; exact hca y
    exact (eLpNorm_mono_ae hm hae).trans_lt (hg.const_smul c_a⁻¹).eLpNorm_lt_top
  obtain ⟨hu_W2p, hlap_eq⟩ := memPeriodicW2p_of_weak_laplacian hp1 hp_top hu hg_div_mem hweak_div
  exact ⟨hu_W2p, hlap_eq.mono fun x hx ↦ by
    dsimp only; rw [hx]; exact mul_div_cancel₀ _ (ha_pos x).ne'⟩

end DistributionalUpgrade

end Papers.arxiv_2604_00681
