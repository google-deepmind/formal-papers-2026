/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianCenteringContrast
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

/-! # Almost sure positive definiteness of Gaussian sample Gram matrices -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory WithLp Module Set Filter
open scoped RealInnerProductSpace

variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A Gaussian with positive definite covariance gives zero mass to every proper
linear subspace: any nonzero normal has a nondegenerate real Gaussian projection. -/
private theorem gaussian_ae_notMem_submodule (μ : E) (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (W : Submodule ℝ E) (hW : W ≠ ⊤) :
    ∀ᵐ z ∂multivariateGaussian μ S, z ∉ W := by
  let ν := multivariateGaussian μ S
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (W.orthogonal_eq_bot_iff.not.mpr hW)
  let L := innerSL ℝ w
  have hv : Var[L; ν] = w ⬝ᵥ (S *ᵥ w) :=
    (covarianceBilin_self (μ := ν) IsGaussian.memLp_two_id w).symm.trans
      (covarianceBilin_multivariateGaussian hS.posSemidef w w)
  have hw' : ofLp w ≠ 0 := by simpa using hw0
  have hpos : 0 < Var[L; ν] := by
    rw [hv]
    simpa using hS.dotProduct_mulVec_pos hw'
  have hab := gaussianReal_absolutelyContinuous (ν[L]) (Real.toNNReal_pos.mpr hpos).ne'
  have hnull : ∀ᵐ t ∂gaussianReal (ν[L]) (Var[L; ν]).toNNReal, t ≠ 0 :=
    compl_mem_ae_iff.mpr (hab (measure_singleton (0 : ℝ)))
  have hl : HasLaw L (gaussianReal (ν[L]) (Var[L; ν]).toNNReal) ν :=
    ⟨L.continuous.aemeasurable, IsGaussian.map_eq_gaussianReal L⟩
  have hne := (hl.ae_iff (p := fun t ↦ t ≠ 0) (by fun_prop)).mpr hnull
  filter_upwards [hne] with z hz hzW
  exact hz (Submodule.inner_left_of_mem_orthogonal hzW hw)

/-- Under the product row law, each successive row avoids the span of its predecessors
until their number reaches the dimension. -/
private theorem independent_rows_ae (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : ∀ W : Submodule ℝ E, W ≠ ⊤ → ∀ᵐ x ∂ν, x ∉ W) (m : ℕ) (hm : m ≤ d) :
    ∀ᵐ t ∂Measure.pi (fun _ : Fin m ↦ ν), LinearIndependent ℝ t := by
  induction m with
  | zero => exact ae_of_all _ fun _ ↦ linearIndependent_empty_type
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ E) 0
    let πm := Measure.pi fun _ : Fin m ↦ ν
    have hs : MeasurableSet {z : E × (Fin m → E) | LinearIndependent ℝ (e.symm z)} :=
      e.symm.measurable isOpen_setOfPred_linearIndependent.measurableSet
    have hp : ∀ᵐ z ∂ν.prod πm, LinearIndependent ℝ (e.symm z) := by
      apply (Measure.ae_prod_iff_ae_ae hs).mpr
      apply (Measure.ae_ae_comm (p := fun x t ↦ LinearIndependent ℝ (e.symm (x,t))) hs).mpr
      filter_upwards [ih (by omega)] with t ht
      let W := Submodule.span ℝ (range t)
      have hW : W ≠ ⊤ := by
        intro heq
        have h := finrank_le_of_span_eq_top heq
        simp only [finrank_euclideanSpace_fin, Fintype.card_fin] at h
        omega
      filter_upwards [hν W hW] with x hx
      change LinearIndependent ℝ ((0 : Fin (m+1)).insertNth x t)
      rw [Fin.insertNth_zero']
      exact linearIndependent_finCons.mpr ⟨ht, hx⟩
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ ν) 0
    have h := he.quasiMeasurePreserving.tendsto_ae hp
    change ∀ᵐ t ∂Measure.pi (fun _ : Fin (m+1) ↦ ν), LinearIndependent ℝ (e.symm (e t)) at h
    simpa only [MeasurableEquiv.symm_apply_apply] using h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem empty_gram_posDef (Z : Matrix (Fin n) (Fin 0) ℝ) :
    (empiricalGram Z).PosDef := by
  have h : empiricalGram Z = 1 := Subsingleton.elim _ _
  rw [h]
  exact PosDef.one

/-- Independent Gaussian rows with a common positive definite covariance span the feature
space almost surely as soon as there are at least as many rows as features. -/
theorem gaussian_empiricalGram_posDef_ae
    (R : Fin n → Ω → E) (μ : E) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P) (hd : d ≤ n) :
    ∀ᵐ ω ∂P, (empiricalGram (rowData R ω)).PosDef := by
  by_cases hd0 : d = 0
  · subst d
    exact ae_of_all _ fun ω ↦ empty_gram_posDef _
  have hn : 0 < n := by omega
  let f := Fin.castLEEmb hd
  let ν := multivariateGaussian μ S
  have hj := (hi.precomp f.injective).hasLaw_pi (fun i ↦ hlaw (f i))
  have hli := (hj.ae_iff (p := fun t ↦ LinearIndependent ℝ t)
    (measurableSet_setOfPred.mp isOpen_setOfPred_linearIndependent.measurableSet)).mpr
    (independent_rows_ae ν (gaussian_ae_notMem_submodule μ S hS) d le_rfl)
  filter_upwards [hli] with ω hω
  let Z := rowData R ω
  let D := Z.submatrix f id
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toLinearEquiv
  have hD : IsUnit D := linearIndependent_row_iff_isUnit.mp
    ((e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)).mpr hω)
  have hinj : Function.Injective Z.mulVec := by
    intro x y heq
    apply (mulVec_injective_iff_isUnit.mpr hD)
    exact funext fun i ↦ congrFun heq (f i)
  have hg := (PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef).conjTranspose_mul_mul_same hinj
  have ht : (Zᵀ * Z).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using hg
  exact ht.smul (inv_pos.mpr (Nat.cast_pos.mpr hn) : 0 < (n : ℝ)⁻¹)

/-- Subtracting the population mean gives the centered multivariate Gaussian law. -/
theorem gaussian_shift_to_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    MeasurePreserving (fun x : EuclideanSpace ℝ ι ↦ x - μ)
      (multivariateGaussian μ S) (multivariateGaussian 0 S) := by
  refine ⟨by fun_prop, ?_⟩
  rw [multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop), multivariateGaussian]
  simp [Function.comp_def]

/-- Subtracting the known mean preserves the exact full-rank threshold. -/
theorem gaussian_knownMean_gram_posDef_ae
    (R : Fin n → Ω → E) (μ : E) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P) (hd : d ≤ n) :
    ∀ᵐ ω ∂P, (empiricalGram (rowData (fun i ω ↦ R i ω - μ) ω)).PosDef :=
  gaussian_empiricalGram_posDef_ae _ 0 S hS
    (hi.comp (fun _ x ↦ x - μ) (fun _ ↦ by fun_prop))
    (fun i ↦ (gaussian_shift_to_zero μ S).fun_comp_hasLaw (hlaw i)) hd

/-- Centering leaves n−1 independent Gaussian contrasts, with the original divisor n. -/
theorem gaussian_sampleCentered_gram_posDef_ae
    (R : Fin n → Ω → E) (μ : E) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P) (hd : d ≤ n - 1) :
    ∀ᵐ ω ∂P, (empiricalGram (sampleCenter n * rowData R ω)).PosDef := by
  by_cases hd0 : d = 0
  · subst d
    exact ae_of_all _ fun _ ↦ empty_gram_posDef _
  cases n with
  | zero => omega
  | succ m =>
    have hm : d ≤ m := by omega
    have hm0 : 0 < m := by omega
    let _ := hi.isProbabilityMeasure
    obtain ⟨O,hO⟩ := exists_centeringContrast m
    obtain ⟨hi',hl'⟩ := hO.independent_gaussianContrastRows R μ S hS.posSemidef hi hlaw
    filter_upwards [gaussian_empiricalGram_posDef_ae _ 0 S hS hi' hl' hm] with ω hω
    rw [hO.empiricalGram_eq hm0]
    exact hω.smul (by positivity)

private theorem dim_le_of_scaled_scatter_posDef (Z : Matrix (Fin n) (Fin d) ℝ) {c : ℝ}
    (h : (c • (Zᵀ * Z)).PosDef) : d ≤ n := by
  have hi : Function.Injective Z.mulVecLin := by
    intro x y heq
    apply h.mulVec_injective
    simp only [smul_mulVec, ← mulVec_mulVec]
    rw [show Z *ᵥ x = Z *ᵥ y from heq]
  simpa using Z.mulVecLin.finrank_le_finrank_of_injective hi

/-- The two sample-size thresholds are necessary for every data matrix. -/
theorem gram_posDef_dimension_bounds (Z : Matrix (Fin n) (Fin d) ℝ) :
    ((empiricalGram Z).PosDef → d ≤ n) ∧
      ((empiricalGram (sampleCenter n * Z)).PosDef → d ≤ n - 1) := by
  refine ⟨fun h ↦ dim_le_of_scaled_scatter_posDef Z h, ?_⟩
  cases n with
  | zero => exact fun h ↦ dim_le_of_scaled_scatter_posDef _ h
  | succ m =>
    obtain ⟨O, hO⟩ := exists_centeringContrast m
    intro h
    unfold empiricalGram at h
    rw [hO.scatter_eq Z] at h
    exact dim_le_of_scaled_scatter_posDef (Oᵀ * Z) h

/-- The continuous linear map that selects coordinates according to f. -/
abbrev selectCoords {ι κ : Type*} (f : κ → ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ PiLp.proj 2 (fun _ : ι ↦ ℝ) (f j))

/-- Coordinate selection sends a Gaussian row law to the corresponding marginal. The proof
follows mathlib's `measurePreserving_restrict₂_multivariateGaussian` for a coordinate map
between finite index sets. -/
theorem gaussian_coordinate_law {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : κ → ι) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    MeasurePreserving (selectCoords f) (multivariateGaussian μ S)
      (multivariateGaussian (selectCoords f μ) (S.submatrix f f)) := by
  let L := selectCoords f
  refine ⟨L.continuous.measurable, IsGaussian.ext ?_ ?_⟩
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian]
    exact IsGaussian.integrable_id
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun κ ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · have he (k : κ) : (fun x ↦ ⟪(EuclideanSpace.basisFun (κ) ℝ).toBasis k, x⟫) ∘
          selectCoords f = fun x ↦ x (f k) := by
        ext x
        simp [PiLp.inner_apply, selectCoords]
      simp_rw [he, covariance_eval_multivariateGaussian hS,
        covarianceBilin_multivariateGaussian (hS.submatrix f)]
      simp
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact L.continuous.aemeasurable
    · exact IsGaussian.memLp_two_id

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "F" => EuclideanSpace ℝ I

/-- Both known-mean marginal Gram matrices are positive definite on the same probability-one
event. The joint covariance is allowed to be singular. -/
theorem gaussian_knownMean_marginalGrams_posDef_ae
    (R : Fin n → Ω → F) (μ : F) (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (hX : S.toBlocks₁₁.PosDef) (hY : S.toBlocks₂₂.PosDef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P)
    (hd : max p q ≤ n) :
    let Z := rowData (fun i ω ↦ R i ω - μ)
    ∀ᵐ ω ∂P, (empiricalGram (Z ω)).toBlocks₁₁.PosDef ∧ (empiricalGram (Z ω)).toBlocks₂₂.PosDef := by
  intro Z
  have hview {k : ℕ} (f : Fin k → I) (h : (S.submatrix f f).PosDef) (hk : k ≤ n) :=
    gaussian_knownMean_gram_posDef_ae _ (selectCoords f μ) _ h
      (hi.comp (fun _ ↦ selectCoords f) (fun _ ↦ (selectCoords f).continuous.measurable))
      (fun i ↦ (gaussian_coordinate_law f μ S hS).fun_comp_hasLaw (hlaw i)) hk
  exact (hview Sum.inl hX (le_trans (le_max_left _ _) hd)).and
    (hview Sum.inr hY (le_trans (le_max_right _ _) hd))

/-- The analogous joint event for the two sample-centered marginal Gram matrices has
probability one when each view has at most n−1 features. -/
theorem gaussian_sampleCentered_marginalGrams_posDef_ae
    (R : Fin n → Ω → F) (μ : F) (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (hX : S.toBlocks₁₁.PosDef) (hY : S.toBlocks₂₂.PosDef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P)
    (hd : max p q ≤ n - 1) :
    let Z := fun ω ↦ sampleCenter n * rowData R ω
    ∀ᵐ ω ∂P, (empiricalGram (Z ω)).toBlocks₁₁.PosDef ∧ (empiricalGram (Z ω)).toBlocks₂₂.PosDef := by
  intro Z
  have hview {k : ℕ} (f : Fin k → I) (h : (S.submatrix f f).PosDef) (hk : k ≤ n - 1) :=
    gaussian_sampleCentered_gram_posDef_ae _ (selectCoords f μ) _ h
      (hi.comp (fun _ ↦ selectCoords f) (fun _ ↦ (selectCoords f).continuous.measurable))
      (fun i ↦ (gaussian_coordinate_law f μ S hS).fun_comp_hasLaw (hlaw i)) hk
  exact (hview Sum.inl hX (le_trans (le_max_left _ _) hd)).and
    (hview Sum.inr hY (le_trans (le_max_right _ _) hd))

end Papers.arxiv_2612_50207
