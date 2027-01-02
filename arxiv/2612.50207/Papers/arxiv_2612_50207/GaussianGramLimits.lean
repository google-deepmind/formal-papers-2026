/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GramLawInterface
public import PaperLib.Probability.SpikedSampleCovariance.AsymptoticLimits
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Gaussian feature Gram limits from PaperLib

The spectral inputs are the ordinary Marchenko–Pastur theorem and the isotropic
non-spike eigenvalue limit in Google DeepMind's PaperLib. The latter is applied to
the identity population matrix with zero spikes.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped Topology BoundedContinuousFunction

private noncomputable abbrev arrayLaw : Measure (ℕ × ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

private theorem iidArray :
    ∃ M : ℝ, 0 < M ∧ IsStandardizedFourthMomentIIDArray id arrayLaw M := by
  let γ := gaussianReal 0 1
  let m := ∫ x : ℝ, x^4 ∂γ
  have he (i : ℕ × ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ γ) i
  have h4 : Integrable (fun x : ℝ ↦ x^4) γ :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ ↦ x) (by simp [γ]) 4
  have hint (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ z, f (z (0,0)) ∂arrayLaw) = ∫ x, f x ∂γ := by
    rw [← (he (0,0)).map_eq]
    exact (integral_map (he (0,0)).measurable.aemeasurable hf.aestronglyMeasurable).symm
  refine ⟨|m|+1, by positivity, ?_⟩
  rw [isStandardizedFourthMomentIIDArray_iff]
  refine ⟨iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id), ?_,
    (he (0,0)).integrable_comp_of_integrable (IsGaussian.integrable_id (μ := γ)), ?_, ?_,
    (he (0,0)).integrable_comp_of_integrable h4, ?_⟩
  · intro i
    exact ⟨(he i).measurable.aemeasurable, (he (0,0)).measurable.aemeasurable,
      (he i).map_eq.trans (he (0,0)).map_eq.symm⟩
  · exact (hint id measurable_id).trans integral_id_gaussianReal
  · apply (hint (fun x ↦ x^2) (by fun_prop)).trans
    simpa [γ, variance_id_gaussianReal, integral_id_gaussianReal] using
      (variance_eq_sub (IsGaussian.memLp_two_id (μ := γ))).symm
  · rw [show (∫ z, (id z (0,0))^4 ∂arrayLaw) = m from hint (fun x ↦ x^4) (by fun_prop)]
    linarith [le_abs_self m]

private theorem slice_preserving (q n : ℕ) :
    MeasurePreserving (nestedMatrixSlice id q n) arrayLaw
      (Measure.pi fun _ : Fin q ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let g (i : Fin q × Fin n) := (i.1.val,i.2.val)
  have hg : Function.Injective g := fun i j h ↦ Prod.ext
    (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hr : MeasurePreserving (fun (z : ℕ × ℕ → ℝ) i ↦ z (g i)) arrayLaw
      (Measure.infinitePi fun _ : Fin q × Fin n ↦ gaussianReal 0 1) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj hg⟩
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin q) (Fin n) ℝ)
      (Measure.infinitePi fun _ : Fin q × Fin n ↦ gaussianReal 0 1)
      (Measure.infinitePi fun _ : Fin q ↦ Measure.infinitePi fun _ : Fin n ↦ gaussianReal 0 1) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable,
      Measure.infinitePi_map_curry (fun _ : Fin q ↦ fun _ : Fin n ↦ gaussianReal 0 1)⟩
  have h := hc.comp hr
  simp only [Measure.infinitePi_eq_pi] at h
  have hs : nestedMatrixSlice (id : (ℕ × ℕ → ℝ) → ℕ × ℕ → ℝ) q n =
      (MeasurableEquiv.curry (Fin q) (Fin n) ℝ) ∘ (fun z i ↦ z (g i)) := by
    funext z i j
    exact nestedMatrixSlice_apply id q n z i j
  rw [hs]
  exact h

private theorem featureMeasure_eq {γ : ℝ} (hγ : 0 < γ) :
    marchenkoPasturMeasure γ = positiveFeatureMP γ := by
  rw [marchenkoPasturMeasure_of_pos hγ]
  unfold positiveFeatureMP
  congr 1
  · have he : ENNReal.ofReal (max 0 (1-γ⁻¹)) = ENNReal.ofReal (1-γ⁻¹) := by
      by_cases h : 0 ≤ 1-γ⁻¹
      · rw [max_eq_right h]
      · rw [max_eq_left (le_of_not_ge h), ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
    rw [he]
    rfl
  · rw [← withDensity_indicator measurableSet_Ioo]
    congr 1
    funext s
    by_cases h : s ∈ Ioo ((1-Real.sqrt γ)^2) ((1+Real.sqrt γ)^2) <;>
      simp [marchenkoPasturDensity_def, marchenkoPasturLowerEdge_def,
        marchenkoPasturUpperEdge_def, hγ, h, mul_comm (s - _)]

private theorem identityPopulation (q : ℕ → ℕ) (hq : ∀ k, 0 < q k)
    [∀ k, Nonempty (Fin (q k))] :
    IsIsotropicSpikedPopulation (fun k ↦ (1 : Matrix (Fin (q k)) (Fin (q k)) ℝ))
      1 (Fin.elim0 : Fin 0 → ℝ) := by
  have hone (k : ℕ) (i : Fin (q k)) :
      (Matrix.isHermitian_one (n := Fin (q k)) (α := ℝ)).eigenvalues i = 1 := by
    simpa only [spectrum.one_eq, mem_singleton_iff] using
      (Matrix.isHermitian_one (n := Fin (q k)) (α := ℝ)).eigenvalues_mem_spectrum_real i
  have heig (k j : ℕ) (hj : j < q k) :
      (Matrix.isHermitian_one (n := Fin (q k)) (α := ℝ)).nthEigenvalue j = 1 := by
    let e : Fin (Fintype.card (Fin (q k))) ≃ Fin (q k) :=
      Fintype.equivOfCardEq (Fintype.card_fin _)
    have hj' : j < Fintype.card (Fin (q k)) := by simpa using hj
    rw [Matrix.IsHermitian.nthEigenvalue_of_lt _ hj']
    simpa [Matrix.IsHermitian.eigenvalues, e] using hone k (e ⟨j,hj'⟩)
  have hspec (k : ℕ) :
      (1 : Matrix (Fin (q k)) (Fin (q k)) ℝ).spectralMeasure Matrix.isHermitian_one =
        ⟨Measure.dirac 1, inferInstance⟩ := by
    ext s hs
    simp only [ProbabilityMeasure.coe_mk, Matrix.spectralMeasure_apply _ _ hs,
      Measure.dirac_apply' _ hs, hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hq k).ne')
      (ENNReal.natCast_ne_top _), one_mul]
  have hanti : Antitone (Fin.elim0 : Fin 0 → ℝ) := by intro i; exact i.elim0
  rw [isIsotropicSpikedPopulation_iff, isSpikedPopulation_iff]
  refine ⟨zero_lt_one, ⟨isCompactNonnegProbMeasure_dirac_one, hanti, fun i ↦ i.elim0,
    fun _ ↦ Matrix.PosSemidef.one, ?_, .of_forall fun k ↦ ⟨hq k, fun i ↦ i.elim0⟩, ?_⟩,
    fun _ ↦ Matrix.PosSemidef.one, .of_forall fun k j _ hj ↦ heig k j hj⟩
  · simp only [hspec]
    exact tendsto_const_nhds
  · simp only [heig, hq, upperSupportEdge_dirac]
    exact tendsto_const_nhds

private theorem eigenvalues_eq {q n : ℕ} (Z : Matrix (Fin q) (Fin n) ℝ) :
    (Matrix.isHermitian_sampleCovariance Z).eigenvalues = featureEigenvalues Z := by
  let H (A : {A : Matrix (Fin q) (Fin q) ℝ // A.IsHermitian}) := A.2.eigenvalues
  have hmat : Matrix.sampleCovariance Z = (n : ℝ)⁻¹ • (Z * Zᴴ) := by
    rw [Matrix.sampleCovariance_def, Fintype.card_fin, one_div]
  exact congrArg H (show (⟨_, Matrix.isHermitian_sampleCovariance Z⟩ :
      {A : Matrix (Fin q) (Fin q) ℝ // A.IsHermitian}) =
      ⟨_, (isHermitian_mul_conjTranspose_self Z).smul
        (show IsSelfAdjoint ((n : ℝ)⁻¹) from rfl)⟩ from Subtype.ext hmat)

private theorem measurable_feature {q n : ℕ} (i : Fin q) :
    Measurable (fun Z : Matrix (Fin q) (Fin n) ℝ ↦ featureEigenvalues Z i) := by
  let A (Z : Matrix (Fin q) (Fin n) ℝ) :
      {A : Matrix (Fin q) (Fin q) ℝ // A.IsHermitian} :=
    ⟨Matrix.sampleCovariance Z, Matrix.isHermitian_sampleCovariance Z⟩
  have ha : Continuous A := by
    apply Continuous.subtype_mk
    change Continuous (fun Z : Matrix (Fin q) (Fin n) ℝ ↦ Matrix.sampleCovariance Z)
    simp only [Matrix.sampleCovariance_def]
    fun_prop
  simp_rw [← eigenvalues_eq]
  exact ((continuous_apply i).comp (Matrix.continuous_eigenvalues.comp ha)).measurable

private theorem top_eq {q n : ℕ} (hq : 0 < q) (Z : Matrix (Fin q) (Fin n) ℝ) :
    (Matrix.isHermitian_anisotropicSampleCovariance 1 Z).nthEigenvalue 0 =
      ⨆ j, featureEigenvalues Z j := by
  let : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let h := Matrix.isHermitian_sampleCovariance Z
  have same : Matrix.anisotropicSampleCovariance 1 Z = Matrix.sampleCovariance Z := by
    simp [Matrix.anisotropicSampleCovariance_def]
  rw [Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq _ h (congrArg Matrix.charpoly same) 0,
    h.nthEigenvalue_of_lt (by simpa using hq), ← eigenvalues_eq]
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j₀ : Fin (Fintype.card (Fin q)) := ⟨0, by simpa using hq⟩
  apply le_antisymm
  · exact (show h.eigenvalues (e j₀) = h.eigenvalues₀ j₀ by simp [Matrix.IsHermitian.eigenvalues,e]).symm.le.trans
      (le_ciSup (Set.finite_range _).bddAbove (e j₀))
  · apply ciSup_le
    intro j
    change h.eigenvalues₀ (e.symm j) ≤ h.eigenvalues₀ j₀
    exact h.eigenvalues₀_antitone (Nat.zero_le _)

/-- Simultaneous verification of both ordinary Gram inputs from the two PaperLib laws. -/
theorem standardGaussianFeatureGramLimits : StandardGaussianFeatureGramLimits := by
  intro N q γ hn hq hmono hγ hratio
  let : ∀ k, Nonempty (Fin (q k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hq k)
  have hS : IsMarchenkoPasturSchedule q N γ :=
    (isMarchenkoPasturSchedule_iff ..).2 ⟨hq, hn, hmono.tendsto_atTop, hγ, hratio⟩
  obtain ⟨M,hM,hX⟩ := iidArray
  let Z k := nestedMatrixSlice (id : (ℕ × ℕ → ℝ) → ℕ × ℕ → ℝ) (q k) (N k)
  have hsum := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective hmono.injective
  have hs := isotropicSpiked_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    hS hsum hM (identityPopulation q hq)
    (fun k ↦ hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (q k) (N k))
  have ht := isotropicSpiked_sampleCovariance_tendstoInMeasure_bulk hS hmono hM
    (identityPopulation q hq) hX
  constructor
  · intro t htpos
    have hl := (tendstoInMeasure_iff_norm.mp ht) t htpos
    simp only [one_mul, marchenkoPasturUpperEdge_def, top_eq (hq _), Real.norm_eq_abs] at hl
    convert hl using 2 with k
    exact ((slice_preserving (q k) (N k)).measure_preimage (by
      exact (measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          ((Measurable.iSup fun j ↦ measurable_feature j).sub_const _))).nullMeasurableSet)).symm
  · intro f t htpos
    let S k (Z : Matrix (Fin (q k)) (Fin (N k)) ℝ) :=
      (q k : ℝ)⁻¹ * ∑ j, f (featureEigenvalues Z j)
    have hm (k : ℕ) : Measurable (S k) :=
      measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦
        f.continuous.measurable.comp (measurable_feature j))
    have hc : ∀ᵐ z ∂arrayLaw, Tendsto (fun k ↦ S k (Z k z)) atTop
        (𝓝 (∫ s, f s ∂positiveFeatureMP γ)) := by
      filter_upwards [hs] with z hz
      have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hz f
      have hid {k : ℕ} (A : Matrix (Fin (q k)) (Fin (N k)) ℝ) :
          Matrix.anisotropicSampleCovariance 1 A = Matrix.sampleCovariance A := by
        simp [Matrix.anisotropicSampleCovariance_def]
      have hmeasure : generalizedMarchenkoPasturMeasure γ (Measure.dirac 1) =
          positiveFeatureMP γ := by
        rw [generalizedMarchenkoPasturMeasure_dirac hγ zero_le_one]
        simpa using featureMeasure_eq hγ
      simpa [S, Z, hid, Matrix.integral_spectralMeasure, eigenvalues_eq, hmeasure,
        smul_eq_mul] using hg
    have hlim := tendstoInMeasure_of_tendsto_ae (fun k ↦ (hm k).aestronglyMeasurable.comp_measurable
      (slice_preserving (q k) (N k)).measurable) hc
    have hl := (tendstoInMeasure_iff_norm.mp hlim) t htpos
    simp only [Real.norm_eq_abs] at hl
    convert hl using 2 with k
    exact ((slice_preserving (q k) (N k)).measure_preimage
      (measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((hm k).sub_const _))).nullMeasurableSet).symm

end Papers.arxiv_2612_50207
