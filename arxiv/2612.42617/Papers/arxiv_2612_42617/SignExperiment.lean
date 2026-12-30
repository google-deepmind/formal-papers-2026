/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.MinimaxModel
public import Papers.arxiv_2612_42617.NoiselessMeasurement

/-!
# The fixed covariance Gaussian sign experiments

A vertex of the hypercube specifies one sign per selected eigendirection. All
vertices have the same clean design and observed response variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- A signed coordinate on the active set, extended by zero. -/
def signEntry (T : Finset (Fin p)) (ω : T → Bool) (j : Fin p) : ℝ :=
  if hj : j ∈ T then (if ω ⟨j, hj⟩ then 1 else -1) else 0

private theorem signEntry_sq (T : Finset (Fin p)) (ω : T → Bool) {j : Fin p} (hj : j ∈ T) :
    signEntry T ω j ^ 2 = 1 := by
  cases h : ω ⟨j, hj⟩ <;> norm_num [signEntry, hj, h]

/-- The observed regression coefficient has standardized magnitude h on every
selected coordinate. -/
noncomputable def signCoefficient (d : Fin p → ℝ) (c : ℝ≥0) (T : Finset (Fin p))
    (h : ℝ) (ω : T → Bool) : Feature p :=
  WithLp.toLp 2 fun j => h * signEntry T ω j / √((c : ℝ) + d j)

/-- A latent signal inducing the specified observed coefficient. -/
noncomputable def signSignal (d : Fin p → ℝ) (c : ℝ≥0) (T : Finset (Fin p))
    (h : ℝ) (ω : T → Bool) : Feature p :=
  WithLp.toLp 2 fun j => h * signEntry T ω j * √((c : ℝ) + d j) / d j

/-- The quadratic prediction loss at a sign vertex. -/
noncomputable def signExperimentLoss (d : Fin p → ℝ) (c : ℝ≥0) (T : Finset (Fin p))
    (h : ℝ) (ω : T → Bool) (b : Feature p) : ℝ :=
  quadraticLoss (diagonal (fun j => (c : ℝ) + d j)) (b - signCoefficient d c T h ω)

/-- The observed data law of a sign vertex in the canonical Gaussian latent model. -/
noncomputable def signExperimentLaw (n : ℕ) (d : Fin p → ℝ) (c σ₀sq : ℝ≥0)
    (T : Finset (Fin p)) (h : ℝ) (ω : T → Bool) : Measure (ObservedTraining n p) :=
  observedTrainingLaw (gaussianLatentLaw n (diagonal d) c σ₀sq) (signSignal d c T h ω)

private lemma diagonal_quadratic_eq (s : Fin p → ℝ) (v : Feature p) :
    quadraticLoss (diagonal s) v = ∑ j, s j * (v j) ^ 2 := by
  simp only [quadraticLoss, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by
    ring
private theorem inverse_observed_diagonal (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j)
    {c : ℝ≥0} (hc : 0 < c) :
    (observedCovariance (diagonal d) c)⁻¹ = diagonal (fun j => ((c : ℝ) + d j)⁻¹) := by
  rw [observedCovariance_diagonal]
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  exact mul_inv_cancel₀ (add_pos_of_pos_of_nonneg (show 0 < (c : ℝ) from hc) (hd j)).ne'

private theorem predictiveCoefficient_signSignal (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j)
    {c : ℝ≥0} (hc : 0 < c) (T : Finset (Fin p)) (hpos : ∀ j ∈ T, 0 < d j)
    (h : ℝ) (ω : T → Bool) :
    predictiveCoefficient (diagonal d) c (signSignal d c T h ω) = signCoefficient d c T h ω := by
  ext j
  simp only [predictiveCoefficient, inverse_observed_diagonal d hd hc, diagonal_mul_diagonal,
    mulVec_diagonal, signSignal, signCoefficient, WithLp.ofLp_toLp]
  by_cases hj : j ∈ T
  · have hsj := add_pos_of_pos_of_nonneg (show 0 < (c : ℝ) from hc) (hd j)
    field_simp [(hpos j hj).ne', hsj.ne', (Real.sqrt_pos.mpr hsj).ne']
    rw [Real.sq_sqrt hsj.le]
    ring
  · simp [signEntry, hj]

private theorem signSignal_zero (d : Fin p → ℝ) (T : Finset (Fin p)) (hpos : ∀ j ∈ T, 0 < d j)
    (h : ℝ) (ω : T → Bool) : signSignal d 0 T h ω = signCoefficient d 0 T h ω := by
  ext j
  simp only [signSignal, signCoefficient, WithLp.ofLp_toLp, NNReal.coe_zero, zero_add]
  by_cases hj : j ∈ T
  · field_simp [(hpos j hj).ne', (Real.sqrt_pos.mpr (hpos j hj)).ne']
    rw [Real.sq_sqrt (hpos j hj).le]
  · simp [signEntry, hj]

private theorem noiselessCoefficient_signSignal (d : Fin p → ℝ) (T : Finset (Fin p))
    (hpos : ∀ j ∈ T, 0 < d j) (h : ℝ) (ω : T → Bool) :
    noiselessCoefficient (diagonal d) (signSignal d 0 T h ω) = signCoefficient d 0 T h ω := by
  rw [signSignal_zero d T hpos h ω]
  apply Submodule.starProjection_eq_self_iff.mpr
  refine ⟨WithLp.toLp 2 (fun j => signCoefficient d 0 T h ω j / d j), ?_⟩
  ext j
  change (diagonal d *ᵥ (fun j => signCoefficient d 0 T h ω j / d j)) j = _
  rw [mulVec_diagonal]
  by_cases hj : j ∈ T
  · field_simp [(hpos j hj).ne']
  · simp [signCoefficient, signEntry, hj]

private theorem sourceWeight_antitone {t x ν c : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (hν : 1 ≤ ν) (hc : 0 ≤ c) : (c + x) / x ^ (ν + 1) ≤ (c + t) / t ^ (ν + 1) := by
  have hx := lt_of_lt_of_le ht htx
  have expand (u : ℝ) (hu : 0 < u) :
      (c + u) / u ^ (ν + 1) = c / u ^ (ν + 1) + 1 / u ^ ν := by
    rw [Real.rpow_add hu, Real.rpow_one]
    field_simp [hu.ne', (Real.rpow_pos_of_pos hu ν).ne']
  rw [expand x hx, expand t ht]
  exact add_le_add
    (div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos ht _)
      (Real.rpow_le_rpow ht.le htx (by linarith)))
    (one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht _)
      (Real.rpow_le_rpow ht.le htx (by linarith)))

/-- The source witness in the prescribed basis, prior to taking any supremum. -/
theorem signSignal_sourceWitness {d : Fin p → ℝ}
    (c : ℝ≥0) (T : Finset (Fin p))
    {t ν R h : ℝ} (ht : 0 < t) (hT : ∀ j ∈ T, t ≤ d j) (hν : 1 ≤ ν) (hR : 0 ≤ R)
    (hbudget : (T.card : ℝ) * h ^ 2 * (t + (c : ℝ)) / t ^ (ν + 1) ≤ R ^ 2) (ω : T → Bool) :
    ∃ w : Feature p, ‖w‖ ≤ R ∧ signSignal d c T h ω = diagonalSource d ν w := by
  let θ := signSignal d c T h ω
  let w : Feature p := WithLp.toLp 2 fun j => θ j / d j ^ ((ν - 1) / 2)
  have hθ : θ = diagonalSource d ν w := by
    ext j
    change θ j = d j ^ ((ν - 1) / 2) * (θ j / d j ^ ((ν - 1) / 2))
    by_cases hj : j ∈ T
    · field_simp [(Real.rpow_pos_of_pos (lt_of_lt_of_le ht (hT j hj)) _).ne']
    · simp [θ, signSignal, signEntry, hj]
  have hcoord {j : Fin p} (hj : j ∈ T) :
      (w j) ^ 2 = h ^ 2 * (((c : ℝ) + d j) / (d j) ^ (ν + 1)) := by
    have hdj := lt_of_lt_of_le ht (hT j hj)
    have hs : d j ^ (ν + 1) = (d j) ^ (2 : ℕ) * (d j ^ ((ν - 1) / 2)) ^ (2 : ℕ) := by
      rw [← Real.rpow_mul_natCast hdj.le, ← Real.rpow_natCast (d j) 2, ← Real.rpow_add hdj]
      congr 1
      norm_num
      ring
    simp only [w, θ, signSignal, WithLp.ofLp_toLp, div_pow, mul_pow, signEntry_sq T ω hj,
      mul_one, Real.sq_sqrt (add_nonneg c.coe_nonneg hdj.le), hs]
    ring
  have hw : ‖w‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg w) hR).mp
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ T)
      (fun j _ hj => by simp [w, θ, signSignal, signEntry, hj])]
    calc
      ∑ j ∈ T, (w j) ^ 2 ≤ ∑ _j ∈ T, h ^ 2 * (((c : ℝ) + t) / t ^ (ν + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [hcoord hj]
        exact mul_le_mul_of_nonneg_left (sourceWeight_antitone ht
          (hT j hj) hν c.coe_nonneg) (sq_nonneg _)
      _ = (T.card : ℝ) * h ^ 2 * (t + (c : ℝ)) / t ^ (ν + 1) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ R ^ 2 := hbudget
  exact ⟨w, hw, hθ⟩

/-- Every vertex satisfies the source-ball constraint under the scalar amplitude budget. -/
theorem signSignal_inOrientedSourceBall {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hdmem : d ∈ spectra) (hd : ∀ j, 0 ≤ d j) (c : ℝ≥0) (T : Finset (Fin p))
    {t ν R h : ℝ} (ht : 0 < t) (hT : ∀ j ∈ T, t ≤ d j) (hν : 1 ≤ ν) (hR : 0 ≤ R)
    (hbudget : (T.card : ℝ) * h ^ 2 * (t + (c : ℝ)) / t ^ (ν + 1) ≤ R ^ 2) (ω : T → Bool) :
    InOrientedSourceBall spectra ν R (diagonal d) (signSignal d c T h ω) := by
  obtain ⟨w, hw, hθ⟩ := signSignal_sourceWitness c T ht hT hν hR hbudget ω
  rw [show signSignal d c T h ω = diagonalSource d ν w from hθ]
  exact diagonal_inOrientedSourceBall hdmem hd ν w hw

private theorem signSignal_variance_eq (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j) (c σ₀sq : ℝ≥0)
    (T : Finset (Fin p)) (h : ℝ) (ω ω' : T → Bool) :
    gaussianResponseVariance (diagonal d) c (signSignal d c T h ω) σ₀sq =
      gaussianResponseVariance (diagonal d) c (signSignal d c T h ω') σ₀sq := by
  have hc₀ : 0 ≤ c := bot_le
  rcases hc₀.eq_or_lt with heq | hc
  · subst c
    simp [gaussianResponseVariance]
  simp only [gaussianResponseVariance, measurementLoss, inverse_observed_diagonal d hd hc,
    diagonal_mul_diagonal, diagonal_quadratic_eq]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ T
  · simp only [signSignal, WithLp.ofLp_toLp, div_pow, mul_pow, signEntry_sq T _ hj]
  · simp [signSignal, signEntry, hj]

/-- All sign vertices have the same strictly positive response variance when the clean
response variance is positive, for both noiseless and noisy designs. -/
theorem signExperiment_jointLaw (n : ℕ) (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j)
    (c σ₀sq : ℝ≥0) (T : Finset (Fin p)) (hpos : ∀ j ∈ T, 0 < d j)
    (h : ℝ) (ω : T → Bool) :
    signExperimentLaw n d c σ₀sq T h ω = gaussianRows n (diagonal (fun j => (c : ℝ) + d j)) ⊗ₘ
      gaussianResponseKernel (signCoefficient d c T h ω)
        (gaussianResponseVariance (diagonal d) c (signSignal d c T h (fun _ => true)) σ₀sq) := by
  unfold signExperimentLaw
  have hD := posSemidef_diagonal_iff.mpr hd
  have hc₀ : 0 ≤ c := bot_le
  rcases hc₀.eq_or_lt with heq | hc
  · subst c
    rw [noiselessGaussianTraining_jointLaw hD (gaussianLatentLaw_design ..)
      (gaussianLatentLaw_noise _ _ _ _) (gaussianLatentLaw_indep _ _ _ _),
        noiselessCoefficient_signSignal d T hpos]
    simp [gaussianResponseVariance]
  · rw [gaussianTrainingResponse_jointLaw hD hc (gaussianLatentLaw_design ..)
      (gaussianLatentLaw_noise _ _ _ _) (gaussianLatentLaw_indep _ _ _ _),
        observedCovariance_diagonal,
      predictiveCoefficient_signSignal d hd hc T hpos, signSignal_variance_eq d hd c σ₀sq T h ω]

instance signExperimentLaw_isProbabilityMeasure (d : Fin p → ℝ) (c σ₀sq : ℝ≥0)
    (T : Finset (Fin p)) (h : ℝ) (ω : T → Bool) :
    IsProbabilityMeasure (signExperimentLaw n d c σ₀sq T h ω) := by
  unfold signExperimentLaw observedTrainingLaw
  apply (Measure.isProbabilityMeasure_map_iff _).mpr inferInstance
  unfold observation trainingCovariates trainingResponse predict dotProduct
  fun_prop

private theorem neighboring_quadraticLoss (d : Fin p → ℝ) (c : ℝ≥0) (T : Finset (Fin p))
    (hpos : ∀ j ∈ T, 0 < d j) (h : ℝ) (ω : T → Bool) (i : T) :
    quadraticLoss (diagonal (fun j => (c : ℝ) + d j))
      (signCoefficient d c T h (Function.update ω i (!(ω i))) - signCoefficient d c T h ω) =
      4 * h ^ 2 := by
  rw [diagonal_quadratic_eq, Finset.sum_eq_single i.val]
  · have hs := add_pos_of_nonneg_of_pos c.coe_nonneg (hpos i.val i.property)
    have he (e : ℝ) (hsgn : e ^ 2 = 1) :
        ((c : ℝ) + d i) * (-(h * e) / √((c : ℝ) + d i) - h * e / √((c : ℝ) + d i)) ^ 2 =
          4 * h ^ 2 := by
      field_simp [(Real.sqrt_pos.mpr hs).ne']
      rw [Real.sq_sqrt hs.le]
      linear_combination 4 * ((c : ℝ) + d i) * h ^ 2 * hsgn
    cases hi : ω i <;>
      simpa [signCoefficient, signEntry, i.property, hi] using
        (he (if ω i then 1 else -1) (by simp [hi]))
  · intro j _ hji
    by_cases hj : j ∈ T
    · have hne : (⟨j, hj⟩ : T) ≠ i := fun he => hji (congrArg Subtype.val he)
      simp [signCoefficient, signEntry, hj, Function.update_of_ne hne]
    · simp [signCoefficient, signEntry, hj]
  · simp

/-- Changing any one sign costs at most 1/8 nats in joint KL under the scalar noise budget. -/
theorem signExperiment_neighbor_klDiv (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j)
    (c : ℝ≥0) {σ₀sq : ℝ≥0} (hσ : 0 < σ₀sq)
    (T : Finset (Fin p)) (hpos : ∀ j ∈ T, 0 < d j) (h : ℝ)
    (hbudget : 2 * (n : ℝ) * h ^ 2 / (σ₀sq : ℝ) ≤ 1 / 8)
    (ω : T → Bool) (i : T) :
    klDiv (signExperimentLaw n d c σ₀sq T h (Function.update ω i (!(ω i))))
      (signExperimentLaw n d c σ₀sq T h ω) ≤ ENNReal.ofReal (1 / 8) := by
  let v := gaussianResponseVariance (diagonal d) c (signSignal d c T h (fun _ => true)) σ₀sq
  have hv : σ₀sq ≤ v := le_add_of_nonneg_right bot_le
  have hdiag := posSemidef_diagonal_iff.mpr (fun j => add_nonneg c.coe_nonneg (hd j))
  rw [signExperiment_jointLaw n d hd c σ₀sq T hpos, signExperiment_jointLaw n d hd c σ₀sq T hpos,
    klDiv_gaussianExperiments_sameDesign hdiag _ _ (lt_of_lt_of_le hσ hv),
    neighboring_quadraticLoss d c T hpos]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 2 * (n : ℝ) * h ^ 2 / (v : ℝ) := by ring
    _ ≤ 2 * (n : ℝ) * h ^ 2 / (σ₀sq : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hσ hv
    _ ≤ _ := hbudget

/-- Charging h² on each wrongly decoded sign gives a pointwise lower bound on quadratic loss. -/
theorem signExperiment_wrongSigns_le (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j) (c : ℝ≥0)
    (T : Finset (Fin p)) (hpos : ∀ j ∈ T, 0 < d j) {h : ℝ} (hh : 0 ≤ h)
    (ω : T → Bool) (b : Feature p) :
    h ^ 2 * (∑ i : T, if decide (0 ≤ b i.val) = ω i then (0 : ℝ) else 1) ≤
      signExperimentLoss d c T h ω b := by
  rw [Finset.mul_sum, signExperimentLoss, diagonal_quadratic_eq]
  let cost := fun j : Fin p => ((c : ℝ) + d j) * ((b - signCoefficient d c T h ω) j) ^ 2
  calc
    _ ≤ ∑ i : T, cost i.val := by
      apply Finset.sum_le_sum
      intro i _
      have hs := add_pos_of_nonneg_of_pos c.coe_nonneg (hpos i.val i.property)
      have ha : 0 ≤ h / √((c : ℝ) + d i) := div_nonneg hh (Real.sqrt_nonneg _)
      have hid : ((c : ℝ) + d i) * (h / √((c : ℝ) + d i)) ^ 2 = h ^ 2 := by
        rw [div_pow, Real.sq_sqrt hs.le]
        field_simp
      by_cases he : decide (0 ≤ b i.val) = ω i
      · simp only [he, ite_true, mul_zero]
        exact mul_nonneg hs.le (sq_nonneg _)
      · simp only [ite_eq_right he, mul_one, cost]
        rw [← hid]
        apply mul_le_mul_of_nonneg_left _ hs.le
        cases hi : ω i
        · have hb : 0 ≤ b i.val := by simpa [hi] using he
          simp only [PiLp.sub_apply, signCoefficient, signEntry,
            i.property, dite_true, hi,
            Bool.false_eq_true, ite_false, mul_neg, mul_one]
          rw [neg_div, sub_neg_eq_add]
          exact pow_le_pow_left₀ ha (le_add_of_nonneg_left hb) 2
        · have hb : b i.val < 0 := by simpa [hi] using he
          simp only [PiLp.sub_apply, signCoefficient, signEntry,
            i.property, dite_true, hi, ite_true, mul_one]
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hb.le ha, sq_nonneg (b i.val)]
    _ = ∑ j ∈ T, cost j := by rw [← Finset.attach_eq_univ, Finset.sum_attach]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun j _ _ => mul_nonneg (add_nonneg c.coe_nonneg (hd j)) (sq_nonneg _))

/-- Sign loss is the learning loss in the diagonal Gaussian experiment. -/
theorem signExperimentRisk_eq_model {d : Fin p → ℝ} (hd : ∀ j, 0 ≤ d j)
    (c σ₀sq : ℝ≥0) (T : Finset (Fin p)) (hpos : ∀ j ∈ T, 0 < d j) (h : ℝ)
    (ω : T → Bool) (fit : ObservedTraining n p → Feature p) :
    (∫⁻ s, ENNReal.ofReal (signExperimentLoss d c T h ω (fit s))
      ∂signExperimentLaw n d c σ₀sq T h ω)
      = modelLearningRisk (signExperimentLaw n d c σ₀sq T h ω) (diagonal d) c
          (signSignal d c T h ω) fit := by
  have hc₀ : 0 ≤ c := bot_le
  rcases hc₀.eq_or_lt with heq | hc
  · subst c
    simp only [modelLearningRisk_zero _ (posSemidef_diagonal_iff.mpr hd),
      noiselessCoefficient_signSignal d T hpos, signExperimentLoss, NNReal.coe_zero, zero_add]
  · simp only [modelLearningRisk_of_pos _ _ hc, learningRisk, observedCovariance_diagonal,
      predictiveCoefficient_signSignal d hd hc T hpos, signExperimentLoss, signExperimentLaw]

/-- The risk of each sign vertex is bounded above by the model's worst-case learning risk. -/
theorem signExperimentRisk_le_worstLearningRisk {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hdmem : d ∈ spectra) (hd : ∀ j, 0 ≤ d j) (c σ₀sq : ℝ≥0) (T : Finset (Fin p))
    {t ν R h : ℝ} (ht : 0 < t) (hT : ∀ j ∈ T, t ≤ d j) (hν : 1 ≤ ν) (hR : 0 ≤ R)
    (hbudget : (T.card : ℝ) * h ^ 2 * (t + (c : ℝ)) / t ^ (ν + 1) ≤ R ^ 2)
    (ω : T → Bool) (fit : ObservedTraining n p → Feature p) :
    (∫⁻ s, ENNReal.ofReal (signExperimentLoss d c T h ω (fit s))
      ∂signExperimentLaw n d c σ₀sq T h ω)
      ≤ worstLearningRisk spectra ν R c σ₀sq fit := by
  have hpos := fun j (hj : j ∈ T) => lt_of_lt_of_le ht (hT j hj)
  rw [signExperimentRisk_eq_model hd c σ₀sq T hpos]
  exact modelLearningRisk_le_worstLearningRisk
    (signSignal_inOrientedSourceBall hdmem hd c T ht hT hν hR hbudget ω)
    (gaussianLatentLaw_admissible n (diagonal d) c σ₀sq) fit

end Papers.arxiv_2612_42617
