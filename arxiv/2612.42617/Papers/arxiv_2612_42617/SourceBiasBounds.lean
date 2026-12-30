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

public import Papers.arxiv_2612_42617.GeneralMinimax
public import Papers.arxiv_2612_42617.EffectiveDimension
public import Papers.arxiv_2612_42617.SpectralFilter

/-! # Bias sums for the latent source ball

We keep the latent coefficient as the noiseless representative, including on the
kernel of the clean covariance. The finite maximum in the perturbation rate is
zero for an empty spectrum. -/

@[expose] public section

open Matrix
open scoped NNReal ENNReal

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- The observed coefficient induced by a latent source witness. -/
noncomputable def sourceObserved (d : Fin p → ℝ) (c ν : ℝ) (w : Feature p) : Feature p :=
  WithLp.toLp 2 (fun i => (if c = 0 then 1 else d i / (d i + c)) * diagonalSource d ν w i)

@[simp] theorem sourceObserved_zero (d : Fin p → ℝ) (ν : ℝ) (w : Feature p) :
    sourceObserved d 0 ν w = diagonalSource d ν w := by
  ext i
  simp [sourceObserved]

theorem sourceObserved_eq_predictive (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) {c : ℝ≥0}
    (hc : 0 < c) (ν : ℝ) (w : Feature p) :
    sourceObserved d c ν w = predictiveCoefficient (diagonal d) c (diagonalSource d ν w) := by
  have hc' : 0 < (c : ℝ) := hc
  have hCov : observedCovariance (diagonal d) c = diagonal (fun i => d i + (c : ℝ)) := by
    simp [observedCovariance, isotropicCovariance, ← diagonal_one, ← diagonal_smul, diagonal_add]
  have hi : (diagonal (fun i => d i + (c : ℝ)))⁻¹ = diagonal (fun i => (d i + (c : ℝ))⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (by linarith [hd i])
  ext i
  simp [predictiveCoefficient, hCov, hi, sourceObserved, hc'.ne', diagonal_mul_diagonal,
    mulVec_diagonal, div_eq_mul_inv, mul_comm]

/-- Population residual and the localized Euclidean norm in the resolvent expansion. -/
noncomputable def sourcePopulationBias (q : ℕ) (d : Fin p → ℝ) (c r : ℝ) (β : Feature p) : ℝ :=
  ∑ i, ((d i + c) * β i ^ 2) * ((r / (d i + c + r)) ^ q) ^ 2

/-- The squared norm of the coefficient localized at regularization level r. -/
noncomputable def sourceLocalizedNorm (d : Fin p → ℝ) (c r : ℝ) (β : Feature p) : ℝ :=
  ∑ i, r ^ 2 * β i ^ 2 / (d i + c + r)

/-- The largest coordinate cost entering the orientation-free upper rate. -/
noncomputable def perturbationMaximum (d : Fin p → ℝ) (c ν : ℝ) : ℝ≥0 :=
  Finset.univ.sup (fun i => Real.toNNReal (c ^ 2 * d i ^ (ν + 1) / (d i + c) ^ 3))

/-- The maximal coordinate cost scaled by the squared radius of the source ball. -/
noncomputable def sourcePerturbationRate (d : Fin p → ℝ) (c ν R : ℝ) : ℝ :=
  R ^ 2 * (perturbationMaximum d c ν : ℝ)

private theorem coe_coordinate_le_max (d : Fin p → ℝ) (c ν : ℝ) (i : Fin p) :
    c ^ 2 * d i ^ (ν + 1) / (d i + c) ^ 3 ≤ (perturbationMaximum d c ν : ℝ) := by
  refine (Real.le_coe_toNNReal _).trans ?_
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j => Real.toNNReal
    (c ^ 2 * d j ^ (ν + 1) / (d j + c) ^ 3)) (Finset.mem_univ i))

private theorem source_sq (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) {c ν : ℝ} (hc : 0 ≤ c)
    (hν : 1 ≤ ν) (w : Feature p) (i : Fin p) :
    (d i + c) ^ 2 * (sourceObserved d c ν w i) ^ 2 = d i ^ (ν + 1) * w i ^ 2 ∧
    (sourceObserved d c ν w i) ^ 2 ≤ d i ^ (ν - 1) * w i ^ 2 := by
  let a := if c = 0 then (1 : ℝ) else d i / (d i + c)
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    dsimp [a]
    split_ifs with h
    · norm_num
    · have hpos := lt_of_le_of_ne hc (Ne.symm h)
      exact ⟨div_nonneg (hd i) (by linarith [hd i]), (div_le_one (by linarith [hd i])).2
        (by linarith)⟩
  have he : (d i + c) * a = d i := by
    dsimp [a]
    split_ifs with h
    · simp [h]
    · have hpos := lt_of_le_of_ne hc (Ne.symm h)
      field_simp [show d i + c ≠ 0 by linarith [hd i]]
  have htheta : (diagonalSource d ν w i) ^ 2 = d i ^ (ν - 1) * w i ^ 2 := by
    simp only [diagonalSource, WithLp.ofLp_toLp, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hd i)]
    norm_num
  have hpow : d i ^ 2 * d i ^ (ν - 1) = d i ^ (ν + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (hd i) (by norm_num) (by linarith)]
    congr 1
    push_cast
    ring
  change (d i + c)^2 * (a * diagonalSource d ν w i)^2 = _ ∧ (a * diagonalSource d ν w i)^2 ≤ _
  rw [mul_pow, ← mul_assoc, ← mul_pow, he, htheta, ← mul_assoc, hpow]
  exact ⟨rfl, by
    exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (hd i) _) (sq_nonneg _))
      (by
        nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)])⟩
private theorem source_sum_le (w : Feature p) {R M : ℝ} (hw : ‖w‖ ≤ R) (hM : 0 ≤ M)
    (a : Fin p → ℝ) (ha : ∀ i, a i ≤ M * w i ^ 2) : ∑ i, a i ≤ M * R ^ 2 := by
  calc
    _ ≤ ∑ i, M * w i ^ 2 := Finset.sum_le_sum fun i _ => ha i
    _ = M * ‖w‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    _ ≤ M * R ^ 2 := by gcongr

/-- At zero measurement variance this bound also allows arbitrary source mass on a
null coordinate. -/
theorem sourceObserved_norm_sq_le (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) {D c ν R : ℝ}
    (hD : ∀ i, d i ≤ D) (hc : 0 ≤ c) (hν : 1 ≤ ν) (w : Feature p) (hw : ‖w‖ ≤ R) :
    ‖sourceObserved d c ν w‖ ^ 2 ≤ (max 0 D) ^ (ν-1) * R ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply source_sum_le w hw (Real.rpow_nonneg (le_max_left ..) _)
  intro i
  refine (source_sq d hd hc hν w i).2.trans ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hd i) ((hD i).trans
    (le_max_right ..)) (by linarith)) (sq_nonneg _)

theorem sourceLocalizedNorm_le_norm (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 < r) (β : Feature p) :
    sourceLocalizedNorm d c r β ≤ r * ‖β‖ ^ 2 := by
  rw [sourceLocalizedNorm, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [div_le_iff₀ (by linarith [hd i])]
  nlinarith [mul_nonneg (mul_nonneg hr.le (sq_nonneg (β i))) (add_nonneg (hd i) hc)]

theorem sourceLocalizedNorm_measurement_bound (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {c r ν R : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hν : 1 ≤ ν) (w : Feature p) (hw : ‖w‖ ≤ R) :
    (c / r) ^ 2 * sourceLocalizedNorm d c r (sourceObserved d c ν w) ≤
      sourcePerturbationRate d c ν R := by
  rw [sourceLocalizedNorm, Finset.mul_sum, sourcePerturbationRate, mul_comm (R^2)]
  apply source_sum_le w hw (by positivity)
  intro i
  let s := d i + c
  let β := sourceObserved d c ν w i
  have hs : 0 ≤ s := add_nonneg (hd i) hc
  have hsr : 0 < s+r := by linarith
  have he : s^2*β^2 = d i ^ (ν+1)*w i^2 := (source_sq d hd hc hν w i).1
  have hm := coe_coordinate_le_max d c ν i
  change (c/r)^2 * (r^2*β^2/(s+r)) ≤ _
  calc
    _ = c^2*β^2/(s+r) := by field_simp
    _ ≤ (c^2 * d i^(ν+1)/s^3) * w i^2 := by
      by_cases hz : s = 0
      · have : c = 0 := by dsimp [s] at hz; linarith [hd i]
        simp [this]
      · have hs₀ := lt_of_le_of_ne hs (Ne.symm hz)
        calc
          _ ≤ c^2*β^2/s := div_le_div_of_nonneg_left (by positivity) hs₀ (by linarith)
          _ = _ := by
            rw [div_mul_eq_mul_div]; field_simp; nlinarith [congrArg (fun x : ℝ => c^2 * x) he]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)

/-- Qualification gives a clean-scale bound for every c, including equality 2q = ν. -/
theorem sourcePopulationBias_clean_bound (q : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {c r ν R : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hν : 1 ≤ ν) (hq : ν ≤ 2 * (q : ℝ))
    (w : Feature p) (hw : ‖w‖ ≤ R) :
    sourcePopulationBias q d c r (sourceObserved d c ν w) ≤ r^ν * R^2 := by
  apply source_sum_le w hw (Real.rpow_nonneg hr.le _)
  intro i
  let s := d i + c
  let β := sourceObserved d c ν w i
  let h := (r/(s+r))^q
  have hs : 0 ≤ s := add_nonneg (hd i) hc
  have he : s^2*β^2 = d i ^ (ν+1)*w i^2 := (source_sq d hd hc hν w i).1
  have hqual : s^ν * h^2 ≤ r^ν := by
    simpa [h, iteratedTikhonovResponse] using iteratedTikhonov_qualification q hr hs
      (by linarith) hq
  have hsβ : s*β^2 ≤ s^ν*w i^2 := by
    by_cases hz : s = 0
    · simp [hz, Real.zero_rpow (show ν ≠ 0 by linarith)]
    · have hs₀ := lt_of_le_of_ne hs (Ne.symm hz)
      apply (mul_le_mul_iff_right₀ hs₀).mp
      rw [show s * (s*β^2) = s^2*β^2 by ring, he, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [show s*s^ν = s^(ν+1) by rw [Real.rpow_add_one hs₀.ne']; ring]
      exact Real.rpow_le_rpow (hd i) (by dsimp [s]; linarith) (by linarith)
  change (s*β^2)*h^2 ≤ _
  calc
    _ ≤ (s^ν*w i^2)*h^2 := mul_le_mul_of_nonneg_right hsβ (sq_nonneg _)
    _ = (s^ν*h^2)*w i^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hqual (sq_nonneg _)

/-- At r = A c, one filter iteration already supplies the two powers of c
in the perturbation rate. No upper bound on ν is needed for this comparison. -/
theorem sourcePopulationBias_measurement_bound {q : ℕ} (hq : 0 < q) (d : Fin p → ℝ)
    (hd : ∀ i, 0 ≤ d i) {c A ν R : ℝ} (hc : 0 < c) (hA : 0 < A) (hν : 1 ≤ ν)
    (w : Feature p) (hw : ‖w‖ ≤ R) :
    sourcePopulationBias q d c (A*c) (sourceObserved d c ν w) ≤ A^2 *
      sourcePerturbationRate d c ν R := by
  let M := (perturbationMaximum d c ν : ℝ)
  have hM : 0 ≤ M := NNReal.coe_nonneg _
  rw [sourcePerturbationRate, mul_comm (R^2), ← mul_assoc]
  apply source_sum_le w hw (mul_nonneg (sq_nonneg _) hM)
  intro i
  let s := d i+c
  let r := A*c
  let β := sourceObserved d c ν w i
  have hs : 0 < s := add_pos_of_nonneg_of_pos (hd i) hc
  have hr : 0 < r := mul_pos hA hc
  have hratio₀ : 0 ≤ r/(s+r) := div_nonneg hr.le (by linarith)
  have hratio₁ : r/(s+r) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hratio : (r/(s+r))^q ≤ r/s := (pow_le_of_le_one hratio₀ hratio₁ hq.ne').trans
    (div_le_div_of_nonneg_left hr.le hs (by linarith))
  have he : s^2*β^2 = d i ^ (ν+1)*w i^2 := (source_sq d hd hc.le hν w i).1
  change (s*β^2)*((r/(s+r))^q)^2 ≤ _
  calc
    _ ≤ (s*β^2)*(r/s)^2 := by gcongr
    _ = A^2 * (c^2*d i^(ν+1)/s^3) * w i^2 := by
      dsimp only [r]
      field_simp
      nlinarith [congrArg (fun x : ℝ => A^2*c^2*x) he]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (coe_coordinate_le_max d c ν i) (sq_nonneg _)

/-- A positive clean crossover always supplies a single admissible spectrum and
threshold attaining, up to a numerical factor, the noisy structured source term
at the crossover. This covers jumps and a class with no limiting spectrum. -/
theorem exists_structuredRateAt_of_cleanCrossover {spectra : Set (Fin p → ℝ)}
    (hne : spectra.Nonempty) {t ν R : ℝ} (c σsq : ℝ≥0) (hν : 0 ≤ ν)
    (ht : 0 < t) (htdef : t = cleanCrossoverScale n spectra R ν σsq) :
    ∃ d ∈ spectra, ∃ s : ℝ, 0 < s ∧
      R^2 * t^(ν+1)/(t+c) ≤ (2:ℝ)^(ν+1) * structuredRateAt n d c σsq ν R s := by
  let T := {s : ℝ | 0 < s ∧ R^2 * s^ν ≤ (σsq : ℝ) * classEigenvalueCount spectra s / n}
  change t = sSup T at htdef
  have hT : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at htdef
    linarith
  have hB : BddAbove T := by
    by_contra h
    rw [csSup_of_not_bddAbove h, Real.sSup_empty] at htdef
    linarith
  obtain ⟨s, hsT, hst⟩ := exists_lt_of_lt_csSup hT (show t/2 < sSup T by rw [← htdef]; linarith)
  have hst' : s ≤ t := htdef ▸ le_csSup hB hsT
  obtain ⟨hs, hbudget⟩ := hsT
  let counts := (fun d => eigenvalueCountAt d s) '' spectra
  have hcount : BddAbove counts := by
    refine ⟨p, ?_⟩
    rintro _ ⟨d, _, rfl⟩
    exact (Finset.card_filter_le ..).trans_eq (by simp)
  obtain ⟨d, hmem, hmax⟩ := Nat.sSup_mem (hne.image (fun d => eigenvalueCountAt d s)) hcount
  have hsc : 0 < s+c := add_pos_of_pos_of_nonneg hs c.val_nonneg
  have hsource : R^2*s^(ν+1)/(s+c) ≤ R^2*s^ν := by
    rw [Real.rpow_add_one hs.ne', div_le_iff₀ hsc]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right c.val_nonneg) (by positivity)
  have hval : structuredRateAt n d c σsq ν R s = R^2*s^(ν+1)/(s+c) := by
    apply min_eq_left
    change _ ≤ (σsq : ℝ) * eigenvalueCountAt d s / n
    change eigenvalueCountAt d s = classEigenvalueCount spectra s at hmax
    rw [hmax]
    exact hsource.trans hbudget
  refine ⟨d, hmem, s, hs, ?_⟩
  rw [hval]
  have hscale : t^(ν+1) ≤ (2:ℝ)^(ν+1)*s^(ν+1) := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le]
    exact Real.rpow_le_rpow ht.le (by linarith) (by linarith)
  calc
    _ ≤ R^2*((2:ℝ)^(ν+1)*s^(ν+1))/(s+c) := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hscale (sq_nonneg _)) hsc
        (by linarith)
    _ = _ := by ring

/-- When c ≤ t the crossover witness controls t^ν at an explicit constant. -/
theorem exists_structuredRateAt_clean_scale {spectra : Set (Fin p → ℝ)}
    (hne : spectra.Nonempty) {t ν R : ℝ} (c σsq : ℝ≥0) (hν : 0 ≤ ν)
    (ht : 0 < t) (htdef : t = cleanCrossoverScale n spectra R ν σsq) (hc : (c : ℝ) ≤ t) :
    ∃ d ∈ spectra, ∃ s : ℝ, 0 < s ∧
      R^2*t^ν ≤ (2*(2:ℝ)^(ν+1)) * structuredRateAt n d c σsq ν R s := by
  obtain ⟨d, hmem, s, hs, h⟩ := exists_structuredRateAt_of_cleanCrossover hne c σsq hν ht htdef
  refine ⟨d, hmem, s, hs, ?_⟩
  have hsource : R^2*t^ν ≤ 2*(R^2*t^(ν+1)/(t+c)) := by
    rw [← mul_div_assoc]
    rw [le_div_iff₀ (show 0 < t + (c : ℝ) from add_pos_of_pos_of_nonneg ht c.val_nonneg),
      Real.rpow_add_one ht.ne']
    calc _ ≤ (R^2*t^ν)*(2*t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
         _ = _ := by ring
  linarith [mul_assoc 2 ((2:ℝ)^(ν+1)) (structuredRateAt n d c σsq ν R s)]

/-- Supremum of the structured rate over the covariance class and positive thresholds. -/
noncomputable def classStructuredRate (n : ℕ) (spectra : Set (Fin p → ℝ)) (c σsq : ℝ≥0)
    (ν R : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ d ∈ spectra, ∃ t : ℝ, 0 < t ∧ v = structuredRateAt n d c σsq ν R t}

theorem structuredRateAt_le_classStructuredRate {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (c σsq : ℝ≥0) (ν R : ℝ) {s : ℝ} (hs : 0 < s) :
    structuredRateAt n d c σsq ν R s ≤ classStructuredRate n spectra c σsq ν R := by
  unfold classStructuredRate
  refine le_csSup ?_ ⟨d, hmem, s, hs, rfl⟩
  refine ⟨(σsq : ℝ) * (p : ℝ) / n, ?_⟩
  rintro _ ⟨d, _, s, _, rfl⟩
  refine (min_le_right _ _).trans ?_
  have hcount : eigenvalueCountAt d s ≤ p := (Finset.card_filter_le ..).trans_eq (by simp)
  change (σsq : ℝ) * (eigenvalueCountAt d s : ℝ) / n ≤ _
  gcongr

theorem crossover_source_le_classStructuredRate {spectra : Set (Fin p → ℝ)}
    (hne : spectra.Nonempty) {t ν R : ℝ} (c σsq : ℝ≥0) (hν : 0 ≤ ν)
    (ht : 0 < t) (htdef : t = cleanCrossoverScale n spectra R ν σsq) :
    R^2 * t^(ν+1)/(t+c) ≤ (2:ℝ)^(ν+1) * classStructuredRate n spectra c σsq ν R := by
  obtain ⟨d, hmem, s, hs, h⟩ := exists_structuredRateAt_of_cleanCrossover hne c σsq hν ht htdef
  exact h.trans (mul_le_mul_of_nonneg_left
    (structuredRateAt_le_classStructuredRate hmem c σsq ν R hs)
    (by positivity))

theorem crossover_clean_le_classStructuredRate {spectra : Set (Fin p → ℝ)}
    (hne : spectra.Nonempty) {t ν R : ℝ} (c σsq : ℝ≥0) (hν : 0 ≤ ν)
    (ht : 0 < t) (htdef : t = cleanCrossoverScale n spectra R ν σsq) (hc : (c : ℝ) ≤ t) :
    R^2*t^ν ≤ (2*(2:ℝ)^(ν+1)) * classStructuredRate n spectra c σsq ν R := by
  obtain ⟨d, hmem, s, hs, h⟩ := exists_structuredRateAt_clean_scale hne c σsq hν ht htdef hc
  exact h.trans (mul_le_mul_of_nonneg_left
    (structuredRateAt_le_classStructuredRate hmem c σsq ν R hs)
    (by positivity))

/-- At the noise tuning the unscaled localized norm also costs at most the perturbation rate. -/
theorem sourceLocalizedNorm_at_measurement (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {c A ν R : ℝ} (hc : 0 < c) (hA : 0 < A) (hν : 1 ≤ ν) (w : Feature p) (hw : ‖w‖ ≤ R) :
    sourceLocalizedNorm d c (A*c) (sourceObserved d c ν w) ≤
      A^2*sourcePerturbationRate d c ν R := by
  have hu := sourceLocalizedNorm_measurement_bound d hd hc.le (mul_pos hA hc) hν w hw
  have h := mul_le_mul_of_nonneg_left hu (sq_nonneg A)
  rwa [← mul_assoc, ← mul_pow, show A*(c/(A*c)) = 1 by
    field_simp, one_pow, one_mul] at h
theorem classStructuredRate_nonneg {spectra : Set (Fin p → ℝ)} (hne : spectra.Nonempty)
    (c σsq : ℝ≥0) (ν R : ℝ) : 0 ≤ classStructuredRate n spectra c σsq ν R := by
  obtain ⟨d, hmem⟩ := hne
  apply le_trans _ (structuredRateAt_le_classStructuredRate hmem c σsq ν R (s := 1) one_pos)
  unfold structuredRateAt
  positivity

/-- Both deterministic quantities needed after integration, at the class tuning.
The constants depend only on the fixed source, spectrum and tuning bounds.
The regularization cap can be taken to be one once the tuning tends to zero. -/
theorem sourceBias_sums_at_class_tuning {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) {D : ℝ} (hD : ∀ i, d i ≤ D)
    {t A Λ ν R : ℝ} (c σsq : ℝ≥0) (hσ : 0 < σsq) (ht : 0 < t)
    (htdef : t = cleanCrossoverScale n spectra R ν σsq) (hA : 0 < A)
    (hcap : A * max t (c : ℝ) ≤ Λ) (hν : 1 ≤ ν) {q : ℕ} (hq : ν ≤ 2 * (q : ℝ))
    (w : Feature p) (hw : ‖w‖ ≤ R) (hη : (classEigenvalueCount spectra (2 * t) : ℝ) / n ≤ 1) :
    let β := sourceObserved d c ν w
    let r := A * max t (c : ℝ)
    let η := (classEigenvalueCount spectra (2*t) : ℝ)/n
    let S := classStructuredRate n spectra c σsq ν R
    let P := sourcePerturbationRate d c ν R
    let K := 2*(2:ℝ)^(ν+1)
    let N := (max 0 D)^(ν-1)*R^2
    sourcePopulationBias q d c r β ≤ A^ν*K*S + A^2*P ∧
    (η+((c:ℝ)/r)^2)*sourceLocalizedNorm d c r β ≤
      ((2:ℝ)^ν/(σsq:ℝ) * Λ * N * K)*S + (A^2+1)*P := by
  intro β r η S P K N
  have hne : spectra.Nonempty := ⟨d, hmem⟩
  have hν₀ : 0 ≤ ν := by linarith
  have hr : 0 < r := mul_pos hA (lt_max_of_lt_left ht)
  have hΛ := hr.trans_le hcap
  have hS : 0 ≤ S := classStructuredRate_nonneg hne c σsq ν R
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg R) (NNReal.coe_nonneg _)
  have hN : 0 ≤ N := mul_nonneg (Real.rpow_nonneg (le_max_left ..) _) (sq_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hη₀ : 0 ≤ η := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hq₀ : 0 < q := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hq
    norm_num at hq
    linarith
  have hloc₀ : 0 ≤ sourceLocalizedNorm d c r β :=
    Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg _))
      (add_nonneg (add_nonneg (hd i) c.val_nonneg) hr.le)
  have hlocP := sourceLocalizedNorm_measurement_bound d hd c.val_nonneg hr hν w hw
  change ((c:ℝ)/r)^2 * sourceLocalizedNorm d c r β ≤ P at hlocP
  rw [add_mul]
  by_cases hc : (c:ℝ) ≤ t
  · have hscale : r = A*t := congrArg (A * ·) (max_eq_left hc)
    have hclean : R^2*t^ν ≤ K*S := crossover_clean_le_classStructuredRate hne c σsq hν₀ ht htdef hc
    constructor
    · have hpop := sourcePopulationBias_clean_bound q d hd c.val_nonneg hr hν hq w hw
      change sourcePopulationBias q d c r β ≤ r^ν*R^2 at hpop
      calc
        _ ≤ r^ν*R^2 := hpop
        _ = A^ν*(R^2*t^ν) := by rw [hscale, Real.mul_rpow hA.le ht.le]; ring
        _ ≤ A^ν*(K*S) := mul_le_mul_of_nonneg_left hclean (Real.rpow_nonneg hA.le _)
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg A) hP]
    · have hloc : sourceLocalizedNorm d c r β ≤ Λ * N :=
        (sourceLocalizedNorm_le_norm d hd c.val_nonneg hr β).trans
          (mul_le_mul hcap (sourceObserved_norm_sq_le d hd hD c.val_nonneg hν w hw)
            (sq_nonneg _) hΛ.le)
      have hηs : η ≤ (2:ℝ)^ν/(σsq:ℝ) * (K*S) := by
        have h₁ := (cleanCrossover_countRatio_lt htdef ht (show 0 < (σsq : ℝ) from hσ)).le
        change η ≤ R^2*(2:ℝ)^ν/(σsq:ℝ)*t^ν at h₁
        calc _ ≤ R^2*(2:ℝ)^ν/(σsq:ℝ)*t^ν := h₁
             _ = (2:ℝ)^ν/(σsq:ℝ) * (R^2*t^ν) := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left hclean (by positivity)
      have hbound := mul_le_mul hηs hloc hloc₀
        (mul_nonneg (by positivity) (mul_nonneg hK hS))
      calc
        _ ≤ ((2:ℝ)^ν/(σsq:ℝ)*(K*S))*(Λ*N) + P := add_le_add hbound hlocP
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg A) hP]
  · have hct : t < (c:ℝ) := lt_of_not_ge hc
    have hc₀ := ht.trans hct
    have hscale : r = A*(c:ℝ) := congrArg (A * ·) (max_eq_right hct.le)
    constructor
    · have hp := sourcePopulationBias_measurement_bound hq₀ d hd hc₀ hA hν w hw
      rw [hscale]
      exact hp.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg hA.le _) hK) hS))
    · have hloc : sourceLocalizedNorm d c r β ≤ A^2*P := by
        rw [hscale]; exact sourceLocalizedNorm_at_measurement d hd hc₀ hA hν w hw
      have hpart := (mul_le_of_le_one_left hloc₀ hη).trans hloc
      calc
        _ ≤ A^2*P + P := add_le_add hpart hlocP
        _ ≤ _ := by
          have : 0 ≤ ((2:ℝ)^ν/(σsq:ℝ) * Λ * N * K)*S := by positivity
          linarith [add_mul (A^2) 1 P]

/-- The inverse-population norm multiplying the squared cutoff is uniformly
bounded by the exact perturbation rate. Real division gives the canonical
zero contribution on a zero coordinate when c = 0. -/
theorem sourceCutoff_measurement_bound (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {c ν R : ℝ} (hc : 0 ≤ c) (hν : 1 ≤ ν) (w : Feature p) (hw : ‖w‖ ≤ R) :
    (∑ i, c^2*(sourceObserved d c ν w i)^2/(d i+c)) ≤ sourcePerturbationRate d c ν R := by
  rw [sourcePerturbationRate, mul_comm (R^2)]
  apply source_sum_le w hw (NNReal.coe_nonneg _)
  intro i
  let s := d i+c
  let β := sourceObserved d c ν w i
  have he : s^2*β^2 = d i^(ν+1)*w i^2 := (source_sq d hd hc hν w i).1
  change c^2*β^2/s ≤ _
  calc
    _ = (c^2 * d i^(ν+1)/s^3)*w i^2 := by
      by_cases hz : s = 0
      · simp [hz]
      · rw [div_mul_eq_mul_div]
        field_simp
        nlinarith [congrArg (fun x : ℝ => c^2*x) he]
    _ ≤ _ := mul_le_mul_of_nonneg_right (coe_coordinate_le_max d c ν i) (sq_nonneg _)

end Papers.arxiv_2612_42617
