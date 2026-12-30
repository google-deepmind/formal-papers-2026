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

public import Papers.arxiv_2612_42617.TunedCovarianceConcentration
public import Papers.arxiv_2612_42617.BiasFluctuationScale
public import Papers.arxiv_2612_42617.SpectralBiasRotation
public import Papers.arxiv_2612_42617.CoordinateResolvent

/-!
# Concentration of powers of the resolvent (Lemma E.6)

Factor out the rightmost L before bounding the remainder.
This retains the norm of Lz for arbitrary deterministic vectors.
-/

@[expose] public section

open Matrix MeasureTheory Filter
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- Squared norm in E.6, set to zero outside the comparison event. -/
noncomputable def resolventPowerLoss (K : Covariance p) (r : ℝ) (q : ℕ) (z : Feature p) :
    Design n p → ℝ :=
  let B := whitenedPopulation K r
  let L := r • (regularizedPopulation K r)⁻¹
  let Γ := regularizedDeviation (n := n) K r
  let M := fun X => (1 + Γ X)⁻¹
  {X | ‖Γ X‖ ≤ 1/2}.indicator fun X =>
    ‖ellipsoidImage B (rotateFeature ((M X * L)^q - L^q) z)‖^2

theorem measurable_resolventPowerLoss (K : Covariance p) (r : ℝ) (q : ℕ) (z : Feature p) :
    Measurable (resolventPowerLoss (n := n) K r q z) := by
  let B := whitenedPopulation K r
  let L := r • (regularizedPopulation K r)⁻¹
  have hΓ := continuous_regularizedDeviation (n := n) K r
  have hM : Measurable (fun X : Design n p => (1 + regularizedDeviation K r X)⁻¹) :=
    measurable_matrixInverse.comp (measurable_const.add hΓ.measurable)
  have h : Continuous (fun M : Covariance p =>
      ‖ellipsoidImage B (rotateFeature ((M * L)^q - L^q) z)‖^2) := by
    unfold ellipsoidImage rotateFeature Matrix.mulVec dotProduct
    fun_prop
  exact (h.measurable.comp hM).indicator (measurableSet_le hΓ.norm.measurable measurable_const)

private theorem image_sq_le_linear_remainder {B : Covariance p} (hB : B.PosSemidef)
    (hb : B ≤ 1) (v w : Feature p) {a : ℝ} (ha : ‖v + w‖ ≤ a) :
    ‖ellipsoidImage B v‖^2 ≤ 2 * quadraticLoss B w + 2 * a^2 := by
  have h₁ := quadraticLoss_nonneg (Matrix.le_iff.mp hb) (v + w)
  have h₂ : quadraticLoss B (v + w) ≤ quadraticLoss 1 (v + w) := by
    simpa only [quadraticLoss, sub_mulVec, dotProduct_sub, sub_nonneg] using h₁
  have hone : quadraticLoss 1 (v+w) = ‖v+w‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [quadraticLoss, one_mulVec, dotProduct, pow_two]
  have hs : ‖ellipsoidImage B (v+w)‖^2 ≤ a^2 := by
    rw [norm_sq_ellipsoidImage hB]
    exact h₂.trans (hone.le.trans (pow_le_pow_left₀ (norm_nonneg _) ha 2))
  have htri : ‖ellipsoidImage B v‖ ≤ ‖ellipsoidImage B (v+w)‖ + ‖ellipsoidImage B w‖ := by
    have he : ellipsoidImage B (v+w) - ellipsoidImage B w = ellipsoidImage B v := by
      simp [ellipsoidImage]
    exact he ▸ norm_sub_le (ellipsoidImage B (v+w)) (ellipsoidImage B w)
  rw [← norm_sq_ellipsoidImage hB]
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  nlinarith only [hs, sq_nonneg (‖ellipsoidImage B (v+w)‖ - ‖ellipsoidImage B w‖)]

private theorem resolventPowerLoss_pointwise {K : Covariance p} (hK : K.PosSemidef)
    {r : ℝ} (hr : 0 < r) (k : ℕ) (z : Feature p) (X : Design n p) :
    let B := whitenedPopulation K r
    let L := r • (regularizedPopulation K r)⁻¹
    let G := regularizedDeviation K r X
    let w := rotateFeature L z
    resolventPowerLoss K r (k+1) z X ≤
      2 * quadraticLoss B (rotateFeature (resolventLinearWord L G k) w) +
        2 * (resolventRemainderConstant k)^2 * ‖w‖^2 * ‖G‖^4 := by
  intro B L G w
  let l := rotateFeature (resolventLinearWord L G k) w
  have hB : B.PosSemidef := whitenedPopulation_posSemidef hK r
  let S : Set (Design n p) := {Y | ‖regularizedDeviation K r Y‖ ≤ 1/2}
  by_cases hX : X ∈ S
  · unfold resolventPowerLoss
    rw [Set.indicator_of_mem hX]
    have hnorm : ‖G‖ ≤ 1/2 := hX
    let v := rotateFeature ((((1+G)⁻¹ * L)^(k+1)) - L^(k+1)) z
    have he : ‖v+l‖ ≤ resolventRemainderConstant k * ‖G‖^2 * ‖w‖ :=
      resolventPower_fluctuation_bound hnorm (populationResolvent_norm_le_one hK hr) k z
    have h := image_sq_le_linear_remainder hB (whitenedPopulation_le_one hK hr) v l he
    refine h.trans_eq ?_
    exact congrArg (fun t : ℝ => 2 * quadraticLoss B l + t)
      (show 2 * (resolventRemainderConstant k * ‖G‖^2 * ‖w‖)^2 =
        2 * (resolventRemainderConstant k)^2 * ‖w‖^2 * ‖G‖^4 by ring)
  · unfold resolventPowerLoss
    rw [Set.indicator_of_notMem hX]
    exact add_nonneg (mul_nonneg (by norm_num) (quadraticLoss_nonneg hB l)) (by positivity)

/-- Finite sample comparison with the trace of B² and the fourth moment of Γ.
The expectation includes the good event indicator, even for a singular population. -/
theorem resolventPowerLoss_expectation (hn : 0 < n) {K : Covariance p} (hK : K.PosSemidef)
    {r : ℝ} (hr : 0 < r) (k : ℕ) (z : Feature p)
    (hI : Integrable (fun X => ‖regularizedDeviation K r X‖ ^ 4) (gaussianRows n K)) :
    let B := whitenedPopulation K r
    let L := r • (regularizedPopulation K r)⁻¹
    Integrable (resolventPowerLoss K r (k+1) z) (gaussianRows n K) ∧
    (∫ X, resolventPowerLoss K r (k+1) z X ∂gaussianRows n K) ≤
      (4 * (k+1:ℝ)^2 * ((B*B).trace / n) +
       2 * (resolventRemainderConstant k)^2 *
         (∫ X, ‖regularizedDeviation K r X‖^4 ∂gaussianRows n K)) * ‖rotateFeature L z‖^2 := by
  intro B L
  let μ := gaussianRows n K
  let Γ := regularizedDeviation (n := n) K r
  let w := rotateFeature L z
  let F := fun X => quadraticLoss B (rotateFeature (resolventLinearWord L (Γ X) k) w)
  let V := fun X => ‖Γ X‖^4
  let J := 2 * (resolventRemainderConstant k)^2 * ‖w‖^2
  let g := fun X => 2 * F X + J * V X
  let f := resolventPowerLoss (n := n) K r (k+1) z
  have hf₀ (X) : 0 ≤ f X := by
    unfold f resolventPowerLoss
    apply Set.indicator_nonneg
    intro Y _
    exact sq_nonneg _
  have hfg (X) : f X ≤ g X := resolventPowerLoss_pointwise hK hr k z X
  obtain ⟨hFi,hFm⟩ := expected_resolventLinearWord_bound hn hK hr k w
  change Integrable F μ at hFi
  change (∫ X, F X ∂μ) ≤ ((k+1:ℝ)^2 / n) * (2*(B*B).trace) * ‖w‖^2 at hFm
  change Integrable V μ at hI
  have hgi : Integrable g μ := (hFi.const_mul 2).add (hI.const_mul J)
  have hfi : Integrable f μ :=
    hgi.mono' (measurable_resolventPowerLoss K r (k+1) z).aestronglyMeasurable
      (Eventually.of_forall fun X => by rw [Real.norm_of_nonneg (hf₀ X)]; exact hfg X)
  refine ⟨hfi, (integral_mono hfi hgi hfg).trans ?_⟩
  dsimp only [g]
  rw [integral_add (hFi.const_mul 2) (hI.const_mul J), integral_const_mul, integral_const_mul]
  calc _ ≤ 2 * (((k+1:ℝ)^2 / n) * (2*(B*B).trace) * ‖w‖^2) + J * (∫ X, V X ∂μ) := by gcongr
       _ = _ := by dsimp only [J, V, w, μ, Γ]; ring

/-- Orthogonal changes of basis preserve the normalized covariance up to conjugation. -/
theorem whitenedPopulation_orthogonal (U : Covariance p) (hU : U * Uᵀ = 1)
    {K : Covariance p} (hK : K.PosSemidef) {r : ℝ} (hr : 0 < r) :
    whitenedPopulation (U*K*Uᵀ) r = U * whitenedPopulation K r * Uᵀ := by
  have hUK : (U * K * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hK.mul_mul_conjTranspose_same U
  apply add_right_cancel (b := r • (regularizedPopulation (U*K*Uᵀ) r)⁻¹)
  rw [whitenedPopulation_add_populationResolvent hUK hr,
    ← regularizedPopulation_inv_cfc _ hUK hr, cfc_orthogonal_conjugation U hU hK.isHermitian,
    regularizedPopulation_inv_cfc _ hK hr]
  have he := congrArg (fun A => U * A * Uᵀ) (whitenedPopulation_add_populationResolvent hK hr)
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU] using he.symm

/-- Control the squared trace weights at any regularization above scale s.
Using the effective dimension condition at s covers every measurement variance. -/
theorem trace_sq_whitened_div_le_count {spectra : Set (Fin p → ℝ)}
    {d : Fin p → ℝ} (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) (c : ℝ≥0) {E t₁ s r φ : ℝ}
    (heff : HasEffectiveDimensionBound spectra E t₁) (hE : 0 ≤ E)
    (hs : 0 < s) (hs₁ : s ≤ t₁) (hsr : s ≤ r) (hp : (p : ℝ) / n ≤ φ) :
    let K := observedCovariance (U * diagonal d * Uᵀ) c
    let B := whitenedPopulation K r
    (B*B).trace / n ≤ 2 * (E + φ) *
      ((classEigenvalueCount spectra s : ℝ) / n + ((c : ℝ)/r)^2) := by
  intro K B
  let H := observedCovariance (diagonal d) c
  let T := whitenedPopulation H r
  have hr := hs.trans_le hsr
  have hH : H.PosSemidef := observedCovariance_posSemidef_of_nonneg
    (posSemidef_diagonal_iff.mpr hd) c
  have hB : B = U * T * Uᵀ := by
    dsimp only [B, K]
    rw [observedCovariance_orthogonal U hU]
    exact whitenedPopulation_orthogonal U hU hH hr
  have hUT : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have htrace : (B*B).trace = (T*T).trace := by
    rw [hB, show U*T*Uᵀ*(U*T*Uᵀ) = U*(T*(Uᵀ*U)*T)*Uᵀ by simp only [Matrix.mul_assoc],
      hUT, Matrix.mul_one, trace_mul_cycle, hUT, Matrix.one_mul]
  let η := (classEigenvalueCount spectra s : ℝ) / n
  let x := (c : ℝ) / r
  have hclean : effectiveDimension (diagonal d) r / n ≤ E * η := by
    have h := effectiveDimension_div_le_earlier_count hmem hd (1 : Covariance p)
      (by simp) 0 heff hE hs hs₁ hsr hp
    simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one, observedCovariance,
      isotropicCovariance, NNReal.coe_zero, zero_smul, zero_div, mul_zero, add_zero] using h
  have hφ := (show 0 ≤ (p:ℝ) / n by positivity).trans hp
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  rw [htrace]
  have h := div_le_div_of_nonneg_right (trace_sq_whitened_observed_le d hd c hr)
    (Nat.cast_nonneg n (α := ℝ))
  change (T*T).trace / n ≤ (2 * effectiveDimension (diagonal d) r + 2 * p * x^2) / n at h
  calc _ ≤ 2 * (effectiveDimension (diagonal d) r / n) + 2 * ((p:ℝ)/n) * x^2 :=
         h.trans_eq (by ring)
       _ ≤ 2 * (E * η) + 2 * φ * x^2 := by gcongr
       _ ≤ 2 * (E + φ) * (η + x^2) := by
         nlinarith only [mul_nonneg hE (sq_nonneg x), mul_nonneg hφ hη]

/-- Once the two moment bounds are known, the dependence on the iteration
count is explicit. The vector is unrestricted and can vary with sample size. -/
theorem resolventPowerLoss_of_moments (hn : 0 < n) {K : Covariance p} (hK : K.PosSemidef)
    {r t T C : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) (z : Feature p)
    (htrace : (whitenedPopulation K r * whitenedPopulation K r).trace / n ≤ T * t)
    (hI : Integrable (fun X => ‖regularizedDeviation K r X‖ ^ 4) (gaussianRows n K))
    (hfour : (∫ X, ‖regularizedDeviation K r X‖ ^ 4 ∂gaussianRows n K) ≤ C * t) :
    let L := r • (regularizedPopulation K r)⁻¹
    Integrable (resolventPowerLoss K r q z) (gaussianRows n K) ∧
    (∫ X, resolventPowerLoss K r q z X ∂gaussianRows n K) ≤
      (4 * (q:ℝ)^2 * T + 2 * (resolventRemainderConstant (q-1))^2 * C) *
      t * ‖rotateFeature L z‖^2 := by
  intro L
  cases q with
  | zero => omega
  | succ k =>
    obtain ⟨hi, hm⟩ := resolventPowerLoss_expectation hn hK hr k z hI
    refine ⟨hi, hm.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
    refine (add_le_add (mul_le_mul_of_nonneg_left htrace
      (by positivity : 0 ≤ 4 * (k+1:ℝ)^2)) (mul_le_mul_of_nonneg_left hfour
      (by positivity : 0 ≤ 2 * (resolventRemainderConstant k)^2))).trans_eq ?_
    rw [Nat.succ_sub_one, Nat.cast_succ]
    ring

/-- Lemma E.6 at the clean crossover. A common sample size threshold works
for every spectrum, orientation, measurement variance, iteration count and
deterministic vector. The multiplier depends on the iteration count. -/
theorem tuned_resolventPower_concentration {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {R ν σsq D φ E t₁ : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σsq) (hφ : 0 < φ)
    (hE : 0 ≤ E) (ht₁ : 0 < t₁)
    (hp : ∀ᶠ n in atTop, (dim n : ℝ) / n ≤ φ)
    (hne : ∀ᶠ n in atTop, (spectra n).Nonempty)
    (hd : ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i ∧ d i ≤ D) ∧ ∃ i, 0 < d i)
    (htr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∑ i, d i) / (dim n : ℝ) ≤ ε)
    (heff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁) :
    let t := fun n => cleanCrossoverScale n (spectra n) R ν σsq
    let η := fun n => (classEigenvalueCount (spectra n) (2 * t n) : ℝ) / n
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∃ C : ℕ → ℝ, (∀ q, 1 ≤ q → 0 < C q) ∧
    ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ U : Covariance (dim n), U * Uᵀ = 1 →
      ∀ A : ℝ, A₀ ≤ A → ∀ c : ℝ≥0, ∀ q : ℕ, 1 ≤ q → ∀ z : Feature (dim n),
      let K := observedCovariance (U * diagonal d * Uᵀ) c
      let r := A * max (t n) (c : ℝ)
      let B := whitenedPopulation K r
      let L := r • (regularizedPopulation K r)⁻¹
      let Γ := regularizedDeviation (n := n) K r
      let M := fun X => (1 + Γ X)⁻¹
      let loss := {X | ‖Γ X‖ ≤ 1/2}.indicator fun X =>
        ‖ellipsoidImage B (rotateFeature ((M X * L)^q - L^q) z)‖^2
      0 < r ∧ L = 1 - B ∧ Integrable loss (gaussianRows n K) ∧
      (∫ X, loss X ∂gaussianRows n K) ≤ C q * (η n + ((c : ℝ)/r)^2) * ‖rotateFeature L z‖^2 := by
  intro t η
  obtain ⟨_, _, A₀, hA₀, C₄, hC₄, hcov⟩ :=
    tuned_covariance_concentration hR hν hσ hφ hE ht₁ hp hne hd htr heff
  let C := fun q : ℕ => 4 * (q:ℝ)^2 * (2 * (E+φ)) +
    2 * (resolventRemainderConstant (q-1))^2 * C₄
  refine ⟨A₀, hA₀, C, ?_, ?_⟩
  · intro q hq
    have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
    dsimp only [C]
    positivity
  have hbound : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ D :=
    hd.mono fun _ h d hm => (h d hm).1
  have hex : ∀ᶠ n in atTop, ∃ d ∈ spectra n, ∃ i, 0 < d i := by
    filter_upwards [hne, hd] with n h h'
    obtain ⟨d, hm⟩ := h
    exact ⟨d, hm, (h' d hm).2⟩
  obtain ⟨ht, hlim, _⟩ := crossover_limits_of_vanishingTrace hR hν hσ ht₁ hbound hex hp
    heff (hasVanishingTrace_of_trace_div_dimension hφ hp htr)
  have hscale : Tendsto (fun n => 2 * t n) atTop (𝓝 0) := by simpa using hlim.const_mul 2
  filter_upwards [ht, hp, hbound, heff, eventually_gt_atTop (0:ℕ), hcov,
    hscale.eventually_le_const ht₁] with n ht' hp' hd' he hn hc hs
  intro d hmem U hU A hA c q hq z K r B L Γ M loss
  obtain ⟨hr, _, hi, _, hm⟩ := hc d hmem U hU A hA c
  have hd₀ : ∀ i, 0 ≤ d i := fun i => (hd' d hmem i).1
  have hD : (U * diagonal d * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_diagonal_iff.mpr hd₀).mul_mul_conjTranspose_same U
  have hK : K.PosSemidef := observedCovariance_posSemidef_of_nonneg hD c
  have hsr : 2 * t n ≤ r :=
    mul_le_mul (hA₀.trans hA) (le_max_left ..) ht'.le (by linarith)
  have hT := trace_sq_whitened_div_le_count hmem hd₀ U hU c he hE (mul_pos two_pos ht') hs hsr hp'
  have hL : L = 1 - B := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact whitenedPopulation_add_populationResolvent hK hr
  exact ⟨hr, hL, resolventPowerLoss_of_moments hn hK hr hq z hT hi hm⟩

end Papers.arxiv_2612_42617
