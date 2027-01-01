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

public import Papers.arxiv_2612_42617.InstanceBiasSums
public import Papers.arxiv_2612_42617.InstanceLatentBound
public import Papers.arxiv_2612_42617.CrossoverLatentRate
public import Papers.arxiv_2612_42617.PolynomialRegularity
public import Papers.arxiv_2612_42617.LatentComplexity

/-! # Instance sum bounds (Lemma F.3) -/

@[expose] public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The two sums in the paper, expressed with the population bias and localized norm
used in the risk estimates. The iteration count is a natural number. -/
theorem instance_sums_eq (q : ℕ) (d : Fin p → ℝ) (c r : ℝ) (β : Feature p) :
    sourcePopulationBias q d c r β =
      ∑ i, (c + d i) * (β i)^2 * (r / (c + d i + r))^(2*q) ∧
    sourceLocalizedNorm d c r β =
      ∑ i, r^2 * (β i)^2 / (c + d i + r) := by
  simp only [sourcePopulationBias, sourceLocalizedNorm, add_comm c, mul_comm 2 q, pow_mul, and_self]

/-- The canonical representative agrees with the earlier one in the bias sum.
For the localized sum it removes a nonnegative null-space contribution at c = 0. -/
theorem canonical_instance_sums (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    (θ : Feature p) (q : ℕ) {r : ℝ} (hr : 0 < r) :
    let β := canonicalPredictiveCoefficient (diagonal d) c θ
    let b := sourceObserved d c 1 θ
    sourcePopulationBias q d c r β = sourcePopulationBias q d c r b ∧
    sourceLocalizedNorm d c r β ≤ sourceLocalizedNorm d c r b := by
  have h := canonical_source_sums d hd c 1 θ q hr
  simp only [diagonalSource_one] at h
  dsimp only
  refine ⟨h.1, ?_⟩
  rw [h.2]
  apply le_add_of_nonneg_right
  split
  · exact mul_nonneg hr.le (Finset.sum_nonneg fun i _ => by split <;> positivity)
  · exact le_rfl

/-- Both localized inequalities hold at every positive regularization level. -/
theorem instance_localized_bounds (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (θ : Feature p)
    (c : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    let β := canonicalPredictiveCoefficient (diagonal d) c θ
    sourceLocalizedNorm d c r β ≤ r * ‖θ‖^2 ∧
    (c : ℝ)^2 / r^2 * sourceLocalizedNorm d c r β ≤ instancePerturbationRate d θ c := by
  have h := (canonical_instance_sums d hd c θ 1 hr).2
  obtain ⟨hn, hw⟩ := instanceLocalizedNorm_bounds d hd θ c hr
  refine ⟨h.trans hn, ?_⟩
  rw [← div_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans hw

/-- At the measurement scale, a single comparison bounds both sums, for every
signal and every positive iteration count. No crossover restriction enters. -/
theorem instance_measurement_sums {q : ℕ} (hq : 0 < q) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) {c : ℝ≥0} (hc : 0 < c) {A : ℝ} (hA : 0 < A) :
    let β := canonicalPredictiveCoefficient (diagonal d) c θ
    sourcePopulationBias q d c (A*c) β ≤ sourceLocalizedNorm d c (A*c) β ∧
    sourceLocalizedNorm d c (A*c) β ≤ A^2 * instancePerturbationRate d θ c := by
  have hr := mul_pos hA (NNReal.coe_pos.mpr hc)
  exact ⟨populationBias_le_localizedNorm hq d hd c hr _,
    (canonical_instance_sums d hd c θ q hr).2.trans (instanceBias_at_measurement hq d hd θ hc hA).2⟩

/-- A bound on the signal energy in each band [x,2x] using just the upper
source inequality on the regular range and the norm bound outside it. -/
theorem instance_energy_band {d : Fin p → ℝ} {θ : Feature p} {ν H B L t₁ x : ℝ}
    (hν : 1 ≤ ν) (hL : 0 ≤ L) (hH : 0 ≤ H) (ht₁ : 0 < t₁) (hθ : ‖θ‖ ≤ B)
    (hu : ∀ i, 0 < d i → d i ≤ t₁ → d i * (θ i) ^ 2 ≤ H * d i ^ ν / eigenvalueCountAt d (d i))
    (hscale : HasScaleRegularity {d} L t₁) (hx : 0 < x)
    (S : Finset (Fin p)) (hS : ∀ i ∈ S, x ≤ d i ∧ d i ≤ 2 * x) :
    ∑ i ∈ S, d i * (θ i)^2 ≤ (2*L*H + t₁^(1-ν)*B^2) * (2*x)^ν := by
  have hpow : 0 ≤ (2*x)^ν := by positivity
  rcases le_total (2*x) t₁ with hsmall | hlarge
  · have hcount := dyadicBand_invCount_le hscale hL hx S
      (fun i hi => ⟨(hS i hi).1, (hS i hi).2, (hS i hi).2.trans hsmall⟩)
    calc
      _ ≤ ∑ i ∈ S, (eigenvalueCountAt d (d i) : ℝ)⁻¹ * (H * (2*x)^ν) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi₀ := hx.trans_le (hS i hi).1
        have hi₂ := (hS i hi).2
        refine (hu i hi₀ (hi₂.trans hsmall)).trans ?_
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hi₀.le hi₂ (zero_le_one.trans hν)) hH) (Nat.cast_nonneg _)
      _ ≤ 2*L * (H * (2*x)^ν) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hcount (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, add_mul]
        exact le_add_of_nonneg_right (by positivity)
  · have hfactor : 2*x ≤ t₁^(1-ν) * (2*x)^ν := by
      have h := Real.rpow_le_rpow_of_nonpos ht₁ hlarge (sub_nonpos.mpr hν)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h hpow)
      rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    have hmass : ∑ i ∈ S, (θ i)^2 ≤ B^2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hθ 2)
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => sq_nonneg _)
    calc
      _ ≤ ∑ i ∈ S, (t₁^(1-ν) * (2*x)^ν) * (θ i)^2 := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right ((hS i hi).2.trans hfactor) (sq_nonneg _)
      _ ≤ (t₁^(1-ν) * (2*x)^ν) * B^2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ _ := by
        rw [mul_right_comm, add_mul]
        exact le_add_of_nonneg_left (by positivity)

/-- Every positive regularization scale is covered. Only the upper source
inequality on positive eigenvalues up to t₁ and a norm bound enter the proof. -/
theorem instance_clean_sum_of_upper {ν L H B t₁ : ℝ} {q : ℕ} (hν : 1 ≤ ν)
    (hq : ν < (2 * q : ℕ)) (hL : 0 ≤ L) (hH : 0 ≤ H) (ht₁ : 0 < t₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ} (d : Fin p → ℝ) (θ : Feature p),
      (∀ i, 0 ≤ d i) → ‖θ‖ ≤ B →
      (∀ i, 0 < d i → d i ≤ t₁ → d i * (θ i)^2 ≤ H * d i ^ ν / eigenvalueCountAt d (d i)) →
      HasScaleRegularity {d} L t₁ → ∀ t : ℝ, 0 < t →
      ∑ i, d i * (θ i)^2 * (t / (d i+t))^(2*q) ≤ K * t^ν := by
  obtain ⟨C,hC,hdy⟩ := dyadic_bias_sum_bound (zero_lt_one.trans_le hν) hq
  let J := 2*L*H + t₁^(1-ν)*B^2
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨C * (J * 2^ν) + 1, by positivity, ?_⟩
  intro p d θ hd hθ hu hscale t ht
  let S := Finset.univ.filter fun i => 0 < d i
  let e := fun i => d i * (θ i)^2 * (t / (d i + t))^(2*q)
  have hs : ∑ i, e i = ∑ i ∈ S, e i := by
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro i _ h
    have hz := le_antisymm (le_of_not_gt fun hi => h (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi⟩)) (hd i)
    simp [e,hz]
  refine le_trans hs.le ?_
  refine le_trans (hdy S d e (B := J*2^ν) ht (by positivity)
    (fun i hi => (Finset.mem_filter.mp hi).2) ?_)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  intro x hx T _ hT
  let a := min 1 ((t/x)^(2*q))
  have ha : 0 ≤ a := le_min zero_le_one (by positivity)
  calc
    _ ≤ ∑ i ∈ T, d i * (θ i)^2 * a := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (hd i) (sq_nonneg _))
      have hden := add_pos_of_nonneg_of_pos (hd i) ht
      exact le_min (pow_le_one₀ (by positivity) ((div_le_one hden).mpr
        (le_add_of_nonneg_left (hd i))))
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left ht.le hx ((hT i hi).1.trans (le_add_of_nonneg_right ht.le))) _)
    _ ≤ J * (2*x)^ν * a := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (instance_energy_band hν hL hH ht₁ hθ hu hscale hx T hT) ha
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le, ← mul_assoc]

/-- A residual bound at scale t bounds the signal energy below t, including ties. -/
theorem weak_energy_le_clean_sum (q : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ Finset.univ.filter (fun i => 0 < d i ∧ d i ≤ t), d i * (θ i)^2 ≤
      2^(2*q) * ∑ i, d i * (θ i)^2 * (t / (d i+t))^(2*q) := by
  rw [Finset.mul_sum]
  let S := Finset.univ.filter fun i => 0 < d i ∧ d i ≤ t
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => by positivity [hd i]))
  refine Finset.sum_le_sum fun i hi => ?_
  have hden := add_pos_of_nonneg_of_pos (hd i) ht
  have hr : 1 ≤ 2 * (t / (d i+t)) := by
    rw [← mul_div_assoc, le_div_iff₀ hden]
    linarith [(Finset.mem_filter.mp hi).2.2]
  rw [mul_left_comm, ← mul_pow]
  exact le_mul_of_one_le_right (by positivity [hd i]) (one_le_pow₀ hr)

/-- The weak-direction energy assertion in Section 4.2, with no lower source bound. -/
theorem instance_weak_energy {ν L H B t₁ : ℝ} (hν : 1 ≤ ν)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (ht₁ : 0 < t₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ} (d : Fin p → ℝ) (θ : Feature p),
      (∀ i, 0 ≤ d i) → ‖θ‖ ≤ B →
      (∀ i, 0 < d i → d i ≤ t₁ → d i * (θ i)^2 ≤ H * d i ^ ν / eigenvalueCountAt d (d i)) →
      HasScaleRegularity {d} L t₁ → ∀ t : ℝ, 0 < t →
      ∑ i ∈ Finset.univ.filter (fun i => 0 < d i ∧ d i ≤ t), d i * (θ i)^2 ≤ K * t^ν := by
  obtain ⟨q,hq⟩ := exists_nat_gt ν
  have hq₂ : ν < (↑(2*q : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨C,hC,h⟩ := instance_clean_sum_of_upper (B := B) hν hq₂ hL hH ht₁
  refine ⟨2^(2*q)*C, by positivity, ?_⟩
  intro p d θ hd hθ hu hscale t ht
  rw [mul_assoc]
  exact (weak_energy_le_clean_sum q d hd θ ht).trans
    (mul_le_mul_of_nonneg_left (h d θ hd hθ hu hscale t ht) (by positivity))

/-- The same Section 4.2 inequality for a source ball, without spectral regularity. -/
theorem source_ball_weak_energy (d : Fin p → ℝ) (w : Feature p)
    {ν t R : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hw : ‖w‖ ≤ R) :
    let θ := diagonalSource d ν w
    ∑ i ∈ Finset.univ.filter (fun i => 0 < d i ∧ d i ≤ t), d i * (θ i)^2 ≤ R^2 * t^ν := by
  intro θ
  let S := Finset.univ.filter fun i => 0 < d i ∧ d i ≤ t
  have hm : ∑ i ∈ S, (w i)^2 ≤ R^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg ht.le _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hi₀,hi₁⟩ := (Finset.mem_filter.mp hi).2
  have he : (d i ^ ((ν-1)/2)) ^ 2 = d i ^ (ν-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hi₀.le]
    norm_num
  change d i * (d i ^ ((ν-1)/2) * w i)^2 ≤ _
  rw [mul_pow, he, ← mul_assoc, mul_comm (d i), ← Real.rpow_add_one hi₀.ne',
    sub_add_cancel, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi₀.le hi₁ hν) (sq_nonneg _)

/-- At the clean crossover the latent rate lies between t^ν/2 and t^ν,
including equality of the measurement variance with the crossover. -/
theorem instance_latent_crossover (d : Fin p → ℝ) (c σsq : ℝ≥0)
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (htdef : t = cleanCrossoverScale n {d} 1 ν σsq)
    (hc : (c : ℝ) ≤ t) :
    t^ν / 2 ≤ instanceLatentRate n d c σsq ν ∧ instanceLatentRate n d c σsq ν ≤ t^ν := by
  rw [instanceLatentRate_eq_class]
  simpa only [one_pow, one_mul] using classStructuredRate_below_crossover
    (Set.singleton_nonempty _) c σsq hν ht htdef hc

/-- Each conclusion of F.3, using the paper's coefficient in its chosen
eigenbasis. K controls the clean sum uniformly over the tuning scale. -/
def InstanceSumBounds (n q : ℕ) (d : Fin p → ℝ) (β θ : Feature p)
    (c σsq : ℝ≥0) (ν A B K : ℝ) : Prop :=
  let t := cleanCrossoverScale n {d} 1 ν σsq
  let r := A * max t (c : ℝ)
  let latent := instanceLatentRate n d c σsq ν
  let noise := instancePerturbationRate d θ c
  0 < t ∧
  sourceLocalizedNorm d c r β ≤ r * B^2 ∧
  (c : ℝ)^2 / r^2 * sourceLocalizedNorm d c r β ≤ noise ∧
  (t ≤ (c : ℝ) → sourceLocalizedNorm d c r β ≤ A^2 * noise) ∧
  sourcePopulationBias q d c (A*t) β ≤ K * A^ν * t^ν ∧
  ((c : ℝ) ≤ t → t^ν / 2 ≤ latent ∧ latent ≤ t^ν) ∧
  (0 < c → sourcePopulationBias q d c (A*c) β ≤ A^2 * noise) ∧
  sourcePopulationBias q d c r β ≤ max (2*K*A^ν) (A^2) * (latent + noise)

/-- A finite form of F.3. The bounds hold at every positive multiplier A.
No lower source inequality, vanishing trace or smallness of c is needed. -/
theorem instance_sum_bounds_of_upper {ν L H B t₁ : ℝ} {q : ℕ} (hν : 1 ≤ ν)
    (hq : ν < (2 * q : ℕ)) (hL : 0 ≤ L) (hH : 0 ≤ H) (ht₁ : 0 < t₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p n : ℕ} (d : Fin p → ℝ) (θ : Feature p)
      (c σsq : ℝ≥0) (A : ℝ), (∀ i, 0 ≤ d i) → ‖θ‖ ≤ B →
      (∀ i, 0 < d i → d i ≤ t₁ → d i * (θ i)^2 ≤ H * d i ^ ν / eigenvalueCountAt d (d i)) →
      HasScaleRegularity {d} L t₁ → 0 < cleanCrossoverScale n {d} 1 ν σsq → 0 < A →
      InstanceSumBounds n q d (canonicalPredictiveCoefficient
        (diagonal d) c θ) θ c σsq ν A B K := by
  obtain ⟨K,hK,hbias⟩ := instance_clean_sum_of_upper (B := B) hν hq hL hH ht₁
  refine ⟨K,hK,?_⟩
  intro p n d θ c σsq A hd hθ hu hscale ht hA
  let t := cleanCrossoverScale n {d} 1 ν σsq
  let β := canonicalPredictiveCoefficient (diagonal d) c θ
  let r := A * max t (c : ℝ)
  let W := instancePerturbationRate d θ c
  let S := instanceLatentRate n d c σsq ν
  have hr : 0 < r := mul_pos hA (ht.trans_le (le_max_left _ _))
  have hq₀ : 0 < q := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hq
    norm_num at hq
    linarith
  have hmeas (hc : 0 < c) := instance_measurement_sums hq₀ d hd θ hc hA
  have hclean : sourcePopulationBias q d c (A*t) β ≤ K * A^ν * t^ν := by
    have hat : 0 < A*t := mul_pos hA ht
    rw [(canonical_instance_sums d hd c θ q hat).1]
    have h := instancePopulationBias_le_clean_sum q d hd θ c hat (le_refl (1:ℝ))
    rw [one_mul, one_pow, one_mul] at h
    refine h.trans ((hbias d θ hd hθ hu hscale _ hat).trans_eq ?_)
    rw [Real.mul_rpow hA.le ht.le, mul_assoc]
  have hcross (hc : (c : ℝ) ≤ t) := instance_latent_crossover d c σsq
    (zero_le_one.trans hν) ht rfl hc
  have hfloor (hc : 0 < c) : sourcePopulationBias q d c (A*c) β ≤ A^2 * W :=
    (hmeas hc).1.trans (hmeas hc).2
  obtain ⟨hl,hw⟩ := instance_localized_bounds d hd θ c hr
  refine ⟨ht,hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hθ 2) hr.le),
    hw, ?_, hclean, hcross, hfloor, ?_⟩
  · intro htc
    rw [max_eq_right htc]
    exact (hmeas (NNReal.coe_pos.mp (ht.trans_le htc))).2
  have hS : 0 ≤ S := by
    rw [show S = _ from instanceLatentRate_eq_class n d c σsq ν]
    exact classStructuredRate_nonneg (Set.singleton_nonempty _) _ _ _ _
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => by
    dsimp only [instancePerturbationRate]
    positivity [hd i]
  have ha : 0 < A^ν := Real.rpow_pos_of_pos hA _
  rcases le_total (c : ℝ) t with hc | hc
  · rw [max_eq_left hc]
    have hst : t^ν ≤ 2*S := by linarith only [(hcross hc).1]
    calc
      _ ≤ K*A^ν * (2*S) := hclean.trans (mul_le_mul_of_nonneg_left hst (by positivity))
      _ = 2*K*A^ν * S := by ring
      _ ≤ max (2*K*A^ν) (A^2) * (S + W) :=
        mul_le_mul (le_max_left ..) (le_add_of_nonneg_right hW) hS
          (le_max_of_le_right (sq_nonneg _))
  · rw [max_eq_right hc]
    exact (hfloor (NNReal.coe_pos.mp (ht.trans_le hc))).trans
      (mul_le_mul (le_max_right ..) (le_add_of_nonneg_left hS) hW
        (le_max_of_le_right (sq_nonneg _)))

/-- Lemma F.3 under the paper's two-sided source and effective dimension
conditions. The coefficient is expressed in the source eigenbasis after an
arbitrary orthogonal rotation of the data. The same K works for every A > 0. -/
theorem instance_sum_bounds {ν E H B t₁ : ℝ} {q : ℕ} (hν : 1 < ν)
    (hq : ν < (2 * q : ℕ)) (hE : 0 ≤ E) (hH : 0 ≤ H) (ht₁ : 0 < t₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p n : ℕ} (d : Fin p → ℝ) (θ : Feature p)
      (c σsq : ℝ≥0) (A : ℝ) {ℓ : ℝ}, 0 < n → (∀ i, 0 ≤ d i) → (∃ i, 0 < d i) →
      TwoSidedInstanceSource d θ ν ℓ H B → HasEffectiveDimensionBound {d} E t₁ →
      0 < σsq → 0 < A → ∀ U : Covariance p, U * Uᵀ = 1 →
      let β := rotateFeature Uᵀ
        (canonicalPredictiveCoefficient (U * diagonal d * Uᵀ) c (rotateFeature U θ))
      InstanceSumBounds n q d β θ c σsq ν A B K := by
  obtain ⟨K,hK,h⟩ := instance_sum_bounds_of_upper (B := B) hν.le hq
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hE) hH ht₁
  refine ⟨K,hK,?_⟩
  intro p n d θ c σsq A ℓ hn hd hnz hs heff hσ hA U hU
  dsimp only
  rw [canonicalPredictiveCoefficient_in_eigenbasis d hd U hU]
  have hscale := scaleRegularity_of_effectiveDimension (by simpa using hd) heff
  refine h d θ c σsq A hd hs.norm_lt.le (fun i hi _ => (hs.energy i hi).2) hscale ?_ hA
  obtain ⟨j,hj⟩ := hnz
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image Finset.univ d ⟨j, Finset.mem_univ _⟩
  refine cleanCrossoverScale_positive (D := d k) zero_lt_one (zero_lt_one.trans hν)
    (NNReal.coe_pos.mpr hσ) hn ?_ ⟨d, rfl, j, hj⟩
  rintro a (rfl : a = d) i
  exact ⟨hd i, hmax i (Finset.mem_univ _)⟩

end Papers.arxiv_2612_42617
