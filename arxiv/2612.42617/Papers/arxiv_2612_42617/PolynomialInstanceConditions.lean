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

public import Papers.arxiv_2612_42617.PolynomialMatchingConditions
public import Papers.arxiv_2612_42617.InstanceOptimality

/-! # Fixed-instance learning on a polynomial spectrum at the actual crossover -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The fixed-instance spectral oracle and the estimator at its actual crossover
have the same order. The two-sided coordinate source allows the signal-dependent
measurement sum to be replaced by the purely spectral sum. -/
theorem polynomial_spectralInstance_at_crossover (k : ℕ) (M σsq : ℝ≥0)
    {a L U φ lo hi ℓ H B ν b : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (cleanCrossoverScale n {d n} 1 ν σsq) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationSpectrum (d n) ν (c n)
          let oracle := instanceSpectralRisk μ (V*diagonal (d n)*Vᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ risk ∧
              risk ≤ ENNReal.ofReal (K₂*rate) := by
  obtain ⟨E,hE,hregular⟩ := polynomial_spectralRegularity ha hL hLU
  have hE' : 0 ≤ 2*E := by positivity
  obtain ⟨A₀,hA₀,hgen⟩ := spectralInstanceOptimality (B := B) (D := U)
    k M σsq hφ hlohi hlo hhi hℓ hH hσ hE.le hE' hL hν hq hb
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨K₁,hK₁,K₂,hK₂,hmain⟩ := hgen A hA
  refine ⟨K₁*min 1 ℓ, mul_pos hK₁ (lt_min zero_lt_one hℓ), K₂*max 1 H,
    mul_pos hK₂ (lt_max_of_lt_left zero_lt_one), ?_⟩
  intro p d θ c hdim hc hspec hs
  have ha₀ := zero_lt_one.trans ha
  have hν₀ := zero_lt_one.trans hν
  have hU := hL.trans_le hLU
  have hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ d n i ≤ U := by
    filter_upwards [hspec] with n hdn i
    have hi : 1 ≤ ((i.val+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    exact ⟨(show 0 ≤ L*((i.val+1:ℕ):ℝ)^(-a) by positivity).trans (hdn i).1,
      (hdn i).2.trans (mul_le_of_le_one_right hU.le
        (Real.rpow_le_one_of_one_le_of_nonpos hi (neg_nonpos.mpr ha₀.le)))⟩
  have hspecS : ∀ᶠ n in atTop, ∀ e ∈ ({d n} : Set (Fin (p n) → ℝ)), HasPolynomialSpectrum e a L U :=
    hspec.mono (fun n hn e he => (Set.mem_singleton_iff.mp he).symm ▸ hn)
  have hreg := hspecS.mono fun n hn => hregular {d n} hn
  have hcross := polynomial_crossover_eventually (R:=1) (ν:=ν) (σ:=(σsq:ℝ)) ha₀ hL hU
    zero_lt_one hν₀ hσ (half_pos hφ) (hdim.eventually_const_le (half_lt_self hφ))
  have hband := (hcross.and hspecS).mono (fun n hn => (hn.1 {d n} (Set.singleton_nonempty _) hn.2))
  have hlimits := polynomial_scale_limits
    (lo := ((σsq:ℝ)*L^a⁻¹/(2*(1:ℝ)^2))^(a/(a*ν+1))) (e := a/(a*ν+1))
    (by positivity [show 0 < (σsq:ℝ) from hσ]) (by positivity)
    (hband.mono (fun _ hn => ⟨hn.1,hn.2.1⟩))
  have hr := hmain d θ c hL (hd.mono (fun _ hn i => (hn i).1)) (hd.mono (fun _ hn i => (hn i).2))
    hs (hreg.mono (fun _ hn => hn.1)) (hreg.mono (fun _ hn => hn.2)) hlimits.1
    hlimits.2.1 hlimits.2.2 hc hdim
  filter_upwards [hr,hd,hs] with n h rn sn
  intro V hV μ hμ
  have hn := h V hV μ hμ
  dsimp only at hn ⊢
  have hpop := instancePerturbationRate_bounds (fun i => (rn i).1) sn (c n)
  let S := classStructuredRate n {d n} (c n) σsq ν 1
  let P := instancePerturbationSpectrum (d n) ν (c n)
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty _) _ _ _ _
  have hP : 0 ≤ P := Finset.sum_nonneg (fun i _ => by
    have hi := (rn i).1
    positivity)
  have hl : min 1 ℓ*(S+P) ≤ S + instancePerturbationRate (d n) (θ n) (c n) := by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hS (min_le_left ..))
      ((mul_le_mul_of_nonneg_right (min_le_right ..) hP).trans hpop.1)
  have hu : S + instancePerturbationRate (d n) (θ n) (c n) ≤ max 1 H*(S+P) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hS (le_max_left ..))
      (hpop.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hP))
  refine ⟨hn.1, (ENNReal.ofReal_le_ofReal ?_).trans hn.2.1, hn.2.2.1,
    hn.2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hK₁.le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu hK₂.le

/-- The measurement gap at the very same two-sided source signal has order
c, uniformly in the dimension and the covariance orientation. A leading
coordinate suffices because its inclusive count is uniformly bounded. -/
theorem polynomial_instanceMeasurementLoss_bounds {p : ℕ} {d : Fin p → ℝ} {θ : Feature p}
    {ν ℓ H B a L U : ℝ} (c : ℝ≥0) (ha : 0 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hd : HasPolynomialSpectrum d a L U) (hp : 0 < p) (hs : TwoSidedInstanceSource d θ ν ℓ H B)
    (hc : (c : ℝ) ≤ 1) (V : Covariance p) (hV : V * Vᵀ = 1) :
    (ℓ*L^ν/(U/L)^a⁻¹/(U+1))*(c:ℝ) ≤ measurementLoss (V*diagonal d*Vᵀ) c (rotateFeature V θ) ∧
      measurementLoss (V*diagonal d*Vᵀ) c (rotateFeature V θ) ≤ B^2*(c:ℝ) := by
  rw [measurementLoss_orthogonal V hV]
  rcases eq_zero_or_pos c with rfl | hcpos
  · simp
  have hc' : 0 < (c:ℝ) := hcpos
  have hU := hL.trans_le hLU
  have hd₀ (i) : 0 ≤ d i := (show 0 ≤ L*((i.val+1:ℕ):ℝ)^(-a) by positivity).trans (hd i).1
  rw [measurementLoss_diagonal_eq_sum d hd₀ hcpos]
  constructor
  · let j : Fin p := ⟨0,hp⟩
    have hj : L ≤ d j ∧ d j ≤ U := by simpa [j] using hd j
    have hjp := hL.trans_le hj.1
    have hF : 0 < eigenvalueCountAt d (d j) := Finset.card_pos.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hcount : (eigenvalueCountAt d (d j):ℝ) ≤ (U/L)^a⁻¹ := calc
      _ ≤ (eigenvalueCountAt d L:ℝ) := by exact_mod_cast eigenvalueCountAt_antitone d hj.1
      _ ≤ _ := (polynomial_count_upper hd ha hU hL).trans (min_le_right ..)
    have hℓ := hs.positiveLower
    have hen : ℓ*L^ν/(U/L)^a⁻¹ ≤ d j*(θ j)^2 := le_trans
      (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hj.1
          (zero_le_one.trans hs.smoothness.le)) hℓ.le)
        (Nat.cast_pos.mpr hF) hcount) (hs.energy j hjp).1
    calc
      _ ≤ ((d j*(θ j)^2)/((c:ℝ)+d j))*(c:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ c.val_nonneg
        exact div_le_div₀ (by positivity) hen (add_pos hc' hjp) (by linarith [hj.2])
      _ = ((c:ℝ)*d j/(c+d j))*(θ j)^2 := by ring
      _ ≤ _ := Finset.single_le_sum (f := fun i => ((c:ℝ)*d i/(c+d i))*(θ i)^2)
        (fun (i : Fin p) _ => by positivity [hd₀ i]) (Finset.mem_univ j)
  · calc
      _ ≤ ∑ i, (c:ℝ)*(θ i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hc' (hd₀ i))).mpr
        nlinarith only [sq_nonneg (c:ℝ)]
      _ = (c:ℝ)*‖θ‖^2 := by rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      _ ≤ (c:ℝ)*B^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (norm_nonneg _) hs.norm_lt.le 2) c.val_nonneg
      _ = _ := mul_comm ..

end Papers.arxiv_2612_42617
