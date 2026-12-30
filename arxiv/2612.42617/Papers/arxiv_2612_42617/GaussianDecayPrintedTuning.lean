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

public import Papers.arxiv_2612_42617.GaussianDecayMinimax
public import Papers.arxiv_2612_42617.ComparableMinimaxTuning

/-! # The minimax estimator at the paper's Gaussian-decay regularization scale -/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The printed Gaussian crossover attains the class functional before any evaluation
of the finite spectrum or assumption about its alignment with the noise. -/
theorem gaussianDecay_minimax_printed_class_upper (k : ℕ) (σsq : ℝ≥0)
    {η L U R ν φlo φhi b : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hR : 0 < R) (hν : 1 ≤ ν) (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi)
    (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ M : ℝ, 0 < M ∧
      ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0),
      GaussianDecayModel S c η L U φlo φhi →
      ∀ᶠ n : ℕ in atTop,
        let x := ((σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n))^ν⁻¹
        let f := thresholdTikhonov (k+1) (A*max x (c n:ℝ)) (b*c n)
        let risk := minimaxLearningRisk n (S n) ν R (c n) σsq
        let W := worstLearningRisk (n:=n) (S n) ν R (c n) σsq (spectralEstimator f)
        risk ≤ W ∧ W ≤ ENNReal.ofReal M * classMatchingRate n (S n) (c n) σsq ν R := by
  let lower := ((σsq:ℝ)*(Real.sqrt (ν⁻¹/η)/4)/R^2)^ν⁻¹
  let upper := ((σsq:ℝ)*(4*Real.sqrt (ν⁻¹/η))/R^2)^ν⁻¹
  let z := ((σsq:ℝ)/Real.sqrt η)^ν⁻¹
  have hν₀ := zero_lt_one.trans_le hν
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hl : 0 < lower := by dsimp [lower]; positivity
  have hu : 0 < upper := by dsimp [upper]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  obtain ⟨E,hE,hconditions⟩ := gaussianDecay_matchingRateConditions (φhi:=φhi)
    σsq hη hL hLU hR hν hσ hφlo
  obtain ⟨A₀,hA₀,hest⟩ := thresholdTikhonov_minimax_comparable_tuning (D:=U) (κ:=φlo/2)
    (u:=z/lower) k σsq hσ hR hν hE.le (show 0 ≤ 2*E by positivity) hφhi hb hq (div_pos hz hu)
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨K,hK,hupper⟩ := hest A hA
  refine ⟨K,hK,?_⟩
  intro p S c h
  let t := fun n => cleanCrossoverScale n (S n) R ν σsq
  let x := fun n : ℕ => ((σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n))^ν⁻¹
  have hband := gaussianDecay_crossover_eventually hη hL (hL.trans_le hLU) hR hν₀ hσ' hφlo
    (h.aspect.mono fun _ hn => hn.1)
  have htx : ∀ᶠ n : ℕ in atTop, (z/upper)*t n ≤ x n ∧ x n ≤ (z/lower)*t n := by
    filter_upwards [hband,h.nonempty,h.spectra] with n hc hne hs
    have hcross := hc (S n) hne hs
    let y := (Real.sqrt (Real.log n)/n)^ν⁻¹
    have hx : x n = z*y := by
      have hbase : (σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n) =
        ((σsq:ℝ)/Real.sqrt η)*(Real.sqrt (Real.log n)/n) := by ring
      dsimp [x,z,y]
      rw [hbase,Real.mul_rpow (div_nonneg hσ'.le (Real.sqrt_nonneg _))
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))]
    constructor
    · calc (z/upper)*t n ≤ (z/upper)*(upper*y) :=
        mul_le_mul_of_nonneg_left hcross.2 (div_nonneg hz.le hu.le)
           _ = x n := by rw [hx]; field_simp
    · calc x n = (z/lower)*(lower*y) := by rw [hx]; field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hcross.1 (div_nonneg hz.le hl.le)
  exact hupper S c t x (hconditions S c h) htx

/-- A fixed, sufficiently large multiplier at the printed Gaussian-decay scale
gives the uniform upper rate even for arbitrarily large gaps around the
measurement variance. This includes zero measurement variance. -/
theorem gaussianDecay_minimax_printed_upper (k : ℕ) (σsq : ℝ≥0)
    {η L U R ν φlo φhi b : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hR : 0 < R) (hν : 1 ≤ ν) (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi)
    (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ M : ℝ, 0 < M ∧
      ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0),
      GaussianDecayModel S c η L U φlo φhi →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal (Real.sqrt (Real.log n)/n + (c n:ℝ)^(min ν 2))
        let x := ((σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n))^ν⁻¹
        let f := thresholdTikhonov (k+1) (A*max x (c n:ℝ)) (b*c n)
        let risk := minimaxLearningRisk n (S n) ν R (c n) σsq
        let W := worstLearningRisk (n:=n) (S n) ν R (c n) σsq (spectralEstimator f)
        risk ≤ W ∧ W ≤ ENNReal.ofReal M*rate := by
  obtain ⟨A₀, hA₀, hest⟩ := gaussianDecay_minimax_printed_class_upper k
    σsq hη hL hLU hR hν hσ hφlo hφhi hb hq
  obtain ⟨B, hB, hscale⟩ := gaussianDecay_classMatchingRate_upper
    (φhi:=φhi) σsq hη hL hLU hR hν hσ hφlo
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨K,hK,hupper⟩ := hest A hA
  refine ⟨K*B,mul_pos hK hB,?_⟩
  intro p S c h
  filter_upwards [hupper S c h,hscale S c h] with n hw hb'
  dsimp only at hw hb' ⊢
  refine ⟨hw.1,hw.2.trans ?_⟩
  rw [ENNReal.ofReal_mul hK.le,mul_assoc]
  exact mul_le_mul_right hb' _

/-- The paper's literal thresholded iterated Tikhonov rule attains the full
Gaussian-decay minimax rate. Alignment is used only in the risk lower bound. -/
theorem gaussianDecay_minimax_printed_tuning (k : ℕ) (σsq : ℝ≥0)
    {η L U R ν φlo φhi b a B : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hR : 0 < R) (hν : 1 ≤ ν) (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi)
    (ha : 0 < a) (hB : 0 < B) (hb : 2 * (2 + Real.sqrt φhi) ^ 2 <
      b) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0),
      GaussianDecayModel S c η L U φlo φhi → GaussianDecayMeasurementAlignment S c ν a B →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal (Real.sqrt (Real.log n)/n + (c n:ℝ)^(min ν 2))
        let x := ((σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n))^ν⁻¹
        let f := thresholdTikhonov (k+1) (A*max x (c n:ℝ)) (b*c n)
        let risk := minimaxLearningRisk n (S n) ν R (c n) σsq
        let W := worstLearningRisk (n:=n) (S n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m*rate ≤ risk ∧ risk ≤ W ∧ W ≤ ENNReal.ofReal M*rate := by
  obtain ⟨A₀, hA₀, hupper⟩ := gaussianDecay_minimax_printed_upper k σsq
    hη hL hLU hR hν hσ hφlo hφhi hb hq
  obtain ⟨m,_,hm,_,hlower⟩ := gaussianDecay_minimax_rate σsq hη hL hLU hR hν hσ hφlo hφhi ha hB
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨M,hM,hu⟩ := hupper A hA
  refine ⟨m,M,hm,hM,?_⟩
  intro p S c h hal
  filter_upwards [hu S c h, hlower S c h hal] with n hfit hlow
  exact ⟨hlow.1,hfit⟩

end Papers.arxiv_2612_42617
