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

public import Papers.arxiv_2612_42617.ExponentialMinimax
public import Papers.arxiv_2612_42617.ComparableMinimaxTuning

/-! # The minimax estimator at the paper's exponential regularization scale -/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- A fixed, sufficiently large multiplier at the printed exponential scale
attains the minimax learning rate, uniformly over spectra and vanishing
measurement sequences. This includes zero measurement variance. -/
theorem exponential_minimax_printed_tuning (k : ℕ) (σsq : ℝ≥0)
    {η L U R ν φlo φhi b : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hR : 0 < R) (hν : 1 ≤ ν) (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi)
    (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0),
      ExponentialModel S c η L U φlo φhi →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal (Real.log (n:ℝ)/n + (c n:ℝ)^(min ν 2))
        let x := ((σsq:ℝ)*Real.log n/(η*n))^ν⁻¹
        let f := thresholdTikhonov (k+1) (A*max x (c n:ℝ)) (b*c n)
        let risk := minimaxLearningRisk n (S n) ν R (c n) σsq
        let W := worstLearningRisk (n:=n) (S n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m*rate ≤ risk ∧ risk ≤ W ∧ W ≤ ENNReal.ofReal M*rate := by
  let lower := ((σsq:ℝ)/(4*η*ν*R^2))^ν⁻¹
  let upper := (4*(σsq:ℝ)/(η*ν*R^2))^ν⁻¹
  let z := ((σsq:ℝ)/η)^ν⁻¹
  have hν₀ := zero_lt_one.trans_le hν
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hl : 0 < lower := by dsimp [lower]; positivity
  have hu : 0 < upper := by dsimp [upper]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  obtain ⟨E,hE,hconditions⟩ := exponential_matchingRateConditions (φhi:=φhi)
    σsq hη hL hLU hR hν hσ hφlo
  obtain ⟨A₀,hA₀,hest⟩ := thresholdTikhonov_minimax_comparable_tuning (D:=U) (κ:=φlo/2)
    (u:=z/lower) k σsq hσ hR hν hE.le (show 0 ≤ 2*E by positivity) hφhi hb hq (div_pos hz hu)
  obtain ⟨m,_,hm,_,hlower⟩ := exponential_minimax_rate σsq hη hL hLU hR hν hσ hφlo hφhi
  obtain ⟨_,B,_,hB,hscale⟩ := exponential_classMatchingRate (φhi:=φhi) σsq hη hL hLU hR hν hσ hφlo
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨K,hK,hupper⟩ := hest A hA
  refine ⟨m,K*B,hm,mul_pos hK hB,?_⟩
  intro p S c h
  let t := fun n => cleanCrossoverScale n (S n) R ν σsq
  let x := fun n : ℕ => ((σsq:ℝ)*Real.log n/(η*n))^ν⁻¹
  have hband := exponential_crossover_eventually hη hL (hL.trans_le hLU) hR hν₀ hσ' hφlo
    (h.aspect.mono fun _ hn => hn.1)
  have htx : ∀ᶠ n : ℕ in atTop, (z/upper)*t n ≤ x n ∧ x n ≤ (z/lower)*t n := by
    filter_upwards [hband,h.nonempty,h.spectra,eventually_gt_atTop (1:ℕ)] with n hc hne hs hn
    have hcross := hc (S n) hne hs
    let y := (Real.log (n:ℝ)/n)^ν⁻¹
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hx : x n = z*y := by
      have hbase : (σsq:ℝ)*Real.log n/(η*n) = ((σsq:ℝ)/η)*(Real.log n/n) := by ring
      dsimp [x,z,y]
      rw [hbase,Real.mul_rpow (div_nonneg hσ'.le hη.le)
        (div_nonneg (Real.log_nonneg hn'.le) (Nat.cast_nonneg _))]
    constructor
    · calc (z/upper)*t n ≤ (z/upper)*(upper*y) :=
        mul_le_mul_of_nonneg_left hcross.2 (div_nonneg hz.le hu.le)
           _ = x n := by rw [hx]; field_simp
    · calc x n = (z/lower)*(lower*y) := by rw [hx]; field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hcross.1 (div_nonneg hz.le hl.le)
  have hW := hupper S c t x (hconditions S c h) htx
  filter_upwards [hW,hlower S c h,hscale S c h] with n hw hm' hb'
  dsimp only at hw hm' hb' ⊢
  refine ⟨hm'.1,hw.1,hw.2.trans ?_⟩
  rw [ENNReal.ofReal_mul hK.le,mul_assoc]
  exact mul_le_mul_right hb'.2 _

end Papers.arxiv_2612_42617
