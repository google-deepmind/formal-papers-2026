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

public import Papers.arxiv_2612_42617.ExponentialMatchingConditions
public import Papers.arxiv_2612_42617.ExponentialPerturbation

/-! # Exponential minimax learning risk in the measurement experiment -/

@[expose] public section

open Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2612_42617

/-- A two-sided deterministic comparison for the full class functional at all
measurement scales, including scales below the smallest clean eigenvalue. -/
theorem exponential_classMatchingRate (σsq : ℝ≥0) {η L U R ν φlo φhi : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφlo : 0 < φlo) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
      (c : ℕ → ℝ≥0), ExponentialModel S c η L U φlo φhi →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal (Real.log (n:ℝ)/n+(c n:ℝ)^(min ν 2))
        ENNReal.ofReal m * rate ≤ classMatchingRate n (S n) (c n) σsq ν R ∧
          classMatchingRate n (S n) (c n) σsq ν R ≤ ENNReal.ofReal M * rate := by
  let l := ((σsq:ℝ)/(4*η*ν*R^2))^ν⁻¹
  let u := (4*(σsq:ℝ)/(η*ν*R^2))^ν⁻¹
  have hU := hL.trans_le hLU
  have hν₀ := zero_lt_one.trans_le hν
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨s,v,hs,hv,hcompare⟩ := exponential_instanceMatchingFunctional σsq hη hL hU hR hν
    (div_pos hu hl) hσ
  let m := s*min (l^ν) 1
  let M := v*max (l^ν) 1
  have hm : 0 < m := mul_pos hs (lt_min (Real.rpow_pos_of_pos hl _) zero_lt_one)
  have hM : 0 < M := mul_pos hv (lt_max_of_lt_right zero_lt_one)
  refine ⟨m,M,hm,hM,?_⟩
  intro p S c h
  have hband := exponential_crossover_eventually hη hL hU hR hν₀ hσ' hφlo
    (h.aspect.mono fun _ h => h.1)
  have hcap := exponential_rank_fits_eventually hL hl hν₀ hη hφlo (h.aspect.mono fun _ h => h.1)
  filter_upwards [hband,hcap,h.spectra,h.nonempty,h.vanishing.eventually_le_const zero_lt_one,
    h.vanishing.eventually_le_const (mul_pos hL (Real.exp_pos (-η))),
      h.aspect, eventually_gt_atTop (1:ℕ)]
    with n hbn hcapn hsp hne hc₁ hcL hasp hn
  let X := Real.log (n:ℝ)/n
  let P := (c n:ℝ)^(min ν 2)
  let x := l*X^ν⁻¹
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < p n := by
    have hpos := hφlo.trans_le hasp.1
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hpos
  have hXpos : 0 < X := div_pos (Real.log_pos hn') (zero_lt_one.trans hn')
  have hX := hXpos.le
  have hx : 0 < x := mul_pos hl (Real.rpow_pos_of_pos hXpos _)
  have hP : 0 ≤ P := Real.rpow_nonneg (c n).val_nonneg _
  have hxν : x^ν = l^ν*X := by
    rw [show x = l*X^ν⁻¹ from rfl, Real.mul_rpow hl.le (Real.rpow_nonneg hX _),
      Real.rpow_inv_rpow hX hν₀.ne']
  have hsmall : min (l^ν) 1*(X+P) ≤ x^ν+P := by
    rw [mul_add,hxν]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) hX)
      (mul_le_of_le_one_left hP (min_le_right ..))
  have hlarge : x^ν+P ≤ max (l^ν) 1*(X+P) := by
    rw [mul_add,hxν]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hX)
      (le_mul_of_one_le_left hP (le_max_right ..))
  have hone (d) (hd : d ∈ S n) := hbn {d} (Set.singleton_nonempty d) (by simpa using hsp d hd)
  have hdet (d) (hd : d ∈ S n) := hcompare d (c n) (hsp d hd) hp hx (hone d hd).1
    ((hone d hd).2.trans_eq (show u*X^ν⁻¹ = u/l*x by dsimp [x]; field_simp))
    hcapn hc₁ hcL
  intro rate
  change ENNReal.ofReal m * ENNReal.ofReal (X+P) ≤ _ ∧ _ ≤ ENNReal.ofReal M * ENNReal.ofReal (X+P)
  rw [← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul hM.le]
  constructor
  · obtain ⟨d,hd⟩ := hne
    refine le_iSup_of_le d (le_iSup_of_le hd (ENNReal.ofReal_le_ofReal ?_))
    change (s*min (l^ν) 1)*(X+P) ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsmall hs.le).trans (hdet d hd).1
  · apply iSup_le fun d => iSup_le fun hd => ENNReal.ofReal_le_ofReal ?_
    change _ ≤ (v*max (l^ν) 1)*(X+P)
    rw [mul_assoc]
    exact (hdet d hd).2.trans (mul_le_mul_of_nonneg_left hlarge hv.le)

/-- The exponential minimax rate has no estimator tuning parameters. -/
theorem exponential_minimax_rate (σsq : ℝ≥0) {η L U R ν φlo φhi : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
      (c : ℕ → ℝ≥0), ExponentialModel S c η L U φlo φhi →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal (Real.log (n:ℝ)/n+(c n:ℝ)^(min ν 2))
        let risk := minimaxLearningRisk n (S n) ν R (c n) σsq
        ENNReal.ofReal m*rate ≤ risk ∧ risk ≤ ENNReal.ofReal M*rate := by
  obtain ⟨E, hE, hconditions⟩ := exponential_matchingRateConditions (φhi :=
    φhi) σsq hη hL hLU hR hν hσ hφlo
  obtain ⟨m,M,hm,hM,hgeneral⟩ := minimax_matching_rate σsq hσ hR hν (half_pos hφlo)
    (hL.le.trans hLU) hφhi hE.le (by positivity : 0 ≤ 2*E)
  obtain ⟨l,u,hl,hu,hexp⟩ := exponential_classMatchingRate (φhi := φhi) σsq hη hL hLU hR hν hσ hφlo
  refine ⟨m*l,M*u,mul_pos hm hl,mul_pos hM hu,?_⟩
  intro p S c h
  filter_upwards [hgeneral S c _ (hconditions S c h), hexp S c h] with n hg hp
  dsimp only at hg hp ⊢
  rw [ENNReal.ofReal_mul hm.le, ENNReal.ofReal_mul hM.le, mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_right hp.1 _).trans hg.1, hg.2.trans (mul_le_mul_right hp.2 _)⟩

/-- The two-sided exponential minimax rate for the full range of measurement
variances tending to zero. The estimator here uses the actual class crossover. -/
theorem exponential_minimax_at_crossover (k : ℕ) (σsq : ℝ≥0) {η L U R ν φlo φhi A b : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi) (hA : 2 ≤ A)
    (hAφ : φhi / A < biasComparisonTolerance) (hb : 2 * (2 + Real.sqrt φhi) ^ 2 <
      b) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
      (c : ℕ → ℝ≥0), ExponentialModel S c η L U φlo φhi →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal (Real.log (n:ℝ)/n+(c n:ℝ)^(min ν 2))
        let t := cleanCrossoverScale n (S n) R ν σsq
        let f := thresholdTikhonov (k+1) (A*max t (c n:ℝ)) (b*c n)
        let risk := minimaxLearningRisk n (S n) ν R (c n) σsq
        let worst := worstLearningRisk (n:=n) (S n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m*rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M*rate := by
  obtain ⟨E, hE, hconditions⟩ := exponential_matchingRateConditions (φhi :=
    φhi) σsq hη hL hLU hR hν hσ hφlo
  obtain ⟨m, M, hm, hM, hgeneral⟩ :=
    thresholdTikhonov_minimax_matching_rate k σsq hσ hR hν (half_pos hφlo)
    (hL.le.trans hLU) hφhi hE.le (by positivity : 0 ≤ 2*E) hA hAφ hb hq
  obtain ⟨l,u,hl,hu,hexp⟩ := exponential_classMatchingRate (φhi := φhi) σsq hη hL hLU hR hν hσ hφlo
  refine ⟨m*l,M*u,mul_pos hm hl,mul_pos hM hu,?_⟩
  intro p S c h
  filter_upwards [hgeneral S c _ (hconditions S c h), hexp S c h] with n hg hp
  dsimp only at hg hp ⊢
  rw [ENNReal.ofReal_mul hm.le, ENNReal.ofReal_mul hM.le, mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_right hp.1 _).trans hg.1, hg.2.1,
    hg.2.2.trans (mul_le_mul_right hp.2 _)⟩

end Papers.arxiv_2612_42617
