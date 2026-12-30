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

public import Papers.arxiv_2612_42617.ComparableInstanceTuning
public import Papers.arxiv_2612_42617.PolynomialInstanceConditions

/-! # The fixed-instance estimator at the printed polynomial tuning -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Eigenvalues in a polynomial envelope lie between zero and its upper amplitude. -/
theorem polynomial_spectrum_nonneg_le {p : ℕ} {d : Fin p → ℝ} {a L U : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hn : HasPolynomialSpectrum d a L U)
    (i : Fin p) : 0 ≤ d i ∧ d i ≤ U := by
  have hi : 1 ≤ ((i.val+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  exact ⟨(show 0 ≤ L*((i.val+1:ℕ):ℝ)^(-a) by positivity).trans (hn i).1,
    (hn i).2.trans (mul_le_of_le_one_right (hL.trans_le hLU).le
      (Real.rpow_le_one_of_one_le_of_nonpos hi (neg_nonpos.mpr (zero_lt_one.trans ha).le)))⟩

/-- The polynomial count envelope traps the multiplier that represents the paper's
printed tuning relative to the fixed-instance crossover. Both band endpoints
are chosen before the sequences; the multiplier itself may vary with n. -/
private theorem polynomial_literal_band {a L U ν φ : ℝ} (σsq : ℝ≥0)
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hν : 1 < ν) (hσ : 0 < σsq) (hφ : 0 < φ) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ 1 ∧ 1 ≤ u ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (c : ℕ → ℝ≥0), (∀ᶠ n in atTop, φ ≤ (p n : ℝ)/n) →
        (∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U) →
        let t := fun n => cleanCrossoverScale n {d n} 1 ν σsq
        let x := fun n : ℕ => ((σsq:ℝ)/n)^(a/(a*ν+1))
        (∀ᶠ n in atTop, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, ∀ A > (0:ℝ),
          let α := A*max (x n) (c n:ℝ)/max (t n) (c n:ℝ)
          A*l ≤ α ∧ α ≤ A*u ∧ α*max (t n) (c n:ℝ) = A*max (x n) (c n:ℝ) := by
  let e := a/(a*ν+1)
  let z := (σsq:ℝ)^e
  let lower := ((σsq:ℝ)*L^a⁻¹/(2*(1:ℝ)^2))^e
  let upper := ((σsq:ℝ)*U^a⁻¹/(1:ℝ)^2)^e
  let l := min 1 (z/upper)
  let u := max 1 (z/lower)
  have hU := hL.trans_le hLU
  have he : 0 < e := by dsimp [e]; positivity [zero_lt_one.trans ha, zero_lt_one.trans hν]
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hz : 0 < z := Real.rpow_pos_of_pos hσ' _
  have hlow : 0 < lower := by dsimp [lower]; positivity
  have hupp : 0 < upper := by dsimp [upper]; positivity
  have hl : 0 < l := lt_min zero_lt_one (div_pos hz hupp)
  have hu : 1 ≤ u := le_max_left ..
  refine ⟨l,u,hl,min_le_left ..,hu,?_⟩
  intro p d c haspect hspec t x
  have hcross := polynomial_crossover_eventually (R:=1) (ν:=ν)
    (σ:=(σsq:ℝ)) (zero_lt_one.trans ha) hL hU
    zero_lt_one (zero_lt_one.trans hν) hσ' hφ haspect
  have hband : ∀ᶠ n : ℕ in atTop,
      lower*(n:ℝ)^(-e) ≤ t n ∧ t n ≤ upper*(n:ℝ)^(-e) := by
    filter_upwards [hcross,hspec] with n ht hd
    have hb := ht {d n} (Set.singleton_nonempty _) (by simpa using hd)
    exact ⟨hb.1,hb.2.1⟩
  have hlimits := polynomial_scale_limits hlow he hband
  refine ⟨hlimits.1,hlimits.2.1,hlimits.2.2,?_⟩
  filter_upwards [hband,hlimits.1,eventually_gt_atTop (0:ℕ)] with n hb ht hn
  intro A hA
  let y := (n:ℝ)^(-e)
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx : x n = z*y := by
    dsimp [x,z,y,e]
    rw [Real.div_rpow (show 0 ≤ (σsq:ℝ) from hσ'.le) (Nat.cast_nonneg n),
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  apply instance_tuning_ratio_band ht hA hl (min_le_left ..) hu (c n).val_nonneg
  · calc l*t n ≤ (z/upper)*(upper*y) :=
      mul_le_mul (min_le_right ..) hb.2 ht.le (div_nonneg hz.le hupp.le)
         _ = x n := by rw [hx]; field_simp
  · calc x n = (z/lower)*(lower*y) := by rw [hx]; field_simp
         _ ≤ u*t n := mul_le_mul (le_max_right ..) hb.1 (mul_nonneg hlow.le hy)
           (zero_le_one.trans hu)

/-- The fixed-signal risk of the paper's thresholded iterated Tikhonov estimator at
the printed regularization level, with all constants uniform over sequences.
The band theorem allows its actual crossover multiplier to vary with n. -/
theorem polynomial_fixedInstance_printed_upper_of_aspect_bounds (k : ℕ) (σsq : ℝ≥0)
    {a L U φlo φhi ℓ H B ν b : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφlo : 0 < φlo) (hφhi : 0 < φhi) (hH : 0 ≤ H) (hσ : 0 < σsq) (hν : 1 < ν)
    (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K : ℝ, 0 < K ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (((σsq:ℝ)/n)^(a/(a*ν+1))) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationSpectrum (d n) ν (c n)
          modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f) ≤ ENNReal.ofReal (K*rate) := by
  obtain ⟨l,u,hl,hl₁,hu₁,hratio⟩ := polynomial_literal_band σsq ha hL hLU hν hσ hφlo
  obtain ⟨E,hE,hregular⟩ := polynomial_spectralRegularity ha hL hLU
  obtain ⟨A₀,hA₀,hgen⟩ := fixedInstance_comparable_tuning_upper_of_aspect_upper (U:=U) (B:=B) (ℓ:=ℓ)
    k σsq hφhi hH hσ hν hq hb hE.le (show 0 ≤ 2*E by positivity) hL hl hl₁ hu₁
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨K,hK,hupper⟩ := hgen A hA
  refine ⟨K,hK,?_⟩
  have hAp : 0 < A := by linarith
  intro p d θ c haspect hc hspec hsource
  obtain ⟨ht,hlim,hlog,hband⟩ := hratio d c (haspect.mono fun _ h => h.1) hspec
  let x := fun n : ℕ => ((σsq:ℝ)/n)^(a/(a*ν+1))
  have hreg := hspec.mono (fun n hn => hregular {d n} (by simpa using hn))
  have hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ d n i ≤ U := by
    filter_upwards [hspec] with n hn i
    exact polynomial_spectrum_nonneg_le ha hL hLU hn i
  exact hupper d θ c x (haspect.mono fun _ h => h.2) hc hd hsource (hreg.mono (fun _ h =>
    h.1)) (hreg.mono (fun _ h => h.2))
    ht hlim hlog (hband.mono fun _ h => h A hAp)

/-- Specialization to a convergent positive aspect ratio. -/
theorem polynomial_fixedInstance_printed_upper (k : ℕ) (σsq : ℝ≥0)
    {a L U φ ℓ H B ν b : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hH : 0 ≤ H) (hσ : 0 < σsq) (hν : 1 < ν)
    (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K : ℝ, 0 < K ∧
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
            (A*max (((σsq:ℝ)/n)^(a/(a*ν+1))) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationSpectrum (d n) ν (c n)
          modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f) ≤ ENNReal.ofReal (K*rate) := by
  obtain ⟨cap,hcap,hcut⟩ := exists_larger_aspect_at_cutoff hb
  obtain ⟨A₀,hA₀,h⟩ := polynomial_fixedInstance_printed_upper_of_aspect_bounds (B := B) (ℓ := ℓ)
    k σsq ha hL hLU (half_pos hφ) (hφ.trans hcap) hH hσ hν hq hcut
  refine ⟨A₀,hA₀,fun A hA => ?_⟩
  obtain ⟨K,hK,hr⟩ := h A hA
  refine ⟨K,hK,fun d θ c hdim => hr d θ c ?_⟩
  exact (hdim.eventually_const_le (half_lt_self hφ)).and (hdim.eventually_le_const hcap)

end Papers.arxiv_2612_42617
