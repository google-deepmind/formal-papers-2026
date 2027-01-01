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

public import Papers.arxiv_2612_42617.ExponentialInstanceCorollary
public import Papers.arxiv_2612_42617.ExponentialInstanceRoughPrecision
public import Papers.arxiv_2612_42617.ExponentialInstanceCriticalPrecision
public import Papers.arxiv_2612_42617.PolynomialMinimaxPrecision

/-! # Measurement precision for the exponential fixed-instance risk -/

@[expose] public section

open Filter Asymptotics Matrix MeasureTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2612_42617

/-- The measurement variance at which the fixed-instance learning risk has
the same order as learning with clean covariates. -/
noncomputable def exponentialInstancePrecision (ν : ℝ) : ℕ → ℝ := fun n =>
  if ν < 2 then ((Real.log n)^2/n)^ν⁻¹
  else if ν = 2 then Real.sqrt (Real.log n/(n*Real.log (Real.log n)))
  else Real.sqrt (Real.log n/n)

private theorem profile_precision {ν : ℝ} (hν : 1 < ν) (c : ℕ → ℝ≥0)
    (hc : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1) :
    let x := fun n : ℕ => Real.log n/n
    ((fun n => x n + exponentialInstanceNoiseProfile ν (c n)) =O[atTop] x) ↔
        (fun n => (c n:ℝ)) =O[atTop] exponentialInstancePrecision ν := by
  intro x
  have base := isBigO_refl x atTop
  have hadd : (fun n => x n + exponentialInstanceNoiseProfile ν (c n)) =O[atTop] x ↔
      (fun n => exponentialInstanceNoiseProfile ν (c n)) =O[atTop] x := by
    exact ⟨fun h => by simpa using h.sub base,fun h => base.add h⟩
  apply hadd.trans
  unfold exponentialInstancePrecision
  by_cases hrough : ν < 2
  · simpa only [exponentialInstanceNoiseProfile,ite_eq_left hrough] using
      exponential_instance_rough_precision hν hrough c hc
  by_cases hcrit : ν = 2
  · simpa only [exponentialInstanceNoiseProfile,ite_eq_right hrough,ite_eq_left hcrit] using
      exponential_instance_critical_precision c hc
  simp only [exponentialInstanceNoiseProfile,ite_eq_right hrough,ite_eq_right hcrit]
  have hx (n) : 0 ≤ x n := div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _)
  constructor
  · intro h
    have hpow : (fun n => (c n:ℝ)^(2:ℝ)) =O[atTop] x := by simpa using h
    have heq (n) : ((c n:ℝ)^(2:ℝ))^(2:ℝ)⁻¹ = (c n:ℝ) :=
      Real.rpow_rpow_inv (c n).val_nonneg (by norm_num)
    simpa only [heq,Real.sqrt_eq_rpow,one_div,x] using
      hpow.rpow (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (.of_forall hx)
  · intro h
    change (fun n => (c n:ℝ)) =O[atTop] (fun n => Real.sqrt (x n)) at h
    have hpow := h.pow 2
    simpa only [Real.sq_sqrt (hx _)] using hpow

/-- Sharp measurement precision for the unrestricted spectral oracle under bounded aspect ratios. -/
theorem exponential_allSpectralInstance_risk_precision (σsq : ℝ≥0)
    {η L U φlo φhi ℓ H B ν : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν)
    {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (V : (n : ℕ) → Covariance (p n)) (μ : (n : ℕ) → Measure (LatentTraining n (p n)))
    (haspect : ∀ᶠ n in atTop, φlo ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ φhi)
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, HasExponentialSpectrum (d n) η L U)
    (hs : ∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B)
    (hV : ∀ᶠ n in atTop, V n * (V n)ᵀ = 1)
    (hμ : ∀ᶠ n in atTop, AdmissibleTraining (μ n) (V n * diagonal (d n) * (V n)ᵀ) (c n) σsq) :
    let x := fun n : ℕ => Real.log n/n
    let D := fun n => V n*diagonal (d n)*(V n)ᵀ
    let θ' := fun n => rotateFeature (V n) (θ n)
    let Q := fun n => allSpectralInstanceRisk (μ n) (D n) (θ' n) (c n)
    let T := fun n => ENNReal.ofReal (measurementLoss (D n) (c n) (θ' n)) + Q n
    ((fun n => (Q n).toReal) =O[atTop] x ↔ (fun n =>
      (c n:ℝ)) =O[atTop] exponentialInstancePrecision ν) ∧
    ((fun n => (T n).toReal) =O[atTop] x ↔ (fun n => (c n:ℝ)) =O[atTop] x) := by
  intro x D θ' Q T
  obtain ⟨k,hk⟩ := exists_nat_gt ν
  have hq : ν < (2*(k+1):ℕ) := hk.trans_le (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
  have hb : 2 * (2 + Real.sqrt φhi)^2 < 2 * (2 + Real.sqrt φhi)^2 + 1 := by linarith
  obtain ⟨A,_,hgen⟩ := exponential_allSpectralInstance_printed_tuning (B := B) k σsq
    hη hL hLU hφ hφs hℓ hH hσ hν hq hb
  obtain ⟨l₀,hl₀,u₀,hu₀,hr⟩ := hgen A le_rfl
  have hbnds := hr d θ c haspect hc hd hs
  have hunit := hc.eventually_le_const zero_lt_one
  have hx (n) : 0 ≤ x n := div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _)
  let v := fun n => x n + exponentialInstanceNoiseProfile ν (c n)
  have hv : ∀ᶠ n in atTop, 0 ≤ v n := hunit.mono fun n hn => add_nonneg (hx n)
    ((exponentialInstanceNoiseProfile_bounds hν (c n).val_nonneg hn).1)
  have hscale := profile_precision hν c hunit
  have h := precision_of_oracle_risk_bounds (Q := Q) (T := T) (v := v) (x := x)
    (c := fun n => (c n:ℝ)) (aligned := fun _ => True)
    hl₀ hu₀ hx (fun n => (c n).val_nonneg) hv hscale (by
      filter_upwards [hbnds,hV,hμ] with n hn hVn hμn
      obtain ⟨hlow,hfit,hupp,hclean,htotal⟩ := hn (V n) hVn (μ n) hμn
      exact ⟨fun _ => hlow, hfit.trans hupp, hclean, (add_le_add le_rfl hfit).trans htotal⟩)
  exact ⟨h.2.1 (.of_forall fun _ => trivial),h.2.2⟩

/-- The actual infimum over the locally regular spectral class obeys sharp
measurement precision criteria for both oracle comparisons. -/
theorem exponential_spectralInstance_risk_precision (M σsq : ℝ≥0)
    {η L U φ lo hi ℓ H B ν : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν)
    {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (V : (n : ℕ) → Covariance (p n)) (μ : (n : ℕ) → Measure (LatentTraining n (p n)))
    (haspect : Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 φ))
    (hc : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, HasExponentialSpectrum (d n) η L U)
    (hs : ∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B)
    (hV : ∀ᶠ n in atTop, V n*(V n)ᵀ = 1)
    (hμ : ∀ᶠ n in atTop, AdmissibleTraining (μ n) (V n*diagonal (d n)*(V n)ᵀ) (c n) σsq) :
    let x := fun n : ℕ => Real.log n/n
    let D := fun n => V n*diagonal (d n)*(V n)ᵀ
    let θ' := fun n => rotateFeature (V n) (θ n)
    let Q := fun n => instanceSpectralRisk (μ n) (D n) (θ' n) (c n) M lo hi
    let T := fun n => ENNReal.ofReal (measurementLoss (D n) (c n) (θ' n)) + Q n
    ((fun n => (Q n).toReal) =O[atTop] x ↔ (fun n =>
      (c n:ℝ)) =O[atTop] exponentialInstancePrecision ν) ∧
    ((fun n => (T n).toReal) =O[atTop] x ↔ (fun n => (c n:ℝ)) =O[atTop] x) := by
  intro x D θ' Q T
  obtain ⟨k,hk⟩ := exists_nat_gt ν
  have hq : ν < (2*(k+1):ℕ) := hk.trans_le (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
  have hb : 2 * (2 + Real.sqrt φ)^2 < 2 * (2 + Real.sqrt φ)^2 + 1 := by linarith
  obtain ⟨A,_,hgen⟩ := exponential_spectralInstance_printed_tuning (B := B) k M σsq
    hη hL hLU hφ hlohi hlo hhi hℓ hH hσ hν hq hb
  obtain ⟨l₀,hl₀,u₀,hu₀,hr⟩ := hgen A le_rfl
  have hbnds := hr d θ c haspect hc hd hs
  have hunit := hc.eventually_le_const zero_lt_one
  have hx (n) : 0 ≤ x n := div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _)
  let v := fun n => x n + exponentialInstanceNoiseProfile ν (c n)
  have hv : ∀ᶠ n in atTop, 0 ≤ v n := hunit.mono fun n hn => add_nonneg (hx n)
    ((exponentialInstanceNoiseProfile_bounds hν (c n).val_nonneg hn).1)
  have hscale := profile_precision hν c hunit
  have h := precision_of_oracle_risk_bounds (Q := Q) (T := T) (v := v) (x := x)
    (c := fun n => (c n:ℝ)) (aligned := fun _ => True)
    hl₀ hu₀ hx (fun n => (c n).val_nonneg) hv hscale (by
      filter_upwards [hbnds,hV,hμ] with n hn hVn hμn
      obtain ⟨_,hlow,hfit,hupp,hclean,htotal⟩ := hn (V n) hVn (μ n) hμn
      exact ⟨fun _ => hlow, hfit.trans hupp, hclean, (add_le_add le_rfl hfit).trans htotal⟩)
  exact ⟨h.2.1 (.of_forall fun _ => trivial),h.2.2⟩

end Papers.arxiv_2612_42617
