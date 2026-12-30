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

public import Papers.arxiv_2612_42617.GaussianDecayInstanceCorollary
public import Papers.arxiv_2612_42617.GaussianDecayInstanceRoughPrecision
public import Papers.arxiv_2612_42617.GaussianDecayInstanceCriticalPrecision
public import Papers.arxiv_2612_42617.GaussianDecayMinimaxPrecision

/-! # Measurement precision for the Gaussian-decay fixed-instance risk -/

@[expose] public section

open Filter Asymptotics Matrix MeasureTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2612_42617

/-- The measurement variance at which the fixed-instance learning risk has
the same order as learning with clean covariates. -/
noncomputable def gaussianDecayInstancePrecision (ν : ℝ) : ℕ → ℝ := fun n =>
  if ν < 2 then (Real.log n/n)^ν⁻¹
  else if ν = 2 then (Real.log n)^((1:ℝ)/4)/Real.sqrt (n*Real.log (Real.log n))
  else (Real.log n)^((1:ℝ)/4)/Real.sqrt n

private theorem profile_precision {ν : ℝ} (hν : 1 < ν) (c : ℕ → ℝ≥0)
    (hc : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1) :
    let x := fun n : ℕ => Real.sqrt (Real.log n)/n
    ((fun n => x n + gaussianDecayInstanceNoiseProfile ν (c n)) =O[atTop] x) ↔
        (fun n => (c n:ℝ)) =O[atTop] gaussianDecayInstancePrecision ν := by
  intro x
  have base := isBigO_refl x atTop
  have hadd : (fun n => x n + gaussianDecayInstanceNoiseProfile ν (c n)) =O[atTop] x ↔
      (fun n => gaussianDecayInstanceNoiseProfile ν (c n)) =O[atTop] x := by
    exact ⟨fun h => by simpa using h.sub base,fun h => base.add h⟩
  apply hadd.trans
  unfold gaussianDecayInstancePrecision
  by_cases hrough : ν < 2
  · simpa only [gaussianDecayInstanceNoiseProfile,ite_eq_left hrough] using
      gaussianDecay_instance_rough_precision hν hrough c hc
  by_cases hcrit : ν = 2
  · simpa only [gaussianDecayInstanceNoiseProfile,ite_eq_right hrough,ite_eq_left hcrit] using
      gaussianDecay_instance_critical_precision c hc
  simp only [gaussianDecayInstanceNoiseProfile,ite_eq_right hrough,ite_eq_right hcrit]
  have hx (n) : 0 ≤ x n := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have he (n : ℕ) : (x n)^(2:ℝ)⁻¹ = (Real.log n)^((1:ℝ)/4)/Real.sqrt n := by
    simpa [x] using gaussianDecay_precision_scale n 2
  have hcritPow (n : ℕ) : (c n:ℝ)^(2:ℝ) = (c n:ℝ)^2 := Real.rpow_two _
  constructor
  · intro h
    have hpow : (fun n => (c n:ℝ)^(2:ℝ)) =O[atTop] x := by simpa only [hcritPow] using h
    have hself (n) : ((c n:ℝ)^(2:ℝ))^(2:ℝ)⁻¹ = (c n:ℝ) :=
      Real.rpow_rpow_inv (c n).val_nonneg (by norm_num)
    simpa only [he,hself] using hpow.rpow (by norm_num : 0 ≤ (2:ℝ)⁻¹) (.of_forall hx)
  · intro h
    have hpow : (fun n => (c n:ℝ)) =O[atTop] (fun n => (x n)^(2:ℝ)⁻¹) := by simpa only [he] using h
    simpa only [hcritPow,Real.rpow_inv_rpow (hx _) (by norm_num : (2:ℝ) ≠ 0)] using
      hpow.rpow (by norm_num : 0 ≤ (2:ℝ)) (.of_forall (fun n => Real.rpow_nonneg (hx n) _))

/-- Sharp measurement precision for the unrestricted spectral oracle under bounded aspect ratios. -/
theorem gaussianDecay_allSpectralInstance_risk_precision (σsq : ℝ≥0)
    {η L U φlo φhi ℓ H B ν α γ : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hα : 0 < α) (hγ : 0 < γ)
    {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (V : (n : ℕ) → Covariance (p n)) (μ : (n : ℕ) → Measure (LatentTraining n (p n)))
    (haspect : ∀ᶠ n in atTop, φlo ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ φhi)
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U)
    (hs : ∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B)
    (hV : ∀ᶠ n in atTop, V n * (V n)ᵀ = 1)
    (hμ : ∀ᶠ n in atTop, AdmissibleTraining (μ n) (V n * diagonal (d n) * (V n)ᵀ) (c n) σsq) :
    let x := fun n : ℕ => Real.sqrt (Real.log n)/n
    let D := fun n => V n*diagonal (d n)*(V n)ᵀ
    let θ' := fun n => rotateFeature (V n) (θ n)
    let Q := fun n => allSpectralInstanceRisk (μ n) (D n) (θ' n) (c n)
    let T := fun n => ENNReal.ofReal (measurementLoss (D n) (c n) (θ' n)) + Q n
    let small := (fun n => (c n:ℝ)) =O[atTop] gaussianDecayInstancePrecision ν
    (small → (fun n => (Q n).toReal) =O[atTop] x) ∧
    (GaussianDecayInstanceAlignment d c ν α γ → ((fun n => (Q n).toReal) =O[atTop] x ↔ small)) ∧
    ((fun n => (T n).toReal) =O[atTop] x ↔ (fun n => (c n:ℝ)) =O[atTop] x) := by
  intro x D θ' Q T small
  obtain ⟨k,hk⟩ := exists_nat_gt ν
  have hq : ν < (2*(k+1):ℕ) := hk.trans_le (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
  have hb : 2 * (2 + Real.sqrt φhi)^2 < 2 * (2 + Real.sqrt φhi)^2 + 1 := by linarith
  obtain ⟨A,_,hgen⟩ := gaussianDecay_allSpectralInstance_printed_tuning (B := B) k σsq
    hη hL hLU hφ hφs hℓ hH hσ hν hq hb hα hγ
  obtain ⟨l₀,hl₀,u₀,hu₀,hr⟩ := hgen A le_rfl
  have hbnds := hr d θ c haspect hc hd hs
  have hunit := hc.eventually_le_const zero_lt_one
  have hx (n) : 0 ≤ x n := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  let v := fun n => x n + gaussianDecayInstanceNoiseProfile ν (c n)
  have hv : ∀ᶠ n in atTop, 0 ≤ v n := hunit.mono fun n hn => add_nonneg (hx n)
    ((gaussianDecayInstanceNoiseProfile_bounds hν (c n).val_nonneg hn).1)
  have hscale := profile_precision hν c hunit
  have h := precision_of_oracle_risk_bounds (Q := Q) (T := T) (v := v) (x := x)
    (c := fun n => (c n:ℝ)) (aligned := fun n => ν < 2 → x n <
      gaussianDecayInstanceNoiseProfile ν (c n) →
    ∃ i, α*(c n:ℝ) ≤ d n i ∧ d n i ≤ γ*(c n:ℝ))
    hl₀ hu₀ hx (fun n => (c n).val_nonneg) hv hscale (by
      filter_upwards [hbnds,hV,hμ] with n hn hVn hμn
      obtain ⟨hlow,hfit,hupp,hclean,htotal⟩ := hn (V n) hVn (μ n) hμn
      exact ⟨hlow, hfit.trans hupp, hclean, (add_le_add le_rfl hfit).trans htotal⟩)
  exact h

/-- The actual infimum over the locally regular spectral class obeys sharp
measurement precision criteria for both oracle comparisons. -/
theorem gaussianDecay_spectralInstance_risk_precision (M σsq : ℝ≥0)
    {η L U φ lo hi ℓ H B ν α γ : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hα : 0 < α) (hγ : 0 < γ)
    {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (V : (n : ℕ) → Covariance (p n)) (μ : (n : ℕ) → Measure (LatentTraining n (p n)))
    (haspect : Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 φ))
    (hc : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U)
    (hs : ∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B)
    (hV : ∀ᶠ n in atTop, V n*(V n)ᵀ = 1)
    (hμ : ∀ᶠ n in atTop, AdmissibleTraining (μ n) (V n*diagonal (d n)*(V n)ᵀ) (c n) σsq) :
    let x := fun n : ℕ => Real.sqrt (Real.log n)/n
    let D := fun n => V n*diagonal (d n)*(V n)ᵀ
    let θ' := fun n => rotateFeature (V n) (θ n)
    let Q := fun n => instanceSpectralRisk (μ n) (D n) (θ' n) (c n) M lo hi
    let T := fun n => ENNReal.ofReal (measurementLoss (D n) (c n) (θ' n)) + Q n
    let small := (fun n => (c n:ℝ)) =O[atTop] gaussianDecayInstancePrecision ν
    (small → (fun n => (Q n).toReal) =O[atTop] x) ∧
    (GaussianDecayInstanceAlignment d c ν α γ → ((fun n => (Q n).toReal) =O[atTop] x ↔ small)) ∧
    ((fun n => (T n).toReal) =O[atTop] x ↔ (fun n => (c n:ℝ)) =O[atTop] x) := by
  intro x D θ' Q T small
  obtain ⟨k,hk⟩ := exists_nat_gt ν
  have hq : ν < (2*(k+1):ℕ) := hk.trans_le (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
  have hb : 2 * (2 + Real.sqrt φ)^2 < 2 * (2 + Real.sqrt φ)^2 + 1 := by linarith
  obtain ⟨A,_,hgen⟩ := gaussianDecay_spectralInstance_printed_tuning (B := B) k M σsq
    hη hL hLU hφ hlohi hlo hhi hℓ hH hσ hν hq hb hα hγ
  obtain ⟨l₀,hl₀,u₀,hu₀,hr⟩ := hgen A le_rfl
  have hbnds := hr d θ c haspect hc hd hs
  have hunit := hc.eventually_le_const zero_lt_one
  have hx (n) : 0 ≤ x n := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  let v := fun n => x n + gaussianDecayInstanceNoiseProfile ν (c n)
  have hv : ∀ᶠ n in atTop, 0 ≤ v n := hunit.mono fun n hn => add_nonneg (hx n)
    ((gaussianDecayInstanceNoiseProfile_bounds hν (c n).val_nonneg hn).1)
  have hscale := profile_precision hν c hunit
  have h := precision_of_oracle_risk_bounds (Q := Q) (T := T) (v := v) (x := x)
    (c := fun n => (c n:ℝ)) (aligned := fun n => ν < 2 → x n <
      gaussianDecayInstanceNoiseProfile ν (c n) →
    ∃ i, α*(c n:ℝ) ≤ d n i ∧ d n i ≤ γ*(c n:ℝ))
    hl₀ hu₀ hx (fun n => (c n).val_nonneg) hv hscale (by
      filter_upwards [hbnds,hV,hμ] with n hn hVn hμn
      obtain ⟨_,hlow,hfit,hupp,hclean,htotal⟩ := hn (V n) hVn (μ n) hμn
      exact ⟨hlow, hfit.trans hupp, hclean, (add_le_add le_rfl hfit).trans htotal⟩)
  exact h

end Papers.arxiv_2612_42617
