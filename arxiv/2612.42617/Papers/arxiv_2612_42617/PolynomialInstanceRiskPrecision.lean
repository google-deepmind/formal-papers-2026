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

public import Papers.arxiv_2612_42617.PolynomialInstanceCorollary
public import Papers.arxiv_2612_42617.PolynomialInstanceBridge
public import Papers.arxiv_2612_42617.PolynomialInstancePrecision
public import Papers.arxiv_2612_42617.PolynomialMinimaxPrecision

/-! # Measurement precision for the actual polynomial spectral oracle -/

@[expose] public section

open Filter Asymptotics Matrix MeasureTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2612_42617

private theorem polynomial_instance_profile_precision {a ν : ℝ} (ha : 1 < a) (hν : 1 < ν)
    (c : ℕ → ℝ≥0) (hc : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1) :
    let α := a*ν/(a*ν+1)
    let x := fun n : ℕ => (n:ℝ)^(-α)
    ((fun n => x n + polynomialInstanceNoiseProfile ν (c n)) =O[atTop] x ↔
      (fun n => (c n:ℝ)) =O[atTop] (fun n : ℕ => if ν = 2 then (n:ℝ)^(-(α/2))/Real.sqrt (Real.log n)
        else (n:ℝ)^(-(α/min ν 2)))) := by
  intro α x
  have hα : 0 < α := by dsimp [α]; positivity [zero_lt_one.trans ha,zero_lt_one.trans hν]
  by_cases heq : ν = 2
  · simp only [ite_eq_left heq]
    have hbase := isBigO_refl x atTop
    have hadd : (fun n => x n + polynomialInstanceNoiseProfile ν (c n)) =O[atTop] x ↔
        (fun n => polynomialInstanceNoiseProfile ν (c n)) =O[atTop] x := by
      exact ⟨fun h => by simpa using h.sub hbase, fun h => hbase.add h⟩
    apply hadd.trans
    simpa only [heq] using polynomial_instance_critical_precision hα c hc
  · simp only [ite_eq_right heq]
    have hprof (n : ℕ) : polynomialInstanceNoiseProfile ν (c n) = (c n:ℝ)^(min ν 2) := by
      by_cases hlt : ν < 2
      · simp [polynomialInstanceNoiseProfile,hlt,min_eq_left hlt.le]
      · simp [polynomialInstanceNoiseProfile,hlt,heq,min_eq_right (le_of_not_gt hlt)]
    simpa only [hprof] using (polynomial_minimax_precision_thresholds (a:=a) hν.le c).1

/-- Sharp measurement precision for the unrestricted spectral oracle under bounded aspect ratios. -/
theorem polynomial_allSpectralInstance_risk_precision (σsq : ℝ≥0)
    {a L U φlo φhi ℓ H B ν : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν)
    {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (V : (n : ℕ) → Covariance (p n)) (μ : (n : ℕ) → Measure (LatentTraining n (p n)))
    (haspect : ∀ᶠ n in atTop, φlo ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ φhi)
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U)
    (hs : ∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B)
    (hV : ∀ᶠ n in atTop, V n * (V n)ᵀ = 1)
    (hμ : ∀ᶠ n in atTop, AdmissibleTraining (μ n) (V n * diagonal (d n) * (V n)ᵀ) (c n) σsq) :
    let α := a*ν/(a*ν+1)
    let x := fun n : ℕ => (n:ℝ)^(-α)
    let D := fun n => V n*diagonal (d n)*(V n)ᵀ
    let θ' := fun n => rotateFeature (V n) (θ n)
    let Q := fun n => allSpectralInstanceRisk (μ n) (D n) (θ' n) (c n)
    let T := fun n => ENNReal.ofReal (measurementLoss (D n) (c n) (θ' n)) + Q n
    ((fun n => (Q n).toReal) =O[atTop] x ↔
      (fun n => (c n:ℝ)) =O[atTop] (fun n : ℕ => if ν = 2 then (n:ℝ)^(-(α/2))/Real.sqrt (Real.log n)
        else (n:ℝ)^(-(α/min ν 2)))) ∧
    ((fun n => (T n).toReal) =O[atTop] x ↔ (fun n => (c n:ℝ)) =O[atTop] x) := by
  intro α x D θ' Q T
  obtain ⟨k,hk⟩ := exists_nat_gt ν
  have hq : ν < (2*(k+1):ℕ) := hk.trans_le (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
  have hb : 2 * (2 + Real.sqrt φhi)^2 < 2 * (2 + Real.sqrt φhi)^2 + 1 := by linarith
  obtain ⟨A,_,hgen⟩ := polynomial_allSpectralInstance_printed_tuning (B := B) k σsq
    ha hL hLU hφ hφs hℓ hH hσ hν hq hb
  obtain ⟨l₀,hl₀,u₀,hu₀,hr⟩ := hgen A le_rfl
  have hbnds := hr d θ c haspect hc hd hs
  have hunit := hc.eventually_le_const zero_lt_one
  have hx (n : ℕ) : 0 ≤ x n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let v := fun n => x n + polynomialInstanceNoiseProfile ν (c n)
  have hv : ∀ᶠ n in atTop, 0 ≤ v n := hunit.mono fun n hn => add_nonneg (hx n)
    ((Real.rpow_nonneg (c n).val_nonneg ν).trans (polynomialInstanceNoiseProfile_bounds hν
      (c n).val_nonneg hn).1)
  have hscale := polynomial_instance_profile_precision ha hν c hunit
  have h := precision_of_oracle_risk_bounds (Q := Q) (T := T) (v := v) (x := x)
    (c := fun n => (c n:ℝ)) (aligned := fun _ => True)
    hl₀ hu₀ hx (fun n => (c n).val_nonneg) hv hscale (by
      filter_upwards [hbnds,hV,hμ] with n hn hVn hμn
      obtain ⟨hlow,hfit,hupp,hclean,htotal⟩ := hn (V n) hVn (μ n) hμn
      exact ⟨fun _ => hlow, hfit.trans hupp, hclean, (add_le_add le_rfl hfit).trans htotal⟩)
  exact ⟨h.2.1 (.of_forall fun _ => trivial),h.2.2⟩

/-- Necessary and sufficient variance decay for the actual spectral infimum,
first relative to the noisy-feature oracle and then relative to the clean
oracle. The critical logarithm applies precisely at ν = 2 for learning. -/
theorem polynomial_spectralInstance_risk_precision (M σsq : ℝ≥0)
    {a L U φ lo hi ℓ H B ν : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν)
    {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (V : (n : ℕ) → Covariance (p n)) (μ : (n : ℕ) → Measure (LatentTraining n (p n)))
    (haspect : Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 φ))
    (hc : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U)
    (hs : ∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B)
    (hV : ∀ᶠ n in atTop, V n*(V n)ᵀ = 1)
    (hμ : ∀ᶠ n in atTop, AdmissibleTraining (μ n) (V n*diagonal (d n)*(V n)ᵀ) (c n) σsq) :
    let α := a*ν/(a*ν+1)
    let x := fun n : ℕ => (n:ℝ)^(-α)
    let D := fun n => V n*diagonal (d n)*(V n)ᵀ
    let θ' := fun n => rotateFeature (V n) (θ n)
    let Q := fun n => instanceSpectralRisk (μ n) (D n) (θ' n) (c n) M lo hi
    let T := fun n => ENNReal.ofReal (measurementLoss (D n) (c n) (θ' n)) + Q n
    ((fun n => (Q n).toReal) =O[atTop] x ↔
      (fun n => (c n:ℝ)) =O[atTop] (fun n : ℕ => if ν = 2 then (n:ℝ)^(-(α/2))/Real.sqrt (Real.log n)
        else (n:ℝ)^(-(α/min ν 2)))) ∧
    ((fun n => (T n).toReal) =O[atTop] x ↔ (fun n => (c n:ℝ)) =O[atTop] x) := by
  intro α x D θ' Q T
  obtain ⟨k,hk⟩ := exists_nat_gt ν
  have hq : ν < (2*(k+1):ℕ) := hk.trans_le (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
  have hb : 2 * (2 + Real.sqrt φ)^2 < 2 * (2 + Real.sqrt φ)^2 + 1 := by linarith
  obtain ⟨A,_,hgen⟩ := polynomial_spectralInstance_printed_tuning (B := B) k M σsq
    ha hL hLU hφ hlohi hlo hhi hℓ hH hσ hν hq hb
  obtain ⟨l₀,hl₀,u₀,hu₀,hr⟩ := hgen A le_rfl
  have hbnds := hr d θ c haspect hc hd hs
  have hunit := hc.eventually_le_const zero_lt_one
  have hx (n : ℕ) : 0 ≤ x n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let v := fun n => x n + polynomialInstanceNoiseProfile ν (c n)
  have hv : ∀ᶠ n in atTop, 0 ≤ v n := hunit.mono fun n hn => add_nonneg (hx n)
    ((Real.rpow_nonneg (c n).val_nonneg ν).trans (polynomialInstanceNoiseProfile_bounds hν
      (c n).val_nonneg hn).1)
  have hscale := polynomial_instance_profile_precision ha hν c hunit
  have h := precision_of_oracle_risk_bounds (Q := Q) (T := T) (v := v) (x := x)
    (c := fun n => (c n:ℝ)) (aligned := fun _ => True)
    hl₀ hu₀ hx (fun n => (c n).val_nonneg) hv hscale (by
      filter_upwards [hbnds,hV,hμ] with n hn hVn hμn
      obtain ⟨_,hlow,hfit,hupp,hclean,htotal⟩ := hn (V n) hVn (μ n) hμn
      exact ⟨fun _ => hlow, hfit.trans hupp, hclean, (add_le_add le_rfl hfit).trans htotal⟩)
  exact ⟨h.2.1 (.of_forall fun _ => trivial),h.2.2⟩

end Papers.arxiv_2612_42617
