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
public import Papers.arxiv_2612_42617.InstanceBiasFluctuation
public import Papers.arxiv_2612_42617.SourceExpectedBias

/-! # Expected squared bias for the thresholded filter at a fixed instance -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ENNReal

namespace Papers.arxiv_2612_42617

private theorem sourcePopulationBias_mono {p : ℕ} (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) (β : Feature p) (q : ℕ) {r u : ℝ} (hr : 0 < r) (hru : r ≤ u) :
    sourcePopulationBias q d c r β ≤ sourcePopulationBias q d c u β := by
  apply Finset.sum_le_sum
  intro i _
  have hs : 0 ≤ d i + (c:ℝ) := add_nonneg (hd i) c.val_nonneg
  have hfrac : r/(d i+c+r) ≤ u/(d i+c+u) := by
    rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hs hr)
      (add_pos_of_nonneg_of_pos hs (hr.trans_le hru))]
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hru)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (by positivity) _)
    (pow_le_pow_left₀ (by positivity) hfrac q) 2) (mul_nonneg hs (sq_nonneg _))

/-- Uniform finite bias estimate over a fixed interval of tuning multipliers. -/
theorem gaussian_thresholdBias_instanceRate_band (k : ℕ) {Aₗ Aᵤ b γ E φ D ν L H B t₂ : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hAₗ : 2 ≤ Aₗ) (hAᵤ : Aₗ ≤ Aᵤ) (hb : 0 ≤ b) (hγ : 0 < γ)
    (hE : 0 ≤ E) (hφ : 0 ≤ φ) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ))
    (hL : 0 ≤ L) (hH : 0 ≤ H) (ht₂ : 0 < t₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ}, Aₗ ≤ A → A ≤ Aᵤ → ∀ {n p : ℕ} (d :
      Fin p → ℝ) (θ : Feature p) {ℓ : ℝ},
      (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) → TwoSidedInstanceSource d θ ν ℓ H B →
      HasScaleRegularity {d} L t₂ → ∀ (c : ℝ≥0), (c : ℝ) ≤ 1 → ∀ {t t₁ : ℝ},
      0 < t → t ≤ t₂ → t = cleanCrossoverScale n {d} 1 ν σsq →
      HasEffectiveDimensionBound {d} E t₁ → A*max t (c : ℝ) ≤ t₁ → A*max t (c : ℝ) ≤ 1 →
      (p : ℝ)/n ≤ φ → 0 < n → 1 ≤ (n : ℝ)/(32*7200^2) →
      (classEigenvalueCount {d} (2*t) : ℝ)/n ≤ 1 →
      E*((classEigenvalueCount {d} (2*t) : ℝ)/n)+φ/A ≤ biasComparisonTolerance →
      (0 < c → biasComparisonTolerance <
        effectiveDimension (observedCovariance (diagonal d) c) (γ*c)/n →
        (c : ℝ) ≤ t ∧ ((c : ℝ)/t)^2 ≤ t^ν) →
      gaussianThresholdBias n (k+1) (observedCovariance (diagonal d) c)
        (A*max t (c : ℝ)) (b*c) (sourceObserved d c 1 θ) ≤
        ENNReal.ofReal (C*(classStructuredRate n {d} c σsq ν 1 +
          instancePerturbationRate d θ c + gaussianComparisonError n)) := by
  obtain ⟨Cp, hCp, hpopulation⟩ := instancePopulationBias_at_tuning (B := B) hν hq
    hL hH ht₂ (show 1 ≤ Aᵤ by linarith)
  let F := max 0 D + 1
  let G := classBiasFluctuationConstant k E φ
  let Cl := (2/(σsq : ℝ))*(1*B^2)+Aᵤ^2+1
  let J := 2*(2 : ℝ)^(ν+1)
  let V := 2*Cp + G*Cl + F*B^2
  let U := F*((k+1 : ℕ)*b/Aₗ)^2*B^2*J
  let C := 2*V + 2*U + 8*(b+γ)^2 + F*B^2 + 1
  have hAlp : 0 < Aₗ := by linarith
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by dsimp [G, classBiasFluctuationConstant]; positivity
  have hCl : 0 ≤ Cl := by dsimp [Cl]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro A hal hau n p d θ ℓ hd hD hsource hscale c hc1 t t₁ ht htt htdef
    hEff hr₁ hcap hp hn hu hη hbudget hhigh
  have hA := hAₗ.trans hal
  have hA₀ := hAlp.trans_le hal
  let K := observedCovariance (diagonal d) c
  let r := A*max t (c:ℝ)
  let β := sourceObserved d c 1 θ
  let η := (classEigenvalueCount {d} (2*t) : ℝ)/n
  let S := classStructuredRate n {d} c σsq ν 1
  let P := instancePerturbationRate d θ c
  let e := gaussianComparisonError n
  let T := S+P+e
  have hK := observedCovariance_posSemidef_of_nonneg (posSemidef_diagonal_iff.mpr hd) c
  have hr : 0 < r := mul_pos hA₀ (lt_max_of_lt_left ht)
  have hKnorm : ‖K‖ ≤ F := by
    rw [show K = diagonal (fun i => (c : ℝ)+d i) from observedCovariance_diagonal d c,
      l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hF).2
    intro i
    change |(c : ℝ)+d i| ≤ F
    apply abs_le.mpr
    exact ⟨(neg_nonpos.mpr hF).trans (add_nonneg c.val_nonneg (hd i)),
      (add_le_add hc1 ((hD i).trans (le_max_right 0 D))).trans_eq (add_comm ..)⟩
  have hβ : ‖β‖^2 ≤ B^2 := (instanceObserved_norm_sq_le d hd θ c).trans
    (pow_le_pow_left₀ (norm_nonneg _) hsource.norm_lt.le 2)
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty _) _ _ _ _
  have hP : 0 ≤ P := by
    dsimp only [P,instancePerturbationRate]
    exact Finset.sum_nonneg fun i _ => by positivity [hd i]
  have he : 0 ≤ e := Real.exp_nonneg _
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hSP : S+P ≤ T := le_add_of_nonneg_right he
  have hST := (le_add_of_nonneg_right hP).trans hSP
  have hPT := (le_add_of_nonneg_left hS).trans hSP
  have heT : e ≤ T := le_add_of_nonneg_left (add_nonneg hS hP)
  have hsize : effectiveDimension K r/n ≤ biasComparisonTolerance := by
    have h := effectiveDimension_div_le_tuned (Set.mem_singleton d) hd (1 :
      Covariance p) (by simp) c
      hEff hE ht hA hr₁ hp
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact h.trans hbudget
  have hpop : sourcePopulationBias (k+1) d c r β ≤ Cp*T :=
    (sourcePopulationBias_mono d hd c β (k+1) hr (mul_le_mul_of_nonneg_right hau
      (ht.trans_le (le_max_left ..)).le)).trans ((hpopulation d θ c σsq
        hd hsource hscale ht htt htdef).trans
      (mul_le_mul_of_nonneg_left hSP hCp.le))
  have hloc : (η+((c:ℝ)/r)^2)*sourceLocalizedNorm d c r β ≤ Cl*T :=
    (instanceBiasFluctuation_at_tuning d hd θ hsource.norm_lt.le c
      σsq hσ ht htdef hA₀ hcap hη).trans
      (mul_le_mul (by dsimp [Cl]; gcongr) hSP (add_nonneg hS hP) hCl)
  have hfl := gaussianBiasFluctuation_le_count k (Set.mem_singleton d) hd c hEff hE ht
    (mul_le_mul hA (le_max_left ..) ht.le hA₀.le) hr₁ hp hη
  change gaussianBiasFluctuation n k K r ≤ G*(η+((c:ℝ)/r)^2) at hfl
  have hloc₀ : 0 ≤ sourceLocalizedNorm d c r β := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (add_nonneg (hd i) c.val_nonneg) hr.le)
  have herr := mul_le_mul (mul_le_mul hKnorm hβ (sq_nonneg _) hF) heT he
    (mul_nonneg hF (sq_nonneg _))
  have hresBudget : gaussianResolventBiasBudget n k K r β ≤ V*T := by
    dsimp only [gaussianResolventBiasBudget, K]
    rw [diagonalPopulationBias_eq_sum d hd c hr (k+1) β, diagonalLocalizedBias_eq_sum d hd c hr β]
    change 2*sourcePopulationBias (k+1) d c r β +
      gaussianBiasFluctuation n k K r*sourceLocalizedNorm d c r β +
      ‖K‖*‖β‖^2*e ≤ V*T
    have hfloc := (mul_le_mul_of_nonneg_right hfl hloc₀).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hloc hG))
    dsimp only [V]
    linarith only [mul_le_mul_of_nonneg_left hpop (by norm_num : (0:ℝ) ≤ 2), hfloc, herr,
      show (2*Cp+G*Cl+F*B^2)*T = 2*(Cp*T)+G*(Cl*T)+F*B^2*T by ring]
  have hres := (gaussian_resolventBias_bound k hK hr hn β hsize hu).trans
    (ENNReal.ofReal_le_ofReal hresBudget)
  by_cases hlocal : 0 < c ∧ effectiveDimension K (γ*c)/n ≤ biasComparisonTolerance
  · obtain ⟨hc, hsmall⟩ := hlocal
    have hδ : 0 < γ*(c : ℝ) := mul_pos hγ hc
    apply (gaussian_thresholdBias_expected_local (a := b*(c : ℝ))
      (observedCovariance_posDef (posSemidef_diagonal_iff.mpr hd) hc)
      hr hδ hn (k+1) β hsmall hu (mul_nonneg hV hT) hres).trans
    apply ENNReal.ofReal_le_ofReal
    have hcut : (c : ℝ)^2*quadraticLoss K⁻¹ β = P := by
      rw [show β = predictiveCoefficient (diagonal d) c θ by
        simp only [β,sourceObserved_eq_predictive d hd hc, diagonalSource_one]]
      exact (instancePerturbationRate_eq_quadraticLoss d hd θ hc).symm
    have hcut' : 8*(b*(c:ℝ)+γ*c)^2*quadraticLoss K⁻¹ β ≤ 8*(b+γ)^2*T := by
      calc _ = 8*(b+γ)^2*((c:ℝ)^2*quadraticLoss K⁻¹ β) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (hcut.le.trans hPT) (by positivity)
    change 2*(V*T) + 8*(b*(c:ℝ)+γ*c)^2*quadraticLoss K⁻¹ β + ‖K‖*‖β‖^2*e ≤ C*T
    dsimp only [C]
    nlinarith only [hcut', herr, mul_nonneg hU hT, hT]
  · have hct : (c:ℝ) ≤ t ∧ ((c:ℝ)/t)^2 ≤ t^ν := by
      by_cases hc : 0 < c
      · exact hhigh hc (lt_of_not_ge fun hs => hlocal ⟨hc,hs⟩)
      · have hz : c=0 := le_antisymm (le_of_not_gt hc) bot_le
        simp [hz, ht.le, Real.rpow_nonneg ht.le ν]
    let a := ((k+1:ℕ):ℝ)*b/A
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hcoef : ((k+1:ℕ):ℝ)*((b*c)/r) = a*((c:ℝ)/t) := by
      dsimp [r,a]
      rw [max_eq_left hct.1]
      ring
    have hm₀ : 0 ≤ min 1 (a*((c:ℝ)/t)) := le_min zero_le_one (by positivity)
    have hm : (min 1 (a*((c:ℝ)/t)))^2 ≤ a^2*((c:ℝ)/t)^2 := by
      rw [← mul_pow]; gcongr; exact min_le_right ..
    have hclean : t^ν ≤ J*S := by
      simpa only [one_pow, one_mul] using crossover_clean_le_classStructuredRate
        (Set.singleton_nonempty d) c σsq (by linarith : 0 ≤ ν) ht htdef hct.1
    have hcut : ‖K‖*(min 1 (((k+1:ℕ):ℝ)*((b*c)/r))*‖β‖)^2 ≤ U*T := by
      rw [hcoef, mul_pow]
      have hm' := hm.trans (mul_le_mul_of_nonneg_left (hct.2.trans (hclean.trans
        (mul_le_mul_of_nonneg_left hST hJ))) (sq_nonneg a))
      calc _ ≤ F*((a^2*(J*T))*B^2) := mul_le_mul hKnorm (mul_le_mul hm' hβ
        (sq_nonneg _) (by positivity))
               (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hF
           _ ≤ F*(((((k+1:ℕ):ℝ)*b/Aₗ)^2*(J*T))*B^2) := by
            have hcoefLe : a ≤ ((k+1:ℕ):ℝ)*b/Aₗ :=
              div_le_div_of_nonneg_left (by positivity) hAlp hal
            gcongr
           _ = _ := by dsimp only [U]; ring
    refine (thresholdBias_expected_uniform hK hr (mul_nonneg hb c.val_nonneg)
      (k+1) β (gaussianRows n K)
      (mul_nonneg hV hT) hres).trans (ENNReal.ofReal_le_ofReal ?_)
    change 2*(V*T) + 2*‖K‖*(min 1 (((k+1:ℕ):ℝ)*((b*c)/r))*‖β‖)^2 ≤ C*T
    dsimp only [C]
    nlinarith only [hcut, mul_nonneg (sq_nonneg (b+γ)) hT,
      mul_nonneg (mul_nonneg hF (sq_nonneg B)) hT, hT]

/-- The squared bias for the actual observed coefficient is bounded by the two
instance rates and the finite-sample Gaussian comparison error. The constant
precedes the spectrum, the dimension and the signal. -/
theorem gaussian_thresholdBias_instanceRate (k : ℕ) {A b γ E φ D ν L H B t₂ : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hA : 2 ≤ A) (hb : 0 ≤ b) (hγ : 0 < γ)
    (hE : 0 ≤ E) (hφ : 0 ≤ φ) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ))
    (hL : 0 ≤ L) (hH : 0 ≤ H) (ht₂ : 0 < t₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n p : ℕ} (d : Fin p → ℝ) (θ : Feature p) {ℓ : ℝ},
      (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) → TwoSidedInstanceSource d θ ν ℓ H B →
      HasScaleRegularity {d} L t₂ → ∀ (c : ℝ≥0), (c : ℝ) ≤ 1 → ∀ {t t₁ : ℝ},
      0 < t → t ≤ t₂ → t = cleanCrossoverScale n {d} 1 ν σsq →
      HasEffectiveDimensionBound {d} E t₁ → A*max t (c : ℝ) ≤ t₁ → A*max t (c : ℝ) ≤ 1 →
      (p : ℝ)/n ≤ φ → 0 < n → 1 ≤ (n : ℝ)/(32*7200^2) →
      (classEigenvalueCount {d} (2*t) : ℝ)/n ≤ 1 →
      E*((classEigenvalueCount {d} (2*t) : ℝ)/n)+φ/A ≤ biasComparisonTolerance →
      (0 < c → biasComparisonTolerance <
        effectiveDimension (observedCovariance (diagonal d) c) (γ*c)/n →
        (c : ℝ) ≤ t ∧ ((c : ℝ)/t)^2 ≤ t^ν) →
      gaussianThresholdBias n (k+1) (observedCovariance (diagonal d) c)
        (A*max t (c : ℝ)) (b*c) (sourceObserved d c 1 θ) ≤
        ENNReal.ofReal (C*(classStructuredRate n {d} c σsq ν 1 +
          instancePerturbationRate d θ c + gaussianComparisonError n)) := by
  obtain ⟨C,hC,h⟩ := gaussian_thresholdBias_instanceRate_band (D:=D) (B:=B) k σsq hσ hA le_rfl
    hb hγ hE hφ hν hq hL hH ht₂
  exact ⟨C,hC,h le_rfl le_rfl⟩

end Papers.arxiv_2612_42617
