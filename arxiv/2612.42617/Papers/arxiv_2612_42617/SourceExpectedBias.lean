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

public import Papers.arxiv_2612_42617.BiasFluctuationScale
public import Papers.arxiv_2612_42617.BiasCutoffRegimes

/-! # Expected prediction bias over a latent source ball -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ENNReal

namespace Papers.arxiv_2612_42617

/-- The normalized effective dimension allowed by the proved covariance comparison. -/
noncomputable abbrev biasComparisonTolerance : ℝ := 1 / (32 * 7200^2)

/-- The expected squared prediction bias for the proposed Gaussian-design estimator. -/
noncomputable def gaussianThresholdBias (n q : ℕ) {p : ℕ}
    (K : Covariance p) (r a : ℝ) (β : Feature p) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (quadraticLoss K (spectralBias (thresholdTikhonov
    q r a) β X)) ∂gaussianRows n K

/-- A single constant controls both cutoff regimes for every admissible spectrum and
latent source witness, with the exceptional probability still visible. -/
theorem gaussian_thresholdBias_sourceRate_band (k : ℕ) {Aₗ Aᵤ b γ E φ Λ D M ν R : ℝ} (σsq : ℝ≥0)
    (hσ : 0 < σsq) (hAₗ : 2 ≤ Aₗ) (hAᵤ : Aₗ ≤ Aᵤ) (hb : 0 ≤ b) (hγ : 0 < γ) (hE : 0 ≤ E)
    (hφ : 0 ≤ φ) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hν : 1 ≤ ν) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ}, Aₗ ≤ A → A ≤ Aᵤ → ∀ {n p : ℕ} {spectra :
      Set (Fin p → ℝ)} {d : Fin p → ℝ}
      (_hmem : d ∈ spectra) (_hd : ∀ i, 0 ≤ d i) (_hD : ∀ i, d i ≤ D) (c : ℝ≥0) (_hcM : (c:ℝ) ≤ M)
      {t t₁ : ℝ} (_ht : 0 < t) (_htdef : t = cleanCrossoverScale n spectra R ν σsq)
      (_hEff : HasEffectiveDimensionBound spectra E t₁) (_hr₁ : A*max t (c:ℝ) ≤ t₁)
      (_hcap : A*max t (c:ℝ) ≤ Λ) (_hp : (p:ℝ)/n ≤ φ) (_hn : 0 < n)
      (_hu : 1 ≤ (n:ℝ)/(32*7200^2)) (_hη : (classEigenvalueCount spectra (2*t):ℝ)/n ≤ 1)
      (_hbudget : E*((classEigenvalueCount spectra (2*t):ℝ)/n) + φ/A ≤ biasComparisonTolerance)
      (_hhigh : 0 < c → biasComparisonTolerance <
        effectiveDimension (observedCovariance (diagonal d) c) (γ*c)/n →
        (c:ℝ) ≤ t ∧ ((c:ℝ)/t)^2 ≤ t^ν)
      (w : Feature p) (_hw : ‖w‖ ≤ R),
      gaussianThresholdBias n (k+1) (observedCovariance (diagonal d) c)
        (A*max t (c:ℝ)) (b*c) (sourceObserved d c ν w) ≤
      ENNReal.ofReal (C * (classStructuredRate n spectra c σsq ν R +
        sourcePerturbationRate d c ν R + gaussianComparisonError n)) := by
  let F := max 0 D + M
  let W := (max 0 D)^(ν-1)
  let N := W * R^2
  let J := 2 * (2:ℝ)^(ν+1)
  let H := classBiasFluctuationConstant k E φ
  let Cp := Aᵤ^ν*J + Aᵤ^2
  let Cl := ((2:ℝ)^ν/(σsq:ℝ) * Λ * N * J) + (Aᵤ^2+1)
  let V := 2*Cp + H*Cl + F*N
  let U := F * (((k+1:ℕ):ℝ)*b/Aₗ)^2 * W * J
  let C := 2*V + 2*U + 8*(b+γ)^2 + F*N
  have hAᵤ₀ : 0 < Aᵤ := by linarith
  have hAₗ₀ : 0 < Aₗ := by linarith
  have hF : 0 ≤ F := add_nonneg (le_max_left ..) hM
  have hW : 0 ≤ W := Real.rpow_nonneg (le_max_left ..) _
  have hN : 0 ≤ N := mul_nonneg hW (sq_nonneg _)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hH : 0 ≤ H := by dsimp [H, classBiasFluctuationConstant]; positivity
  have hCp : 0 ≤ Cp := by dsimp only [Cp]; positivity
  have hCl : 0 ≤ Cl := by dsimp only [Cl]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro A hal hau n p spectra d hmem hd hD c hcM t t₁ ht htdef hEff hr₁
    hcap hp hn hu hη hbudget hhigh w hw
  have hA := hAₗ.trans hal
  have hA₀ : 0 < A := by linarith
  let K := observedCovariance (diagonal d) c
  let r := A*max t (c:ℝ)
  let β := sourceObserved d c ν w
  let η := (classEigenvalueCount spectra (2*t):ℝ)/n
  let S := classStructuredRate n spectra c σsq ν R
  let P := sourcePerturbationRate d c ν R
  let e := gaussianComparisonError n
  let T := S + P + e
  have hK := observedCovariance_posSemidef_of_nonneg (posSemidef_diagonal_iff.mpr hd) c
  have hr : 0 < r := mul_pos hA₀ (lt_max_of_lt_left ht)
  have hKnorm : ‖K‖ ≤ F := by
    rw [show K = diagonal (fun i => (c : ℝ) +
      d i) from observedCovariance_diagonal d c, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hF).2
    intro i
    change |(c : ℝ) + d i| ≤ F
    apply abs_le.mpr
    exact ⟨le_trans (neg_nonpos.mpr hF) (add_nonneg c.val_nonneg (hd i)),
      (add_le_add hcM ((hD i).trans (le_max_right 0 D))).trans_eq (add_comm ..)⟩
  have hβ : ‖β‖^2 ≤ N := sourceObserved_norm_sq_le d hd hD c.val_nonneg hν w hw
  have hS : 0 ≤ S := classStructuredRate_nonneg ⟨d,hmem⟩ _ _ _ _
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg R) (NNReal.coe_nonneg _)
  have he : 0 ≤ e := Real.exp_nonneg _
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hsT : S ≤ T := by dsimp only [T]; linarith
  have hpT : P ≤ T := by dsimp only [T]; linarith
  have heT : e ≤ T := by dsimp only [T]; linarith
  have hsize : effectiveDimension K r / n ≤ biasComparisonTolerance := by
    have h := effectiveDimension_div_le_tuned hmem hd (1 : Covariance p) (by simp) c
      hEff hE ht hA hr₁ hp
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact h.trans hbudget
  obtain ⟨hpop, hloc⟩ := sourceBias_sums_at_class_tuning hmem hd hD c
    σsq hσ ht htdef hA₀ hcap hν hq w hw hη
  change sourcePopulationBias (k+1) d c r β ≤ A^ν*J*S + A^2*P at hpop
  change (η+((c:ℝ)/r)^2)*sourceLocalizedNorm d c r β ≤
    ((2:ℝ)^ν/σsq * Λ*N*J)*S + (A^2+1)*P at hloc
  have hpop' : sourcePopulationBias (k+1) d c r β ≤ Cp*T := by
    apply hpop.trans
    dsimp only [Cp]; rw [add_mul]; gcongr
  have hloc' : (η+((c:ℝ)/r)^2)*sourceLocalizedNorm d c r β ≤ Cl*T := by
    apply hloc.trans
    dsimp only [Cl]; rw [add_mul _ _ T]; gcongr
  have hscale : 2*t ≤ r := mul_le_mul hA (le_max_left ..) ht.le hA₀.le
  have hfl := gaussianBiasFluctuation_le_count k hmem hd c hEff hE ht hscale hr₁ hp hη
  change gaussianBiasFluctuation n k K r ≤ H * (η+((c:ℝ)/r)^2) at hfl
  have hloc₀ : 0 ≤ sourceLocalizedNorm d c r β := by
    change 0 ≤ ∑ i, r^2*(β i)^2/(d i+c+r)
    exact Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (add_nonneg (hd i) c.val_nonneg) hr.le)
  have hbudget' : gaussianResolventBiasBudget n k K r β ≤ V*T := by
    dsimp only [gaussianResolventBiasBudget, K]
    rw [diagonalPopulationBias_eq_sum d hd c hr (k+1) β, diagonalLocalizedBias_eq_sum d hd c hr β]
    change 2*sourcePopulationBias (k+1) d c r β +
      gaussianBiasFluctuation n k K r*sourceLocalizedNorm d c r β +
      ‖K‖*‖β‖^2*e ≤ V*T
    have hrandom := (mul_le_mul_of_nonneg_right hfl hloc₀).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hloc' hH))
    have herr := mul_le_mul (mul_le_mul hKnorm hβ (sq_nonneg _) hF) heT he (mul_nonneg hF hN)
    dsimp only [V]
    linarith only [mul_le_mul_of_nonneg_left hpop' (by norm_num : (0:ℝ) ≤ 2), hrandom, herr,
      show (2*Cp + H*Cl + F*N)*T = 2*(Cp*T)+H*(Cl*T)+F*N*T by ring]
  have hres := (gaussian_resolventBias_bound k hK hr hn β hsize hu).trans
    (ENNReal.ofReal_le_ofReal hbudget')
  by_cases hlocal : 0 < c ∧ effectiveDimension K (γ*c)/n ≤ biasComparisonTolerance
  · obtain ⟨hc, hsmall⟩ := hlocal
    have hδ : 0 < γ*(c:ℝ) := mul_pos hγ hc
    have hi := gaussian_thresholdBias_expected_local (a :=
      b*(c:ℝ)) (observedCovariance_posDef (posSemidef_diagonal_iff.mpr hd) hc)
      hr hδ hn (k+1) β hsmall hu (mul_nonneg hV hT) hres
    apply hi.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcut : (c:ℝ)^2*quadraticLoss K⁻¹ β ≤ P :=
      (diagonalCutoffPenalty_eq_sum d hd hc β).le.trans
        (sourceCutoff_measurement_bound d hd c.val_nonneg hν w hw)
    have hcut' : 8*(b*(c:ℝ)+γ*c)^2*quadraticLoss K⁻¹ β ≤ 8*(b+γ)^2*T := by
      calc _ = 8*(b+γ)^2*((c:ℝ)^2*quadraticLoss K⁻¹ β) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (hcut.trans hpT) (by positivity)
    have herr := mul_le_mul (mul_le_mul hKnorm hβ (sq_nonneg _) hF) heT he (mul_nonneg hF hN)
    change 2*(V*T) + 8*(b*(c:ℝ)+γ*c)^2*quadraticLoss K⁻¹ β + ‖K‖*‖β‖^2*e ≤ C*T
    dsimp only [C]
    nlinarith only [hcut', herr, mul_nonneg hU hT]
  · have hct : (c:ℝ) ≤ t ∧ ((c:ℝ)/t)^2 ≤ t^ν := by
      by_cases hc : 0 < c
      · exact hhigh hc (lt_of_not_ge fun hs => hlocal ⟨hc,hs⟩)
      · have hz : c = 0 := le_antisymm (le_of_not_gt hc) (show (0:ℝ≥0) ≤ c from bot_le)
        simp [hz, ht.le, Real.rpow_nonneg ht.le ν]
    have hcut := highAffectedDimension_cutoffBudget_le_structured hmem hd hD K (k+1) hb hA₀
      c σsq w hw hν ht htdef hct.1 hct.2
    change ‖K‖ * (min 1 (((k+1:ℕ):ℝ) * ((b*c)/r)) * ‖β‖)^2 ≤
      (‖K‖ * (((k+1:ℕ):ℝ)*b/A)^2 * W * J) * S at hcut
    have hcT : ‖K‖ * (min 1 (((k+1:ℕ):ℝ) * ((b*c)/r)) * ‖β‖)^2 ≤ U*T := by
      apply hcut.trans
      dsimp only [U]; gcongr
    have hi := thresholdBias_expected_uniform hK hr (mul_nonneg hb c.val_nonneg)
      (k+1) β (gaussianRows n K)
      (mul_nonneg hV hT) hres
    refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
    change 2*(V*T) + 2*‖K‖*(min 1 (((k+1:ℕ):ℝ)*((b*c)/r))*‖β‖)^2 ≤ C*T
    dsimp only [C]
    nlinarith only [hcT, mul_nonneg (sq_nonneg (b+γ)) hT, mul_nonneg (mul_nonneg hF hN) hT]

/-- The source-ball finite bias bound at a fixed multiplier. -/
theorem gaussian_thresholdBias_sourceRate (k : ℕ) {A b γ E φ Λ D M ν R : ℝ} (σsq : ℝ≥0)
    (hσ : 0 < σsq) (hA : 2 ≤ A) (hb : 0 ≤ b) (hγ : 0 < γ) (hE : 0 ≤ E)
    (hφ : 0 ≤ φ) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hν : 1 ≤ ν) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n p : ℕ} {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
      (_hmem : d ∈ spectra) (_hd : ∀ i, 0 ≤ d i) (_hD : ∀ i, d i ≤ D) (c : ℝ≥0) (_hcM : (c:ℝ) ≤ M)
      {t t₁ : ℝ} (_ht : 0 < t) (_htdef : t = cleanCrossoverScale n spectra R ν σsq)
      (_hEff : HasEffectiveDimensionBound spectra E t₁) (_hr₁ : A*max t (c:ℝ) ≤ t₁)
      (_hcap : A*max t (c:ℝ) ≤ Λ) (_hp : (p:ℝ)/n ≤ φ) (_hn : 0 < n)
      (_hu : 1 ≤ (n:ℝ)/(32*7200^2)) (_hη : (classEigenvalueCount spectra (2*t):ℝ)/n ≤ 1)
      (_hbudget : E*((classEigenvalueCount spectra (2*t):ℝ)/n) + φ/A ≤ biasComparisonTolerance)
      (_hhigh : 0 < c → biasComparisonTolerance <
        effectiveDimension (observedCovariance (diagonal d) c) (γ*c)/n →
        (c:ℝ) ≤ t ∧ ((c:ℝ)/t)^2 ≤ t^ν)
      (w : Feature p) (_hw : ‖w‖ ≤ R),
      gaussianThresholdBias n (k+1) (observedCovariance (diagonal d) c)
        (A*max t (c:ℝ)) (b*c) (sourceObserved d c ν w) ≤
      ENNReal.ofReal (C * (classStructuredRate n spectra c σsq ν R +
        sourcePerturbationRate d c ν R + gaussianComparisonError n)) := by
  obtain ⟨C,hC,h⟩ := gaussian_thresholdBias_sourceRate_band (D:=D) (Λ:=Λ) (M:=M) (R:=R)
    k σsq hσ hA le_rfl hb hγ hE hφ hΛ hM hν hq
  exact ⟨C,hC,fun hmem => h le_rfl le_rfl hmem⟩

end Papers.arxiv_2612_42617
