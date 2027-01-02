/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianScoreMoments
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Population score moments after a change of fitted directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator

variable {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "θ" S:arg a:arg b:arg => scoreCovariance (Matrix.toBlocks₁₁ S) (Matrix.toBlocks₁₂ S)
  (Matrix.toBlocks₂₂ S) (ofLp a) (ofLp b)

private theorem mean_sq_bound {S : Matrix I I ℝ} (hS : S.PosSemidef)
    {M : ℝ} (hM : ‖S‖ ≤ M) (a a' : X) (b b' : Y)
    (ha : ‖a‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (j k : Fin 2) :
    |(θ S a b) j k - (θ S a' b') j k|^2 ≤ 8*M^2 *
      min (‖a-a'‖^2 + ‖b-b'‖^2) (‖a+a'‖^2 + ‖b+b'‖^2) := by
  have hM0 := (norm_nonneg S).trans hM
  have h (u : X) (v : Y) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      |(θ S a b) j k - (θ S u v) j k|^2 ≤ 8*M^2*(‖a-u‖^2+‖b-v‖^2) := by
    have hm := (gaussian_scoreMomentEntry_bounds hS hM a u b v ha hb hu hv j k).2.2.2
    rw [gaussian_scoreMomentEntry_mean hS, gaussian_scoreMomentEntry_mean hS] at hm
    apply ((sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hm).trans
    nlinarith only [mul_nonneg (sq_nonneg M) (sq_nonneg (‖a-u‖-‖b-v‖))]
  have hneg : (θ S (-a') (-b')) j k = (θ S a' b') j k := by
    rw [← gaussian_scoreMomentEntry_mean hS, ← gaussian_scoreMomentEntry_mean hS]
    simp only [scoreMomentEntry_neg_neg]
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 8*M^2)]
  apply le_min (h a' b' ha' hb')
  simpa only [hneg, sub_neg_eq_add] using h (-a') (-b') (by simpa) (by simpa)

/-- Population moment stability up to a common sign, for any dependent fitted pairs. -/
theorem gaussian_scoreMeanChange_bound (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Matrix I I ℝ} (hS : S.PosSemidef) {M : ℝ} (hM : ‖S‖ ≤ M)
    (a a' : Ω → X) (b b' : Ω → Y) (ha : AEMeasurable a P) (ha' : AEMeasurable a' P)
    (hb : AEMeasurable b P) (hb' : AEMeasurable b' P)
    (h1 : ∀ᵐ ω ∂P, ‖a ω‖ ≤ 1) (h2 : ∀ᵐ ω ∂P, ‖a' ω‖ ≤ 1)
    (h3 : ∀ᵐ ω ∂P, ‖b ω‖ ≤ 1) (h4 : ∀ᵐ ω ∂P, ‖b' ω‖ ≤ 1) (j k : Fin 2) :
    let m := fun ω ↦ |(θ S (a ω) (b ω)) j k - (θ S (a' ω) (b' ω)) j k|
    Integrable m P ∧ (∫ ω, m ω ∂P) ≤ (2*√2)*M * √(∫ ω,
      min (‖a ω-a' ω‖^2 + ‖b ω-b' ω‖^2) (‖a ω+a' ω‖^2 + ‖b ω+b' ω‖^2) ∂P) := by
  intro m
  let d := fun ω ↦ min (‖a ω-a' ω‖^2 + ‖b ω-b' ω‖^2) (‖a ω+a' ω‖^2 + ‖b ω+b' ω‖^2)
  have hdm : AEMeasurable d P := by dsimp [d]; fun_prop
  have hdpos (ω : Ω) : 0 ≤ d ω := le_min (by positivity) (by positivity)
  have hdi : Integrable d P := by
    apply (integrable_const (μ := P) (8:ℝ)).mono_nonneg hdm.aestronglyMeasurable
      (.of_forall hdpos)
    filter_upwards [h1,h2,h3,h4] with ω h₁ h₂ h₃ h₄
    apply (min_le_left _ _).trans
    have hx := (norm_sub_le (a ω) (a' ω)).trans (add_le_add h₁ h₂)
    have hy := (norm_sub_le (b ω) (b' ω)).trans (add_le_add h₃ h₄)
    nlinarith only [sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1+1) |>.2 hx,
      sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1+1) |>.2 hy]
  have hm : AEMeasurable m P := by
    dsimp [m]
    fin_cases j <;> fin_cases k <;> simp [scoreCovariance, dotProduct, mulVec] <;> fun_prop
  have hsq : ∀ᵐ ω ∂P, (m ω)^2 ≤ 8*M^2*d ω := by
    filter_upwards [h1,h2,h3,h4] with ω h₁ h₂ h₃ h₄
    exact mean_sq_bound hS hM _ _ _ _ h₁ h₂ h₃ h₄ j k
  have hmi : Integrable (fun ω ↦ (m ω)^2) P := (hdi.const_mul (8*M^2)).mono_nonneg
    (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ ↦ sq_nonneg _) hsq
  have hm2 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hmi
  refine ⟨hm2.integrable one_le_two, ?_⟩
  have hv := variance_nonneg m P
  rw [variance_eq_sub hm2] at hv
  have hi := integral_mono_ae hmi (hdi.const_mul _) hsq
  rw [integral_const_mul] at hi
  have hmle : (∫ ω, m ω ∂P)^2 ≤ 8*M^2*(∫ ω, d ω ∂P) := (sub_nonneg.mp hv).trans hi
  calc
    _ ≤ √(8*M^2*(∫ ω, d ω ∂P)) := le_sqrt_of_sq_le hmle
    _ = _ := by
      have hM0 := (norm_nonneg S).trans hM
      have h8 : √(8:ℝ) = 2*√2 := by
        rw [show (8:ℝ) = 2^2*2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      rw [sqrt_mul (by positivity), sqrt_mul (by positivity), h8, sqrt_sq hM0]
end Papers.arxiv_2612_50207
