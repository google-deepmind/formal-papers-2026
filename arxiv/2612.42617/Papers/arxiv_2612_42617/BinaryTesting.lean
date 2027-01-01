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

public import Papers.arxiv_2612_42617.ReferenceFano
public import Papers.arxiv_2612_42617.RotationSeparation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Binary testing for the reference and one rotation

The Bernoulli divergence controls the squared probability difference on the decision
event. The resulting two-point inequality applies to the joint observed training law.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

private theorem mul_log_ratio (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div ha hb, mul_sub]

/-- Holding the first probability fixed, the excess over the quadratic bound
decreases on the interval from the reference probability to the first probability. -/
private theorem bernoulli_quadratic_le_of_le {p q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hqp : q ≤ p) (hp : p ≤ 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) +
      (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  let f (x : ℝ) := -p * Real.log x - (1 - p) * Real.log (1 - x) - 2 * (p - x) ^ 2
  have hf : ContinuousOn f (Icc q p) := by
    have hleft : ContinuousOn (fun x : ℝ => -p * Real.log x) (Icc q p) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => (hq.trans_le hx.1).ne')
    have hright : ContinuousOn (fun x : ℝ => (1 - p) * Real.log (1 - x)) (Icc q p) := by
      rcases eq_or_lt_of_le hp with rfl | hp'
      · simpa using (continuousOn_const (c := (0 : ℝ)) (s := Icc q 1))
      · exact continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.log
          fun x hx => (sub_pos.mpr (hx.2.trans_lt hp')).ne')
    exact (hleft.sub hright).sub (by fun_prop)
  let slope (x : ℝ) := (x - p) * (1 - 2 * x) ^ 2 / (x * (1 - x))
  have hf' (x : ℝ) (hx : x ∈ interior (Icc q p)) : HasDerivAt f (slope x) x := by
    rw [interior_Icc] at hx
    have hx₀ := hq.trans hx.1
    have hx₁ := hx.2.trans_le hp
    have hd := (((Real.hasDerivAt_log hx₀.ne').const_mul (-p)).sub
      ((((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx₁).ne').const_mul (1 - p))).sub
      (((((hasDerivAt_id x).const_sub p).pow 2)).const_mul 2)
    convert hd using 1
    · rfl
    · dsimp [slope]
      field_simp [hx₀.ne', (sub_pos.mpr hx₁).ne']
      ring
  have hanti : AntitoneOn f (Icc q p) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc q p) hf
      (fun x hx => (hf' x hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hf' x hx).deriv]
    rw [interior_Icc] at hx
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) (sq_nonneg _))
      (mul_nonneg (hq.trans hx.1).le (sub_nonneg.mpr (hx.2.le.trans hp)))
  have h := hanti (left_mem_Icc.mpr hqp) (right_mem_Icc.mpr hqp) hqp
  dsimp [f] at h
  rw [mul_log_ratio p hq.ne', mul_log_ratio (1 - p) (sub_pos.mpr hq₁).ne']
  linarith

/-- Bernoulli KL dominates twice the squared success-probability difference.
The first distribution may be concentrated at either label. -/
theorem two_mul_sq_le_bernoulliKL {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) +
      (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  rcases le_total q p with h | h
  · exact bernoulli_quadratic_le_of_le hq₀ hq₁ h hp₁
  · have hh := bernoulli_quadratic_le_of_le (p := 1 - p) (q := 1 - q)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [sub_sub_cancel, sub_sub_cancel] at hh
    linarith

/-- Pinsker's bound for a single measurable event, including reference probabilities
zero and one. Those endpoints follow from absolute continuity whenever KL is finite. -/
theorem ofReal_two_mul_sq_event_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) :
    ENNReal.ofReal (2 * (μ.real A - ν.real A) ^ 2) ≤ klDiv μ ν := by
  classical
  rcases eq_or_ne (klDiv μ ν) ∞ with htop | hfin
  · rw [htop]
    exact le_top
  have hac := (klDiv_ne_top_iff.mp hfin).1
  by_cases hz : ν A = 0
  · simp [Measure.real, hz, hac hz]
  by_cases ho : ν Aᶜ = 0
  · have hm : μ.real Aᶜ = 0 := by simp [Measure.real, hac ho]
    have hn : ν.real Aᶜ = 0 := by simp [Measure.real, ho]
    have heq : μ.real A = ν.real A := by
      linarith [probReal_add_probReal_compl (μ := μ) hA, probReal_add_probReal_compl (μ := ν) hA]
    simp [heq]
  let g (x : Ω) : Bool := decide (x ∈ A)
  have htrue : g ⁻¹' {true} = A := by ext x; simp [g]
  have hfalse : g ⁻¹' {false} = Aᶜ := by ext x; simp [g]
  have hg : Measurable g := measurable_to_bool (htrue ▸ hA)
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hatoms (b : Bool) : (ν.map g) {b} ≠ 0 := by
    rw [Measure.map_apply hg (measurableSet_singleton _)]
    cases b
    · rwa [hfalse]
    · rwa [htrue]
  refine le_trans ?_ (klDiv_map_le μ ν hg)
  rw [klDiv_bool_eq hatoms]
  simp only [map_measureReal_apply hg (measurableSet_singleton _), htrue, hfalse]
  have hcomp (η : Measure Ω) [IsProbabilityMeasure η] : η.real Aᶜ = 1 - η.real A := by
    linarith [probReal_add_probReal_compl (μ := η) hA]
  have hpos : 0 < ν.real A := lt_of_le_of_ne (measureReal_nonneg) (((measureReal_ne_zero_iff
    (measure_ne_top ν A)).mpr hz).symm)
  have hcpos : 0 < ν.real Aᶜ := lt_of_le_of_ne (measureReal_nonneg) (((measureReal_ne_zero_iff
    (measure_ne_top ν Aᶜ)).mpr ho).symm)
  rw [hcomp, hcomp]
  apply ENNReal.ofReal_le_ofReal
  exact two_mul_sq_le_bernoulliKL measureReal_nonneg
    (by linarith [hcomp μ, measureReal_nonneg (μ := μ) (s := Aᶜ)])
    hpos (by
      linarith [hcomp ν])
/-- For two equally likely hypotheses, joint KL at most one eighth gives every
measurable decision rule average error at least three eighths. -/
theorem three_eighths_le_averageTestingError_of_klDiv_le {Ω : Type*} [MeasurableSpace Ω]
    (P₀ Pv : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure Pv]
    (test : Ω → Fin 2) (htest : Measurable test)
    (hkl : klDiv Pv P₀ ≤ ENNReal.ofReal (1 / 8)) :
    ENNReal.ofReal (3 / 8) ≤ averageTestingError ![P₀, Pv] test := by
  let A : Set Ω := test ⁻¹' {1}
  have hA : MeasurableSet A := htest (measurableSet_singleton 1)
  have hs := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 8)).mp
    ((ofReal_two_mul_sq_event_le_klDiv Pv P₀ hA).trans hkl)
  have hgap : Pv.real A - P₀.real A ≤ 1 / 4 := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 4) h]
  have hzero : {x | test x ≠ 0} = A := by
    ext x
    change test x ≠ 0 ↔ test x = 1
    omega
  have hone : {x | test x ≠ 1} = Aᶜ := rfl
  rw [averageTestingError, Fin.sum_univ_two, Fintype.card_fin, hzero, hone]
  change ENNReal.ofReal (3 / 8) ≤ (P₀ A + Pv Aᶜ) / 2
  have hsum : 3 / 4 ≤ P₀.real A + Pv.real Aᶜ := by
    linarith [probReal_add_probReal_compl (μ := Pv) hA]
  have henn := ENNReal.ofReal_le_ofReal hsum
  rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
    ofReal_measureReal, ofReal_measureReal] at henn
  calc
    ENNReal.ofReal (3 / 8) = ENNReal.ofReal (3 / 4) / 2 := by
      rw [show (3 / 8 : ℝ) = (3 / 4) / 2 by norm_num, ENNReal.ofReal_div_of_pos
        (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    _ ≤ _ := ENNReal.div_le_div_right henn _

/-- The reference and one rotation at the testing angle give a worst-case
learning-risk bound when their common KL budget is at most one eighth. -/
theorem ofReal_le_max_planeRotationPair_learningRisk_of_klDiv
    {n p : ℕ} (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (k : Fin p) (hdk : 0 < d k)
    {c σ₀sq : ℝ≥0} (hc : 0 < c) (hσ : 0 < σ₀sq) (T : Finset (Fin p)) (hk : k ∉ T)
    (hT : ∀ j ∈ T, d j ≤ (c : ℝ)) (v : Fin p → ℝ)
    (hv : ∀ j, j ∉ T → v j = 0) (hunit : v ⬝ᵥ v = 1)
    {ν R cMax dMax ε₀ t : ℝ} (hν : 1 ≤ ν) (hcMax : (c : ℝ) ≤ cMax) (hdMax : d k ≤ dMax)
    (hε : 0 ≤ ε₀ ∧ ε₀ ≤ 1) (ht₀ : 0 ≤ t)
    (ht : t ^ 2 = ε₀ * min 1 ((T.card : ℝ) / n) * ((c : ℝ) / ((c : ℝ) + d k)))
    (hbudget : (1 / 2 + (9 / 8 : ℝ) * (R ^ 2 * cMax * dMax ^ (ν - 1) / (σ₀sq : ℝ))) *
      (ε₀ * (T.card : ℝ)) ≤ 1 / 8)
    {μ₀ μv : Measure (LatentTraining n p)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μv]
    (hdesign₀ : HasTrainingDesign μ₀ (diagonal d) c)
    (hdesignv : HasTrainingDesign μv (planeRotation k v t * diagonal d * (planeRotation k v t)ᵀ) c)
    (hnoise₀ : HasLaw (Prod.snd : LatentTraining n p → Response n) (gaussianResponseLaw 0 σ₀sq) μ₀)
    (hnoisev : HasLaw (Prod.snd : LatentTraining n p → Response n) (gaussianResponseLaw 0 σ₀sq) μv)
    (hind₀ : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ₀)
    (hindv : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μv)
    (fit : ObservedTraining n p → Feature p) (hfit : Measurable fit) :
    let θ₀ : Feature p := EuclideanSpace.single k (R * d k ^ ((ν - 1) / 2))
    let U := planeRotation k v t
    ENNReal.ofReal (3 / 128 * ε₀ * min 1 ((T.card : ℝ) / n) *
      (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3)) ≤
      max (learningRisk (observedTrainingLaw μ₀ θ₀) (diagonal d) c θ₀ fit)
        (learningRisk (observedTrainingLaw μv (rotateFeature U θ₀))
          (U * diagonal d * Uᵀ) c (rotateFeature U θ₀) fit) := by
  intro θ₀ U
  let P₀ := observedTrainingLaw μ₀ θ₀
  let Pv := observedTrainingLaw μv (rotateFeature U θ₀)
  have : IsProbabilityMeasure P₀ := by dsimp [P₀, observedTrainingLaw]; infer_instance
  have : IsProbabilityMeasure Pv := by dsimp [Pv, observedTrainingLaw]; infer_instance
  have hkl : klDiv Pv P₀ ≤ ENNReal.ofReal (1 / 8) :=
    (klDiv_observedTrainingLaw_planeRotation_testingAngle_le hn d hd k hdk v t T hk hv hunit
      hc hσ hT hν hcMax hdMax hε ht hdesign₀ hdesignv hnoise₀ hnoisev hind₀ hindv).trans
      (ENNReal.ofReal_le_ofReal hbudget)
  calc
    _ = ENNReal.ofReal (ε₀ * min 1 ((T.card : ℝ) / n) *
        (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3) / 16) *
        ENNReal.ofReal (3 / 8) := by
      rw [← ENNReal.ofReal_mul' (by norm_num : 0 ≤ (3 / 8 : ℝ))]
      congr 1
      ring
    _ ≤ _ := mul_testingError_le_max_planeRotationPair_learningRisk P₀ Pv d hd k hdk hc ν R t ht₀
      T hk v hv hunit hε ht fit hfit (fun test htest =>
        three_eighths_le_averageTestingError_of_klDiv_le P₀ Pv test htest hkl)

end Papers.arxiv_2612_42617
