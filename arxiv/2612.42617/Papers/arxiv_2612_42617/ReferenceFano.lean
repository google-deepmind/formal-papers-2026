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

public import Papers.arxiv_2612_42617.TestingReduction
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Papers.arxiv_2612_42617.GaussianResponseKL
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.UniformOn

/-!
# The finite reference form of Fano's inequality

Compare the labeled experiment with the law under which the observation has the
common reference distribution independently of the uniform true label.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2612_42617

/-- The two-atom KL formula when the reference gives positive mass to both labels. -/
theorem klDiv_bool_eq {μ ν : Measure Bool} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ∀ b : Bool, ν {b} ≠ 0) :
    klDiv μ ν = ENNReal.ofReal
      (μ.real {true} * Real.log (μ.real {true} / ν.real {true}) +
        μ.real {false} * Real.log (μ.real {false} / ν.real {false})) := by
  have hac : μ ≪ ν := by
    intro s hs
    have hempty : s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hν b (nonpos_iff_eq_zero.mp ((measure_mono
        (Set.singleton_subset_iff.mpr hb)).trans_eq hs))
    simp [hempty]
  have hrd (b : Bool) : (μ.rnDeriv ν b).toReal = μ.real {b} / ν.real {b} := by
    have h := congrArg (fun m : Measure Bool => m {b}) (Measure.withDensity_rnDeriv_eq μ ν hac)
    rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton] at h
    have hdiv := (ENNReal.eq_div_iff (hν b) (measure_ne_top ν _)).mpr
      (by simpa only [mul_comm] using h)
    simpa only [Measure.real, ENNReal.toReal_div] using congrArg ENNReal.toReal hdiv
  have hf : Integrable (llr μ ν) μ := Integrable.of_finite
  rw [klDiv_of_ac_of_integrable hac hf, integral_fintype hf, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  simp [llr, hrd, smul_eq_mul, add_comm]

private theorem binary_mul_log_sum_ge (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hsum : p + r = 1) :
    -Real.log 2 ≤ p * Real.log p + r * Real.log r := by
  have htangent (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x * Real.log x + x * Real.log 2 + 1 / 2 - x := by
    rcases eq_or_ne x 0 with rfl | hx'
    · norm_num
    · have h := klFun_nonneg (x := 2 * x) (by positivity)
      rw [klFun, Real.log_mul (by norm_num) hx'] at h
      linarith
  have hlog := congrArg (fun x : ℝ => x * Real.log 2) hsum
  simp only [add_mul, one_mul] at hlog
  linarith [htangent p hp, htangent r hr]

private theorem mul_log_div_split (p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Real.log_div hp hq, mul_sub]

/-- A success event of reference probability in `(0, 1)` gives a lower bound on KL. -/
theorem ofReal_event_log_inv_le_klDiv {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set Ω} (hA : MeasurableSet A)
    (hν₀ : 0 < ν.real A) (hν₁ : ν.real A < 1) :
    ENNReal.ofReal (μ.real A * (-Real.log (ν.real A)) - Real.log 2) ≤ klDiv μ ν := by
  classical
  let g (x : Ω) : Bool := decide (x ∈ A)
  have hg₁ : g ⁻¹' {true} = A := by ext x; simp [g]
  have hg₀ : g ⁻¹' {false} = Aᶜ := by ext x; simp [g]
  have hg : Measurable g := measurable_to_bool (hg₁ ▸ hA)
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hq : 0 < ν.real Aᶜ := by linarith [probReal_add_probReal_compl (μ := ν) hA]
  have hν : ∀ b : Bool, (ν.map g) {b} ≠ 0 := by
    intro b hb
    cases b with
    | false =>
      rw [Measure.map_apply hg (measurableSet_singleton false), hg₀] at hb
      exact hq.ne' (by simp [Measure.real, hb])
    | true =>
      rw [Measure.map_apply hg (measurableSet_singleton true), hg₁] at hb
      exact hν₀.ne' (by simp [Measure.real, hb])
  refine le_trans ?_ (klDiv_map_le μ ν hg)
  rw [klDiv_bool_eq hν]
  have htrue (η : Measure Ω) : (η.map g).real {true} = η.real A := by
    rw [map_measureReal_apply hg (measurableSet_singleton true), hg₁]
  have hfalse (η : Measure Ω) : (η.map g).real {false} = η.real Aᶜ := by
    rw [map_measureReal_apply hg (measurableSet_singleton false), hg₀]
  rw [htrue, htrue, hfalse, hfalse]
  rw [mul_log_div_split _ hν₀.ne', mul_log_div_split _ hq.ne']
  apply ENNReal.ofReal_le_ofReal
  have hent := binary_mul_log_sum_ge (μ.real A) (μ.real Aᶜ) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (probReal_add_probReal_compl hA)
  have hlog : Real.log (ν.real Aᶜ) ≤ 0 :=
    Real.log_nonpos hq.le (by linarith [probReal_add_probReal_compl (μ := ν) hA])
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ μ.real Aᶜ from ENNReal.toReal_nonneg) hlog]

section FiniteTesting

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The mean divergence of the hypotheses from a common reference distribution. -/
@[expose] noncomputable def averageReferenceKL (P : ι → Measure Ω) (Q : Measure Ω) : ℝ≥0∞ :=
  (∑ i, klDiv (P i) Q) / (Fintype.card ι : ℝ≥0∞)

/-- A bound shared by all hypotheses bounds their average reference divergence. -/
theorem averageReferenceKL_le_of_forall [Nonempty ι] (P : ι → Measure Ω) (Q : Measure Ω)
    {B : ℝ≥0∞} (h : ∀ i, klDiv (P i) Q ≤ B) : averageReferenceKL P Q ≤ B := by
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := ι)))
  calc
    _ ≤ (∑ _ : ι, B) / (Fintype.card ι : ℝ≥0∞) :=
      ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => h i) _
    _ = B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
        ENNReal.mul_div_cancel_right hcard (ENNReal.natCast_ne_top _)]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

private theorem lintegral_uniform_labels (f : ι → ℝ≥0∞) :
    (∫⁻ i, f i ∂uniformOn (Set.univ : Set ι)) = (∑ i, f i) / (Fintype.card ι : ℝ≥0∞) := by
  rw [lintegral_fintype]
  simp only [uniformOn_univ, Measure.count_singleton, ← Finset.sum_mul, div_eq_mul_inv, one_mul]

/-- Finite reference Fano with a nonnegative upper bound `B` on the mean reference KL. -/
theorem averageTestingError_ge_of_averageReferenceKL_le (P : ι → Measure Ω) (Q : Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q] (hcard : 1 < Fintype.card ι)
    (test : Ω → ι) (htest : Measurable test) {B : ℝ} (hB : 0 ≤ B)
    (hkl : averageReferenceKL P Q ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (1 - (B + Real.log 2) / Real.log (Fintype.card ι :
      ℝ)) ≤ averageTestingError P test := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_one.trans hcard)
  let ρ := uniformOn (Set.univ : Set ι)
  let K := Kernel.ofFunOfCountable P
  have : IsMarkovKernel K := ⟨fun i => inferInstanceAs (IsProbabilityMeasure (P i))⟩
  let μ := ρ ⊗ₘ K
  let ν := ρ ⊗ₘ Kernel.const ι Q
  have : IsProbabilityMeasure μ := by dsimp [μ, ρ]; infer_instance
  have : IsProbabilityMeasure ν := by dsimp [ν, ρ]; infer_instance
  have hsum : (∑ i, klDiv (P i) Q) ≠ ∞ := by
    intro ht
    rw [averageReferenceKL, ht, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)] at hkl
    exact (not_le_of_gt ENNReal.ofReal_lt_top) hkl
  have hac (i : ι) : K i ≪ Kernel.const ι Q i := by
    have hi : klDiv (P i) Q ≤ ∑ j, klDiv (P j) Q :=
      Finset.single_le_sum (f := fun j => klDiv (P j) Q) (fun _ _ => zero_le) (Finset.mem_univ i)
    exact (klDiv_ne_top_iff.mp ((lt_of_le_of_lt hi (lt_top_iff_ne_top.mpr hsum)).ne)).1
  have hJ : klDiv μ ν = averageReferenceKL P Q := by
    change klDiv (ρ ⊗ₘ K) (ρ ⊗ₘ Kernel.const ι Q) = _
    rw [klDiv_compProd_sameMeasure_eq_lintegral_of_ac ρ K _ hac]
    exact lintegral_uniform_labels (fun i => klDiv (P i) Q)
  let A : Set (ι × Ω) := {x | test x.2 = x.1}
  have hA : MeasurableSet A := measurableSet_eq_fun (htest.comp measurable_snd) measurable_fst
  have hAsection (i : ι) : (Prod.mk i) ⁻¹' A = test ⁻¹' {i} := rfl
  have hνA : ν A = 1 / (Fintype.card ι : ℝ≥0∞) := by
    calc
      ν A = ∫⁻ i, Q (test ⁻¹' {i}) ∂ρ := by
        change (ρ ⊗ₘ Kernel.const ι Q) A = _
        rw [Measure.compProd_apply hA]
        simp_rw [Kernel.const_apply, hAsection]
      _ = (∑ i, Q (test ⁻¹' {i})) / (Fintype.card ι : ℝ≥0∞) := lintegral_uniform_labels _
      _ = _ := by
        rw [sum_measure_preimage_singleton Finset.univ (fun i _ =>
          htest (measurableSet_singleton i)),
          Finset.coe_univ, preimage_univ, measure_univ]
  have hμAc : μ Aᶜ = averageTestingError P test := by
    change (ρ ⊗ₘ K) Aᶜ = _
    rw [Measure.compProd_apply hA.compl]
    exact lintegral_uniform_labels (fun i => P i {x | test x ≠ i})
  have hcardR : 1 < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hq : ν.real A = (Fintype.card ι : ℝ)⁻¹ := by
    rw [Measure.real, hνA, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  have hbound := ofReal_event_log_inv_le_klDiv μ ν hA (by rw [hq]; positivity)
    (by rw [hq, ← one_div]; exact (div_lt_iff₀ (by positivity)).mpr (by simpa using hcardR))
  rw [hq, Real.log_inv, neg_neg, hJ] at hbound
  have hp := (ENNReal.ofReal_le_ofReal_iff hB).mp (hbound.trans hkl)
  have hlog : 0 < Real.log (Fintype.card ι : ℝ) := Real.log_pos hcardR
  have hs : μ.real A ≤ (B + Real.log 2) / Real.log (Fintype.card ι : ℝ) :=
    (le_div_iff₀ hlog).mpr (by linarith)
  rw [← hμAc, ← ENNReal.ofReal_toReal (measure_ne_top μ Aᶜ)]
  apply ENNReal.ofReal_le_ofReal
  change 1 - (B + Real.log 2) / Real.log (Fintype.card ι : ℝ) ≤ μ.real Aᶜ
  linarith [probReal_add_probReal_compl (μ := μ) hA]

/-- Finite reference Fano in terms of the mean divergence itself when it is finite. -/
theorem averageTestingError_ge_referenceFano (P : ι → Measure Ω) (Q : Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q] (hcard : 1 < Fintype.card ι)
    (test : Ω → ι) (htest : Measurable test) (hfinite : averageReferenceKL P Q ≠ ∞) :
    ENNReal.ofReal (1 - ((averageReferenceKL P Q).toReal + Real.log 2) /
      Real.log (Fintype.card ι : ℝ)) ≤ averageTestingError P test :=
  averageTestingError_ge_of_averageReferenceKL_le P Q hcard test htest ENNReal.toReal_nonneg
    (le_of_eq (ENNReal.ofReal_toReal hfinite).symm)

/-- The quarter-error conclusion used for a packing of at least four hypotheses. -/
theorem one_quarter_le_averageTestingError_of_referenceKL (P : ι → Measure Ω) (Q : Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q] (hcard : 4 ≤ Fintype.card ι)
    (test : Ω → ι) (htest : Measurable test)
    (hkl : averageReferenceKL P Q ≤ ENNReal.ofReal (Real.log (Fintype.card ι : ℝ) / 4)) :
    ENNReal.ofReal (1 / 4) ≤ averageTestingError P test := by
  have hcard₁ : 1 < Fintype.card ι := lt_of_lt_of_le (by decide) hcard
  have hlog := Real.log_pos (show 1 < (Fintype.card ι : ℝ) by exact_mod_cast hcard₁)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (averageTestingError_ge_of_averageReferenceKL_le P Q hcard₁ test htest (by positivity) hkl)
  have hlog4 : Real.log 2 + Real.log 2 ≤ Real.log (Fintype.card ι : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by norm_num) (by norm_num; exact_mod_cast hcard)
  have hfrac : (Real.log (Fintype.card ι : ℝ) / 4 + Real.log 2) /
      Real.log (Fintype.card ι : ℝ) ≤ 3 / 4 := (div_le_iff₀ hlog).mpr (by linarith)
  linarith

end FiniteTesting

end Papers.arxiv_2612_42617
