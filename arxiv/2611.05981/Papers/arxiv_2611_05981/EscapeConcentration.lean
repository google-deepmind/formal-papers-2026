module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.Concentration
public import Papers.arxiv_2611_05981.PoissonComparison

/-!
# Concentration for the padded clause law

In the application of Lemma 2.6 to the local flow estimate, a finite marking
law may include a dummy clause of positive weight. We pass from its explicit
mass function to the product measure and then back to a sum over clause counts.
The threshold can be any real number below the mean by at least `a * n`.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Augmentation ProbabilityTheory MeasureTheory Finset Filter
open scoped NNReal

private theorem mass_law {C : Type} [Fintype C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1) :
    ∃ P : Measure C, IsProbabilityMeasure P ∧ ∀ c, P.real {c} = w c := by
  have hs : HasSum w 1 := hw' ▸ hasSum_fintype w
  refine ⟨Measure.sum (fun c => ENNReal.ofReal (w c) • Measure.dirac c),
    hs.isProbabilityMeasure_sum_dirac hw, ?_⟩
  intro c
  rw [measureReal_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hw c)]

private theorem fixedMass_le_lowerTail {C : Type} [Fintype C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (P : Measure C) [IsProbabilityMeasure P]
    {w : C → ℝ} (hP : ∀ c, P.real {c} = w c) (F : Multiset C → ℝ)
    {z z' : ℝ} (hz : z ≤ z') (j : ℕ) :
    fixedMass w (fun S ↦ if F S < z then 1 else 0) j ≤ ClauseCount.lowerTail P F z' j := by
  let T := univ.filter fun d : Fin j → C => F (bag d) < z
  have hd (d : Fin j → C) : (ClauseCount.draws P j).real {d} = ∏ i, w (d i) := by
    simp only [← hP, measureReal_def, ClauseCount.draws, Measure.pi_singleton, ENNReal.toReal_prod]
  calc
    _ = (ClauseCount.draws P j).real T := by
      rw [← sum_measureReal_singleton]
      simp only [fixedMass, mul_ite, mul_one, mul_zero, T, sum_filter, hd]
    _ ≤ _ := by
      rw [ClauseCount.lowerTail]
      exact measureReal_mono fun d h => (mem_filter.mp h).2.le.trans hz

/-- The lower-tail estimate for any finite set of clause marks, uniformly in
the mark space and the normalized weights. The observable is a function of
the multiset, so deletion and insertion bounds apply even for repeated marks. -/
theorem padded_tail (ν : ℝ≥0) {L a : ℝ} (hL : 1 ≤ L) (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {C : Type} [Fintype C] (w : C → ℝ),
      (∀ c, 0 ≤ w c) → (∑ c, w c = 1) →
      ∀ (F : Multiset C → ℝ), (∀ S, F S ∈ Set.Icc (0 : ℝ) n) →
        (∀ S c, |F ({c} + S) - F S| ≤ L) →
      ∀ z : ℝ, (z + a * n ≤ ∑' j, (poissonMeasure (ν * n)).real {j} * fixedMass w F j) →
        (∑' j, (poissonMeasure (ν * n)).real {j} *
          fixedMass w (fun S ↦ if F S < z then 1 else 0) j) ≤
          3 * Real.exp (-(a ^ 2 * n) / (128 * ((ν : ℝ) + 1) * L ^ 2)) := by
  obtain ⟨N, hN⟩ := ClauseCount.poisson_discrete ν hL ha ha'
  filter_upwards [eventually_ge_atTop N] with n hn
  intro C _ w hw hw' F hF hI z hz
  let : MeasurableSpace C := ⊤
  obtain ⟨P, hprob, hP⟩ := mass_law hw hw'
  let r := ν * (n : ℝ≥0)
  let z' := ClauseCount.poissonMean P F r - a * n
  have hmean := ClauseCount.poissonMean_hasSum P hF (fun _ => measurable_of_countable _) r
  have hzz : z ≤ z' := by
    unfold z'
    rw [le_sub_iff_add_le, ← hmean.tsum_eq]
    simpa only [ClauseCount.mean_eq_sum, hP, fixedMass, bag, r] using hz
  have hsum := ClauseCount.poissonLowerTail_hasSum P F r z'
  refine le_trans ?_ (hsum.tsum_eq.le.trans (hN n hn P F hF hI))
  let f (S : Multiset C) : ℝ := if F S < z then 1 else 0
  have hf (S : Multiset C) : f S ∈ Set.Icc (0 : ℝ) 1 := by
    unfold f
    split <;> simp
  have hnonneg (j : ℕ) : 0 ≤ (poissonMeasure r).real {j} * fixedMass w f j :=
    mul_nonneg measureReal_nonneg (fixedMass_mem hw hw' hf j).1
  have hle (j : ℕ) : (poissonMeasure r).real {j} * fixedMass w f j ≤
      (poissonMeasure r).real {j} * ClauseCount.lowerTail P F z' j :=
    mul_le_mul_of_nonneg_left (fixedMass_le_lowerTail P hP F hzz j) measureReal_nonneg
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le hnonneg hle hsum.summable) hsum.summable

end

end Papers.arxiv_2611_05981.Escape
