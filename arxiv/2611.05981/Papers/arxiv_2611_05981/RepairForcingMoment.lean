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

public import Papers.arxiv_2611_05981.PoissonComparison
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson exponential estimates for small-set events

The marks are arbitrary real-valued functions of a single clause. Averaging
over the Poisson count exponentiates the one-clause generating function.
A second generating function handles the union over variable sets.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ProbabilityTheory

variable {C : Type*} [Fintype C] {w : C → ℝ} {n : ℕ} {ρ : ℝ}

private theorem poisson_series (m : ℕ) (a : ℝ) :
    HasSum (fun j : ℕ ↦ (poissonMeasure m).real {j} * a ^ j)
      (Real.exp ((m : ℝ) * (a - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((m : ℝ) * a)).mul_left
    (Real.exp (-(m : ℝ))) using 1
  · funext j
    rw [poissonMeasure_real_singleton, NNReal.coe_natCast, mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

/-- Bound the probability of an event forcing the sum of the marks
to reach a prescribed threshold. This also allows multiple mark sizes. -/
theorem poisson_exponential (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1)
    (m : ℕ) (g : C → ℝ) (b : ℝ) (E : Multiset C → Prop) [DecidablePred E]
    (h : ∀ j (d : Fin j → C), E (bag d) → b ≤ ∑ i, g (d i)) :
    poissonMass w (fun S ↦ if E S then 1 else 0) m ≤
      Real.exp (m * (∑ c, w c * (Real.exp (g c) - 1)) - b) := by
  have he (S : Multiset C) : (if E S then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    split <;> simp
  have hg := poisson_series m (∑ c, w c * Real.exp (g c))
  rw [Real.exp_sub, show (∑ c, w c * (Real.exp (g c) - 1)) =
      (∑ c, w c * Real.exp (g c)) - 1 by simp only [mul_sub, mul_one, sum_sub_distrib, hw']]
  refine hasSum_le ?_ (poissonMass_summable hw hw' he m).hasSum (hg.div_const _)
  intro j
  have hp := Fintype.prod_sum (fun _ : Fin j ↦ fun c ↦ w c * Real.exp (g c))
  rw [prod_const, card_fin] at hp
  rw [mul_div_assoc, hp, sum_div, fixedMass]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ ↦ ?_) (by positivity)
  rw [prod_mul_distrib, ← Real.exp_sum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun c _ ↦ hw _)
  split
  · next h' => exact (one_le_div (Real.exp_pos _)).mpr (Real.exp_le_exp.mpr (h j d h'))
  · positivity

/-- A finite union bound with the Poisson count still averaged explicitly. -/
theorem poisson_union {A : Type*} (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1)
    (m : ℕ) (U : Finset A) (E : A → Multiset C → Prop) [∀ i, DecidablePred (E i)]
    (H : Multiset C → Prop) [DecidablePred H] (h : ∀ S, H S → ∃ i ∈ U, E i S) :
    poissonMass w (fun S ↦ if H S then 1 else 0) m ≤
      ∑ i ∈ U, poissonMass w (fun S ↦ if E i S then 1 else 0) m := by
  have he (i : A) (S : Multiset C) :
      (if E i S then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by split <;> simp
  have hh (S : Multiset C) : (if H S then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    split <;> simp
  have hs := hasSum_sum (s := U) fun i _ ↦ (poissonMass_summable hw hw' (he i) m).hasSum
  refine hasSum_le ?_ (poissonMass_summable hw hw' hh m).hasSum hs
  intro j
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [fixedMass]
  rw [sum_comm (s := U)]
  refine sum_le_sum fun d _ ↦ ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ ↦ hw _)
  split
  · next hd =>
    obtain ⟨i, hi, hit⟩ := h _ hd
    exact (ite_eq_left hit).ge.trans (single_le_sum (fun a _ ↦ (he a _).1) hi)
  · exact sum_nonneg (fun i _ ↦ (he i _).1)

end

end Papers.arxiv_2611_05981.LocalRepair
