module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.Entropy
public import Mathlib.Data.Finset.Powerset
import Papers.arxiv_2607_10119.Localization
import Mathlib.Tactic

/-!
# The weighted counting step for a color reveal

The counting identity in Equation (31) converts an empty/nonempty split at the
first reveal into a sum over the final two-color palettes.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal

variable {Ω A C : Type*} [Fintype Ω] [DecidableEq C]

/-- Average the fiberwise lower bounds and count each terminal palette. -/
theorem remainingPairs_of_weighted_first_reveal (μ : PMF Ω) (reveal : Finset C → Ω → A)
    (S : Finset C) (hS : 3 ≤ S.card) (f : Ω → ℝ) (δ : ℝ) (w : C → Ω → ℝ)
    (hfirst : ((S.card : ℝ) - 2) * δ * expectedConditionalEntropy μ (reveal S) f ≤
      ∑ c ∈ S, expectation μ (fun x ↦ w c x * conditionalEntropy μ (reveal (S.erase c)) f x))
    (hbranch : ∀ c ∈ S, ∀ x : Ω,
      w c x * conditionalEntropy μ (reveal (S.erase c)) f x ≤
        ∑ T ∈ (S.erase c).powersetCard 2,
          conditionalExpectation μ (reveal (S.erase c)) (conditionalEntropy μ (reveal T) f) x) :
    δ * expectedConditionalEntropy μ (reveal S) f ≤
      ∑ T ∈ S.powersetCard 2, expectedConditionalEntropy μ (reveal T) f := by
  classical
  let H (T : Finset C) := expectedConditionalEntropy μ (reveal T) f
  have hSum : ∑ c ∈ S, expectation μ (fun x ↦ w c x *
      conditionalEntropy μ (reveal (S.erase c)) f x) ≤
        ∑ c ∈ S, ∑ T ∈ (S.erase c).powersetCard 2, H T := by
    apply Finset.sum_le_sum
    intro c hc
    calc
      _ ≤ expectation μ (fun x ↦ ∑ T ∈ (S.erase c).powersetCard 2,
          conditionalExpectation μ (reveal (S.erase c)) (conditionalEntropy μ (reveal T) f) x) :=
        Finset.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left
          (hbranch c hc x) ENNReal.toReal_nonneg)
      _ = _ := by
        unfold expectation
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun T _ ↦ expectation_conditionalExpectation μ _ _)
  rw [sum_erase_powersetCard S 2 H, Nat.cast_sub (by omega : 2 ≤ S.card)] at hSum
  have h3 : (3 : ℝ) ≤ S.card := by exact_mod_cast hS
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (S.card : ℝ) - 2)
  simpa only [mul_assoc, Nat.cast_ofNat, H] using hfirst.trans hSum

end

end Papers.arxiv_2607_10119
