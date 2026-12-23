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

public import Papers.arxiv_2611_05981.RowSplitCounts
import Mathlib.Tactic.Positivity

/-!
# Exposing one row of the Poisson formula

The previously exposed event can be arbitrary as long as adding a row
occurrence leaves it unchanged. Multiple orderings of the same row may
witness the event. Counting only the indicated orderings is a lower bound.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Finset Augmentation ForwardForcing

variable {n k : ℕ}

/-- Joint probability of a previous event and a fresh unordered row
coming from a prescribed set of ordered samples. -/
theorem row_split (hkn : k ≤ n) (m : ℕ) (P : RandomClause n k → Prop) [DecidablePred P]
    (A : Multiset (RandomClause n k) → Prop) (hA : ∀ S c, P c → (A ({c} + S) ↔ A S))
    (hp : 0 < Fintype.card {c // P c}) (j : ℕ) (G : Finset (Fin j → {c // P c})) :
    risk hkn m A * countMass (m * ∑ c, if P c then clauseWeight hkn c else 0) j *
      (G.card / (Fintype.card {c // P c} : ℝ) ^ j) ≤
    risk hkn m (fun S ↦ A S ∧ ∃ d ∈ G, S.filter P = bag (fun i ↦ (d i).val)) := by
  classical
  let good (B : Multiset (RandomClause n k)) :=
    ∃ d ∈ G, B = bag (fun i ↦ (d i).val)
  let f (B : Multiset (RandomClause n k)) := if good B then (1 : ℝ) else 0
  have hf (B) : f B ∈ Set.Icc (0 : ℝ) 1 := by
    unfold f
    split <;> simp
  have he (S : Multiset (RandomClause n k)) :
      (if A S ∧ good (S.filter P) then (1 : ℝ) else 0) = Row.slice P A j f S := by
    by_cases h : good (S.filter P)
    · have hc : (S.filter P).card = j := by
        obtain ⟨d, _, hd⟩ := h
        rw [hd, bag, Multiset.card_sum]
        simp
      simp [Row.slice, f, hc, h]
    · simp [Row.slice, f, h]
  have hg : (G.card : ℝ) ≤ ∑ d : Fin j → {c // P c}, f (bag (fun i ↦ (d i).val)) := by
    unfold f
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card fun d hd ↦
      mem_filter.mpr ⟨mem_univ _, d, hd, rfl⟩)
  have hr : 0 ≤ risk hkn m A := by
    rw [risk_eq, poissonMass]
    refine tsum_nonneg fun l ↦ mul_nonneg (by positivity)
      (fixedMass_mem (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
        (f := fun S ↦ if A S then 1 else 0) (by intro S; split <;> simp) l).1
  change _ ≤ risk hkn m (fun S ↦ A S ∧ good (S.filter P))
  rw [risk_eq hkn m (fun S ↦ A S ∧ good (S.filter P))]
  simp only [he]
  rw [Row.slice_mass P A hkn m hA hp j hf]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg (by positivity))
    (mul_nonneg hr ?_)
  have hq : 0 ≤ ∑ c, if P c then clauseWeight hkn c else 0 :=
    sum_nonneg fun c _ ↦ ite_nonneg (clauseWeight_pos hkn c).le le_rfl
  unfold countMass
  positivity

end

end

end Papers.arxiv_2611_05981.LocalRepair
