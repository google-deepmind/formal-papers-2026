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

public import Papers.arxiv_2611_05981.ReconstructionDraw

/-!
# An explicit predictor using just the formula and the exterior
-/

namespace Papers.arxiv_2611_05981.Reconstruction

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw LocalLaw

open Filter
open scoped Topology

open Augmentation

variable {n k : ℕ}

/-- Majority vote on the conditional distribution. Ties give false. -/
@[expose] def vote (q : ℝ) : Bool := if q ≤ 1 - q then false else true

/-- Indicator of disagreement with the vote. -/
@[expose] def mistake (q : ℝ) (x : Bool) := if vote q = x then (0 : ℝ) else 1

/-- The input a contains observed bits on the exterior and false elsewhere. -/
@[expose] def predict (F : Instance n k) (r : ℕ) (v : Fin n) (a : Assignment n) :=
  vote (frequency (cell (models F) (see (GraphLaw.hidden F r v)) a) v)

theorem vote_error (T : Finset (Assignment n)) (v : Fin n) (p : ℝ) :
    (∑ x ∈ T, mistake (frequency T v) (x v)) = ∑ _x ∈ T, errorRate p (frequency T v) := by
  by_cases h : frequency T v ≤ 1 - frequency T v
  · simp only [mistake, vote, ite_eq_left h, errorRate, min_eq_left h]
    rw [frequency_sum]
    exact sum_congr rfl fun x _ ↦ by cases x v <;> simp
  simp only [mistake, vote, ite_eq_right h, errorRate, min_eq_right (le_of_not_ge h)]
  rw [sum_sub_distrib, frequency_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ ↦ by cases x v <;> simp

/-- Misclassification probability over a uniform solution, zero on an empty solution set. -/
@[expose] def errorAt (F : Instance n k) (r : ℕ) (v : Fin n) :=
  (∑ x ∈ models F,
    if predict F r v (see (GraphLaw.hidden F r v) x) = x v then (0 : ℝ) else 1) /
      (models F).card

theorem error_eq (F : Instance n k) (r : ℕ) (v : Fin n) :
    errorAt F r v = solutionTest F r v errorRate := by
  let e := see (GraphLaw.hidden F r v)
  unfold errorAt solutionTest
  refine congrArg (fun z : ℝ ↦ z / (models F).card) ?_
  rw [cell_partition (models F) e,
    cell_partition (models F) e (fun x ↦ errorRate (priorBit F v) (postBit F r v x))]
  refine sum_congr rfl fun a _ ↦ ?_
  refine Eq.trans ?_ ((vote_error (cell (models F) e a) v (priorBit F v)).trans ?_)
  · refine sum_congr rfl fun x hx ↦ ?_
    change mistake (frequency (cell (models F) e (e x)) v) (x v) = _
    rw [(mem_cell.mp hx).2]
  refine sum_congr rfl fun x hx ↦ ?_
  change _ = errorRate _ (frequency (cell (models F) e (e x)) v)
  rw [(mem_cell.mp hx).2]

/-- Error probability averaged over formula, root and solution. -/
@[expose] def predictionError (k : ℕ) (α : ℝ) (r n : ℕ) :=
  if h : k ≤ n ∧ 0 < n then
    E (formulaLaw h.1 ⌊α * n⌋₊) fun y ↦ E (uniformIdx h.2) fun v ↦ errorAt (bag y) r v
  else 0

theorem prediction_eq (k : ℕ) (α : ℝ) (r : ℕ) :
    predictionError k α r = expectation k α r errorRate := by
  funext n
  simp only [predictionError, error_eq, expectation]

end

end

end Papers.arxiv_2611_05981.Reconstruction
