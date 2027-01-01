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

public import Papers.arxiv_2611_05981.ExploreTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Truncating the number of clauses in a branching trial

For a test taking values in `[0,1]`, the omitted mass above `J` costs at
most the mean offspring count divided by `J+1`.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Finset ForwardForcing

variable {T : Trial} {u w μ δ : ℝ} {J : ℕ} {p : Option ℕ → ℝ}

/-- Group the test values by the number of required clauses. -/
theorem test_branch (ht : Moments T u w) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hμ : 0 ≤ μ) :
    HasSum (fun j ↦ countMass μ j * testMean (required T j) (fun x ↦ p (x.map Nat.succ)))
      (testMean (branch μ T) p) := by
  refine (test_sum (ht.branch hμ) hp).sigma fun j ↦ ?_
  simpa only [branch, mul_assoc] using
    (test_sum (ht.required j) (fun x ↦ hp (x.map Nat.succ))).mul_left (countMass μ j)

/-- A loss of `2δ` in the conditional test and an additional `δ` for the
discarded counts suffice to pass to the finite sum. -/
theorem test_cut (ht : Moments T u w) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hμ : 0 ≤ μ) (hd : 0 ≤ δ) (hj : μ ≤ δ * (J + 1)) :
    testMean (branch μ T) p - 3 * δ ≤ ∑ j ∈ range (J + 1),
      countMass μ j * max 0 (testMean (required T j) (fun x ↦ p (x.map Nat.succ)) - 2 * δ) := by
  let q (j : ℕ) := testMean (required T j) (fun x ↦ p (x.map Nat.succ))
  let r (j : ℕ) := if j ∈ range (J + 1) then max 0 (q j - 2 * δ) else 0
  have hs : HasSum (fun j ↦ countMass μ j * r j)
      (∑ j ∈ range (J + 1), countMass μ j * max 0 (q j - 2 * δ)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range (J + 1))
      (f := fun j ↦ countMass μ j * r j) (fun j h ↦ by simp only [r, ite_eq_right h, mul_zero])
    convert h using 1
    exact sum_congr rfl fun j h ↦ by simp only [r, ite_eq_left h]
  have hm : HasSum (fun j ↦ countMass μ j * j) μ := by
    simpa only [one_pow, mul_one, sub_self, mul_zero, Real.exp_zero, one_mul] using
      count_pgf_moment μ 1
  have hcost := (count_total μ).mul_right (2 * δ)
  rw [one_mul] at hcost
  have hpos : 0 < (J : ℝ) + 1 := by positivity
  have hbound := (div_le_iff₀ hpos).mpr hj
  have hpoint (j : ℕ) : q j ≤ r j + 2 * δ + j / ((J : ℝ) + 1) := by
    unfold r
    split
    · exact le_add_of_le_of_nonneg (sub_le_iff_le_add.mp (le_max_right _ _)) (by positivity)
    · next hj' =>
      have hlarge : (J : ℝ) + 1 ≤ j := by exact_mod_cast Nat.le_of_not_gt (mt mem_range.mpr hj')
      have hq : q j ≤ 1 := (test_range (ht.required j) (fun x ↦ hp (x.map Nat.succ))).2
      exact hq.trans (((one_le_div hpos).mpr hlarge).trans
        (le_add_of_nonneg_left (by positivity)))
  have htest := hasSum_le (fun j ↦ ?_) (test_branch ht hp hμ)
    ((hs.add hcost).add (hm.div_const ((J : ℝ) + 1)))
  · change testMean (branch μ T) p - 3 * δ ≤
      ∑ j ∈ range (J + 1), countMass μ j * max 0 (q j - 2 * δ)
    linarith
  · have hw : 0 ≤ countMass μ j := by unfold countMass; positivity
    simpa only [mul_add, ← mul_div_assoc, q] using
      mul_le_mul_of_nonneg_left (hpoint j) hw

end

end

end Papers.arxiv_2611_05981.LocalRepair
