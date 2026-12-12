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

public import Papers.arxiv_2611_05981.Basic
public import Papers.arxiv_2611_05981.EscapeEntropy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal flow in Lemma 7.9

A pair contributes to exactly as many coordinate cuts as its Hamming distance.
Averaging the cut totals therefore gives a coordinate on which the local weight
crossing the cut is bounded by that coordinate's kernel flow. We recurse in the
two parts, charging the crossing flow to the smaller one.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset

variable {n : ℕ} {K : Fin n → Assignment n → Assignment n → ℝ}

/-- The sum of local transition weights over the differing coordinates,
normalized by the number of disagreements. It vanishes on the diagonal. -/
@[expose] noncomputable def localWeight (K : Fin n → Assignment n → Assignment n → ℝ)
    (x y : Assignment n) : ℝ :=
  ∑ i, if x i ≠ y i then K i x y / (hammingDist x y : ℝ) else 0

private def side (A : Finset (Assignment n)) (i : Fin n) (b : Bool) :=
  A.filter fun x ↦ x i = b

private noncomputable def crossing (A : Finset (Assignment n)) (i : Fin n)
    (W : Assignment n → Assignment n → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, if x i ≠ y i then W x y else 0

private theorem block_sum (A : Finset (Assignment n)) (i : Fin n) (a b : Bool)
    (W : Assignment n → Assignment n → ℝ) :
    (∑ x ∈ side A i a, ∑ y ∈ side A i b, W x y) =
      ∑ x ∈ A, ∑ y ∈ A, if x i = a ∧ y i = b then W x y else 0 := by
  unfold side
  rw [sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : x i = a <;> simp [h, sum_filter]

private theorem split_sum (A : Finset (Assignment n)) (i : Fin n)
    (W : Assignment n → Assignment n → ℝ) :
    (∑ x ∈ A, ∑ y ∈ A, W x y) =
      (∑ x ∈ side A i false, ∑ y ∈ side A i false, W x y) +
      (∑ x ∈ side A i true, ∑ y ∈ side A i true, W x y) + crossing A i W := by
  simp only [block_sum, crossing, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  cases x i <;> cases y i <;> simp

private theorem kernel_crossing (hp : ∀ i x y, 0 ≤ K i x y) (hs : ∀ i x y, K i x y = K i y x)
    (hr : ∀ i x, ∑ y, K i x y ≤ 1) (A : Finset (Assignment n)) (i : Fin n) :
    crossing A i (K i) ≤ 2 * (min (side A i false).card (side A i true).card : ℕ) := by
  have hrow (X Y : Finset (Assignment n)) :
      (∑ x ∈ X, ∑ y ∈ Y, K i x y) ≤ (X.card : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ X, (1 : ℝ) := sum_le_sum fun x _ ↦
        (sum_le_sum_of_subset_of_nonneg (subset_univ Y) fun y _ _ ↦ hp i x y).trans (hr i x)
      _ = _ := by simp
  have hsymm (X Y : Finset (Assignment n)) :
      (∑ x ∈ X, ∑ y ∈ Y, K i x y) = ∑ x ∈ Y, ∑ y ∈ X, K i x y := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ hs i x y
  have hcut : crossing A i (K i) =
      (∑ x ∈ side A i false, ∑ y ∈ side A i true, K i x y) +
      (∑ x ∈ side A i true, ∑ y ∈ side A i false, K i x y) := by
    simp only [crossing, block_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    cases x i <;> cases y i <;> simp
  rw [hcut, hsymm (side A i true), ← two_mul, Nat.cast_min]
  exact mul_le_mul_of_nonneg_left (le_min (hrow _ _)
    ((hsymm _ _).trans_le (hrow _ _))) (by positivity)

private theorem crossing_sum (A : Finset (Assignment n))
    (K : Fin n → Assignment n → Assignment n → ℝ) :
    (∑ i, crossing A i (localWeight K)) = ∑ i, crossing A i (K i) := by
  unfold crossing
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (hammingDist x y : ℝ) * localWeight K x y = _
  rw [localWeight, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split
  · next h =>
    have hpos := hammingDist_pos.mpr (show x ≠ y from fun e ↦ h (congrFun e i))
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hpos).ne'
  · exact mul_zero _

private def separates (A : Finset (Assignment n)) (i : Fin n) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x i ≠ y i

/-- Some genuine split has cost no larger than its kernel flow. Coordinates
that do not separate the family have zero weight on both sides of the average. -/
private theorem choose_split (A : Finset (Assignment n))
    (K : Fin n → Assignment n → Assignment n → ℝ) (h : ∃ i, separates A i) :
    ∃ i, separates A i ∧ crossing A i (localWeight K) ≤ crossing A i (K i) := by
  by_contra! hbad
  refine (crossing_sum A K).not_gt (sum_lt_sum ?_ ?_)
  · intro i _
    by_cases hi : separates A i
    · exact (hbad i hi).le
    · have he (W : Assignment n → Assignment n → ℝ) : crossing A i W = 0 :=
        sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦
          ite_eq_right fun hd ↦ hi ⟨x, hx, y, hy, hd⟩
      rw [he, he]
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, mem_univ _, hbad i hi⟩

/-- Lemma 7.9. Symmetric substochastic kernels have at most
`2 |A| log₂ |A|` total internal local weight, with zero for the empty family. -/
theorem internal_le (hp : ∀ i x y, 0 ≤ K i x y) (hs : ∀ i x y, K i x y = K i y x)
    (hr : ∀ i x, ∑ y, K i x y ≤ 1) (A : Finset (Assignment n)) :
    (∑ x ∈ A, ∑ y ∈ A, localWeight K x y) * Real.log 2 ≤ 2 * A.card * Real.log A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ i, separates A i
    · obtain ⟨i, hi, hcross⟩ := choose_split A K h
      have hsub (b : Bool) : side A i b ⊂ A := by
        obtain ⟨x, hx, y, hy, hd⟩ := hi
        apply filter_ssubset.mpr
        by_cases he : x i = b
        · exact ⟨y, hy, fun e ↦ hd (he.trans e.symm)⟩
        · exact ⟨x, hx, he⟩
      have hcard : (side A i false).card + (side A i true).card = A.card := by
        simpa [side] using card_filter_add_card_filter_not (s := A) fun x ↦ x i = false
      have hb := mul_le_mul_of_nonneg_right (hcross.trans (kernel_crossing hp hs hr A i))
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      have he := split_log (side A i false).card (side A i true).card
      rw [hcard] at he
      rw [split_sum A i]
      linarith only [ih _ (hsub false), ih _ (hsub true), hb, he]
    · have hzero (x : Assignment n) (hx : x ∈ A) (y : Assignment n) (hy : y ∈ A) :
          localWeight K x y = 0 :=
        sum_eq_zero fun i _ ↦ ite_eq_right fun hd ↦ h ⟨i, x, hx, y, hy, hd⟩
      rw [sum_eq_zero (fun x hx ↦ sum_eq_zero (hzero x hx)), zero_mul]
      exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)

end

end Papers.arxiv_2611_05981.Escape
