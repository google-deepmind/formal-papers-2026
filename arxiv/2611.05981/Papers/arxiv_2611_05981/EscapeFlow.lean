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

public import Papers.arxiv_2611_05981.EscapeInternal
public import Papers.arxiv_2611_05981.EscapeCharge
public import Papers.arxiv_2611_05981.EscapeEdges
public import Papers.arxiv_2611_05981.EscapeWalk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local updates imply small-set expansion in Lemma 7.9

An update at a root can use any satisfying path supported in its truncated
ball. Only moves changing the root contribute to the flow. The first edge
leaving a cut encodes each such move up to a bounded choice of a root and
of a starting assignment on its ball.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Augmentation ConnectEvents Spread

variable {n k D : ℕ} {η : ℝ}

/-- A family of local kernels determined by the retained formula. -/
abbrev Kernels (n k : ℕ) :=
  Multiset (RandomClause n k) → Fin n → Assignment n → Assignment n → ℝ

/-- The properties of the local update used in comparing it with single flips.
One can extend each kernel by zero off the solution space. -/
structure LocalUpdates (D : ℕ) (K : Kernels n k) : Prop where
  nonneg : ∀ S i x y, 0 ≤ K S i x y
  symm : ∀ S i x y, K S i x y = K S i y x
  rows : ∀ S i x, ∑ y, K S i x y ≤ 1
  paths : ∀ S z i x y, x i ≠ y i → 0 < K (alive S z) i x y →
    ∃ w, SatisfyingPath (drawFormula (indexed S)) (kept S z) x y w ∧
      ∀ j ∈ w, j ∈ (truncatedBall (drawFormula (indexed S)) (kept S z) (2 * k + 4) D i).1

/-- The high-flow states of a retained formula. -/
@[expose] noncomputable def good (η : ℝ) (K : Kernels n k)
    (S : Multiset (RandomClause n k)) : Finset (Assignment n) :=
  univ.filter fun x ↦ 2 * η * n ≤ ∑ y, localWeight (K S) x y

/-- The number of possible local origins per directed edge is at most
`B * 2^B`, for `B` the ball size bound. -/
@[expose] noncomputable def congestion (k D : ℕ) : ℝ :=
  let B := ballBound k D (2 * k + 4)
  (B : ℝ) * 2 ^ B

theorem congestion_one (k D : ℕ) : 1 ≤ congestion k D := by
  have hb : 1 ≤ ballBound k D (2 * k + 4) := by
    unfold ballBound
    rw [sum_range_succ']
    simp
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb) (one_le_pow₀ (by norm_num))

variable {K : Kernels n k}

/-- At most half the guaranteed flow can stay inside a small set. -/
theorem good_cut (h : LocalUpdates D K) (S : Multiset (RandomClause n k))
    (A : Finset (Assignment n)) (ha : A ⊆ good η K S)
    (hs : (A.card : ℝ) ≤ Real.exp (η * Real.log 2 / 2 * n)) :
    η * n * A.card ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, localWeight (K S) x y := by
  rcases A.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have hl := Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr h0)) hs
  rw [Real.log_exp] at hl
  have hi : (∑ x ∈ A, ∑ y ∈ A, localWeight (K S) x y) ≤ η * n * A.card := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    refine (internal_le (h.nonneg S) (h.symm S) (h.rows S) A).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg A.card)]
  have ht := sum_le_sum (s := A) (fun x hx ↦ (mem_filter.mp (ha hx)).2)
  simp only [sum_const, nsmul_eq_mul] at ht
  have hd : (∑ x ∈ A, ∑ y ∈ A, localWeight (K S) x y) +
      (∑ x ∈ A, ∑ y ∈ Aᶜ, localWeight (K S) x y) =
        ∑ x ∈ A, ∑ y, localWeight (K S) x y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_add_sum_compl _ _
  linarith only [ht, hd, hi]

/-- First-exit comparison with the directed single-flip edges. -/
theorem compare_cut (h : LocalUpdates D K) (S : Multiset (RandomClause n k)) (z : Assignment n)
    (A : Finset (Assignment n)) :
    (∑ x ∈ A, ∑ y ∈ Aᶜ, localWeight (K (alive S z)) x y) ≤
      ((outgoing S z A).card : ℝ) * congestion k D := by
  have hw (j) : (drawFormula (indexed S) j).vars.card ≤ k :=
    (mem_powersetCard.mp (indexed S j).1.property).2.le
  let V := fun i ↦ (truncatedBall (drawFormula (indexed S)) (kept S z) (2 * k + 4) D i).1
  apply charge_le (h.nonneg (alive S z)) (h.rows (alive S z)) V
    (truncatedBall_card hw (kept S z) _ _) (coveringRoots_card hw (kept S z) _ _)
  intro i x y hx hy hxy hk
  obtain ⟨w, hp, hw⟩ := h.paths S z i x y hxy hk
  exact outgoing_exists hx hy hp hw

/-- An expansion constant independent of the formula size and the local kernels. -/
@[expose] noncomputable def flowConstant (k D : ℕ) (η : ℝ) : ℝ :=
  min 1 (η / (2 * congestion k D))

theorem flowConstant_pos (k D : ℕ) (hη : 0 < η) : 0 < flowConstant k D η := by
  have hb := zero_lt_one.trans_le (congestion_one k D)
  unfold flowConstant
  positivity

/-- The small-set expansion step of Lemma 7.9. -/
theorem LocalUpdates.expansion (hn : 0 < n) (h : LocalUpdates D K) (η : ℝ) :
    SmallExpansion η (flowConstant k D η) (good η K) := by
  intro S z A ha hs
  have hc := (good_cut h (alive S z) A ha hs).trans (compare_cut h S z A)
  have hb := zero_lt_one.trans_le (congestion_one k D)
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg A.card)) ?_
  refine le_trans ?_ (outgoing_le S z A)
  field_simp
  linarith only [hc]

end

end Papers.arxiv_2611_05981.Escape
