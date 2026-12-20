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

public import Papers.arxiv_2611_05981.ExploreReveal
public import Papers.arxiv_2611_05981.RowPrice
public import Papers.arxiv_2611_05981.ExploreCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform comparison step for the Poisson offspring count
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Finset Augmentation ForwardForcing

variable {n k m b j J r : ℕ} {hkn : k ≤ n} {z : Assignment n} {v : Fin n}
  {B W : Finset (Fin n)} {A E : RowEvent n k} {δ ε : ℝ} {T : Trial}
  {p : Option ℕ → ℝ}

private theorem trunc_product {x c : ℝ} (hx : x ≤ 1) (hc : 1 - δ ≤ c)
    (hp : 0 ≤ c) (hd : 0 ≤ δ) :
    max 0 (x - 2 * δ) ≤ c * max 0 (x - δ) := by
  have hh : max 0 (x - δ) ≤ 1 := max_le zero_le_one ((sub_le_self _ hd).trans hx)
  have h := mul_le_mul_of_nonneg_right hc (le_max_left 0 (x - δ))
  refine max_le (mul_nonneg hp (le_max_left _ _)) ?_
  linarith only [h, mul_le_of_le_one_right hd hh, le_max_right 0 (x - δ)]

/-- The chance of a collision in one row is at most δ for each count
up to J. The estimate is uniform over the current history. -/
@[expose] def CleanRate (k : ℕ) (z : Assignment n) (v : Fin n)
    (B : Finset (Fin n)) (J : ℕ) (δ : ℝ) :=
  ∀ j ≤ J, 1 - δ ≤ ((univ.filter (RowClean z v B (k := k) (j := j))).card : ℝ) /
    (Fintype.card (RowClause k z v) : ℝ) ^ j

variable {u w : ℝ}

/-- Charge only distinct row bags. The child kernel is chosen after
seeing the actual labels of all child blocks. -/
private theorem pay_count (hk : 2 ≤ k) (ht : Moments T u w) (hd : 0 ≤ δ)
    (hv : v ∉ B ∪ W) (ha : Past z B A) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hc : Continues hkn m z B W A E (rootW r z v) (b + 1) p)
    (hf : CleanRate k z v (insert v B ∪ W) J δ)
    (j : ℕ) (hj : j ≤ J)
    (hs : ∀ d : Fin j → RowClause k z v, RowClean z v (insert v B ∪ W) d →
      Descend hkn m z v B W r T b δ d) :
    risk hkn m A * (countMass (forcingMean n k m) j *
        max 0 (testMean (required T j) (fun x ↦ p (x.map Nat.succ)) - 2 * δ)) ≤
      risk hkn m (fun S ↦ (A S ∧ E S) ∧
        (S.filter (fun c ↦ Forces (drawClause c) z v)).card = j) := by
  have hv' : v ∉ B := fun h ↦ hv (mem_union_left _ h)
  have ht' := (test_range (ht.required j) (fun x ↦ hp (x.map Nat.succ))).2
  have hc' : 0 ≤ countMass (forcingMean n k m) j := by unfold countMass forcingMean; positivity
  refine le_trans ?_ (row_price hk hkn m z v (insert v B ∪ W) A E (ha v hv') j _
    (le_max_left _ _) (fun d h ↦ price_after hv ha hp hc d (hs d h)))
  rw [← mul_assoc, mul_assoc (risk _ _ _ * _)]
  exact mul_le_mul_of_nonneg_left (trunc_product ht' (hf j hj) (by positivity) hd)
    (mul_nonneg (row_risk_nonneg _ _ _) hc')

/-- Expose one root. The three errors are the Poisson tail, a collision
among child labels, and the total error of the child explorations. -/
theorem sim_branch (hk : 2 ≤ k) (ht : Moments T u w) (hd : 0 ≤ δ)
    (hv : v ∉ B ∪ W) (hf : CleanRate k z v (insert v B ∪ W) J δ)
    (hj : forcingMean n k m ≤ δ * (J + 1)) (he : 3 * δ ≤ ε)
    (hs : ∀ j ≤ J, ∀ d : Fin j → RowClause k z v, RowClean z v (insert v B ∪ W) d →
      Descend hkn m z v B W r T b δ d) :
    Simulates hkn m z B W (branch (forcingMean n k m) T) (rootW r z v) (b + 1) ε := by
  intro A E p ha hp hc
  have hμ : 0 ≤ forcingMean n k m := by unfold forcingMean; positivity
  have h := (sub_le_sub_left he _).trans (test_cut ht hp hμ hd hj)
  refine le_trans (mul_le_mul_of_nonneg_left h (row_risk_nonneg hkn m A)) ?_
  rw [mul_sum]
  let R : ℕ → RowEvent n k := fun j S ↦ (A S ∧ E S) ∧
    (S.filter (fun c ↦ Forces (drawClause c) z v)).card = j
  refine le_trans (b := ∑ j ∈ range (J + 1), risk hkn m (R j)) (sum_le_sum ?_) ?_
  · intro j hj'
    have hle := Nat.le_of_lt_succ (mem_range.mp hj')
    exact pay_count hk ht hd hv ha hp hc hf j hle (hs j hle)
  · rw [risk_partition hkn m _ R (fun _ _ _ _ _ hi hj' ↦ hi.2.symm.trans hj'.2)]
    exact risk_mono fun _ ⟨_, _, hh⟩ ↦ hh.1

end

end

end Papers.arxiv_2611_05981.LocalRepair
