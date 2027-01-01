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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity

/-!
# Bounding the charge per directed edge in Lemma 7.9

A directed edge records its starting assignment and the flipped coordinate.
A local move that uses this edge is encoded by its root and the restriction
of the original state to the corresponding ball. The row bound on the local
kernel pays for all destinations of the same root and state together.
-/

namespace Papers.arxiv_2611_05981.Escape

open Finset

variable {n B : ℕ}

private theorem bound_origins (V : Finset (Fin n)) (hv : V.card ≤ B)
    (A : Finset (Assignment n)) (a : Assignment n) :
    (A.filter fun x ↦ ∀ j, j ∉ V → x j = a j).card ≤ 2 ^ B := by
  calc
    _ ≤ (univ : Finset (↥V → Bool)).card := by
      refine card_le_card_of_injOn (fun x : Assignment n ↦ V.restrict x)
        (fun _ _ ↦ mem_univ _) ?_
      intro x hx y hy he
      funext j
      by_cases hj : j ∈ V
      · exact congrFun he ⟨j, hj⟩
      · exact ((mem_filter.mp hx).2 j hj).trans ((mem_filter.mp hy).2 j hj).symm
    _ = 2 ^ V.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hv

private theorem edge_charge (V : Fin n → Finset (Fin n)) (hv : ∀ i, (V i).card ≤ B)
    (hu : ∀ u, (univ.filter fun i ↦ u ∈ V i).card ≤ B) (A : Finset (Assignment n))
    (e : Assignment n × Fin n) :
    (∑ i, ∑ x ∈ A, if e.2 ∈ V i ∧ (∀ j, j ∉ V i → x j = e.1 j) then (1 : ℝ) else 0) ≤
      B * (2 : ℝ) ^ B := by
  calc
    _ ≤ ∑ i, if e.2 ∈ V i then (2 : ℝ) ^ B else 0 := by
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : e.2 ∈ V i
      · simp only [hi, true_and, ↓reduceIte, sum_boole]
        exact_mod_cast bound_origins (V i) (hv i) A e.1
      · simp [hi]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hu e.2)) (by positivity)

/-- Bound the outgoing local flow by counting possible origins per edge. A
contributing transition only needs one matching edge, for example the first
edge exiting `A` along a path confined to the ball. -/
public theorem charge_le {K : Fin n → Assignment n → Assignment n → ℝ}
    (hp : ∀ i x y, 0 ≤ K i x y) (hr : ∀ i x, ∑ y, K i x y ≤ 1)
    (V : Fin n → Finset (Fin n)) (hv : ∀ i, (V i).card ≤ B)
    (hu : ∀ u, (univ.filter fun i ↦ u ∈ V i).card ≤ B) (A : Finset (Assignment n))
    (E : Finset (Assignment n × Fin n))
    (hpath : ∀ i x y, x ∈ A → y ∉ A → x i ≠ y i → 0 < K i x y →
      ∃ e ∈ E, e.2 ∈ V i ∧ ∀ j, j ∉ V i → x j = e.1 j) :
    (∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ i, if x i ≠ y i then K i x y / (hammingDist x y : ℝ) else 0) ≤
      (E.card : ℝ) * (B * 2 ^ B : ℝ) := by
  let matchEdge (x : Assignment n) (i : Fin n) (e : Assignment n × Fin n) :=
    e.2 ∈ V i ∧ ∀ j, j ∉ V i → x j = e.1 j
  calc
    _ ≤ ∑ x ∈ A, ∑ i, ∑ e ∈ E, if matchEdge x i e then (1 : ℝ) else 0 := by
      refine sum_le_sum fun x hx ↦ ?_
      rw [sum_comm]
      refine sum_le_sum fun i _ ↦ ?_
      rw [sum_boole]
      by_cases h : (E.filter (matchEdge x i)).Nonempty
      · calc
          _ ≤ ∑ y ∈ Aᶜ, K i x y := by
            refine sum_le_sum fun y _ ↦ ?_
            split
            · exact div_nat_le_self_of_nonneg (hp _ _ _) _
            · exact hp _ _ _
          _ ≤ ∑ y, K i x y :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ hp _ _ _
          _ ≤ 1 := hr _ _
          _ ≤ _ := by exact_mod_cast card_pos.mpr h
      · refine le_trans (le_of_eq (sum_eq_zero fun y hy ↦ ?_)) (by positivity)
        split
        next hne =>
          have hz : K i x y = 0 := le_antisymm (le_of_not_gt fun hpos ↦ by
            obtain ⟨e, he, hm⟩ := hpath i x y hx (mem_compl.mp hy) hne hpos
            exact h ⟨e, mem_filter.mpr ⟨he, hm⟩⟩) (hp i x y)
          rw [hz, zero_div]
        next => rfl
    _ = ∑ e ∈ E, ∑ i, ∑ x ∈ A, if matchEdge x i e then (1 : ℝ) else 0 := by
      rw [sum_comm]
      simp_rw [sum_comm (s := A) (t := E)]
      rw [sum_comm]
    _ ≤ ∑ _e ∈ E, (B * 2 ^ B : ℝ) := sum_le_sum fun e _ ↦ edge_charge V hv hu A e
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Papers.arxiv_2611_05981.Escape
