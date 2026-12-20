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

public import Papers.arxiv_2611_05981.RepairIndependentData
import Mathlib.Tactic.Linarith

/-!
# Poisson deletion with a tag for the two sources
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Independent

public section

noncomputable section

open Finset Filter Augmentation Connectivity ConnectEvents Spread

variable {n k m j : ℕ} {z : Assignment n} {ρ : ℝ}

open Escape

variable {B : Finset (Fin n)} {S : Multiset (Tagged n k)} {c : Tagged n k}

/-- A mark is tested against the reduced first sample regardless of its own tag. -/
@[expose] def mark (z : Assignment n) (B : Finset (Fin n)) (S : Multiset (Tagged n k))
    (c : Tagged n k) := blockedMark z B (unavailable z B (first S)) c.2

instance (z : Assignment n) (B : Finset (Fin n)) (S : Multiset (Tagged n k)) :
    DecidablePred (mark z B S) := fun c ↦
  inferInstanceAs (Decidable (blockedMark z B (unavailable z B (first S)) c.2))

theorem mark_stable (hc : mark z B ({c} + S) c) :
    unavailable z B (first ({c} + S)) = unavailable z B (first S) := by
  have he : reduced z B (first ({c} + S)) = reduced z B (first S) := by
    have h := hc.1
    rcases c with ⟨b, c⟩
    change sat (drawClause c) z ⊆ B at h
    cases b <;> simp [first, reduced, h]
  unfold unavailable
  rw [he]

theorem mark_delete {r : ℕ} (hc : mark z B ({c} + S) c)
    (he : ((unavailable z B (first ({c} + S))).card : ℝ) ≤ (n : ℝ) / 2 ∧
      r + 1 ≤ ({c} + S).countP (mark z B ({c} + S))) :
    mark z B S c ∧ ((unavailable z B (first S)).card : ℝ) ≤ (n : ℝ) / 2 ∧
      r ≤ S.countP (mark z B S) := by
  have hh := mark_stable hc
  have hm (v : Tagged n k) : mark z B ({c} + S) v = mark z B S v := by rw [mark, mark, hh]
  have ht := he.2
  rw [Multiset.singleton_add] at ht hc hm
  rw [Multiset.countP_cons_of_pos _ hc] at ht
  exact ⟨(hm c).mp hc, hh ▸ he.1, (Nat.le_of_succ_le_succ ht).trans_eq
    (Multiset.countP_congr rfl fun v _ ↦ hm v)⟩

theorem marked_mass (h : k ≤ n) (hn : 0 < n) (hb : (B.card : ℝ) ≤ (n : ℝ) / 20)
    (hs : ((unavailable z B (first S)).card : ℝ) ≤ (n : ℝ) / 2) :
    (∑ c, prob h c * (if mark z B S c then 1 else 0)) ≤ (3 / 5) ^ k / 2 ^ k := by
  have ht := prob_sum h (fun c ↦ if blockedMark z B (unavailable z B (first S)) c then 1 else 0)
  refine ht.le.trans ?_
  simpa only [mul_ite, mul_one, mul_zero] using
    blockedMark_mass hn h z B (unavailable z B (first S)) hb hs

theorem marked_tail (h : k ≤ n) (hn : 0 < n) (m : ℕ)
    (hb : (B.card : ℝ) ≤ (n : ℝ) / 20) (r : ℕ) :
    cost h m (fun S ↦ ((unavailable z B (first S)).card : ℝ) ≤ (n : ℝ) / 2 ∧
      r ≤ S.countP (mark z B S)) ≤
      ((↑(m + m : ℕ) : ℝ) * ((3 / 5) ^ k / 2 ^ k)) ^ r / r.factorial := by
  let E (l : ℕ) (S : Multiset (Tagged n k)) :=
    ((unavailable z B (first S)).card : ℝ) ≤ (n : ℝ) / 2 ∧ l ≤ S.countP (mark z B S)
  let g (l : ℕ) (S : Multiset (Tagged n k)) := if E l S then (1 : ℝ) else 0
  let f (l : ℕ) (S : Multiset (Tagged n k)) (c : Tagged n k) :=
    if E (l + 1) S ∧ mark z B S c then (1 : ℝ) else 0
  rw [cost_eq]
  refine poisson_deletion_tail (prob_pos h) (prob_total h) (by positivity)
    g (by intro l S; unfold g; split <;> simp) f ?_ ?_ r
  · intro l j d
    by_cases he : E (l + 1) (bag d)
    · have ht := he.2
      rw [countP_bag] at ht
      simp only [f, g, he, true_and, ite_true, mul_one, sum_boole]
      exact_mod_cast ht
    · simp [g, f, he]
  · intro l S
    by_cases he : E l S
    · simp only [g, he, ite_true, mul_one]
      refine mul_le_mul_of_nonneg_left
        ((sum_le_sum ?_).trans (marked_mass h hn hb he.1)) (by positivity)
      intro c _
      apply mul_le_mul_of_nonneg_left _ (prob_pos h c)
      unfold f
      split
      · next h' => exact le_of_eq (ite_eq_left (mark_delete h'.2 h'.1).1).symm
      · exact ite_nonneg zero_le_one le_rfl
    · have hv (c : Tagged n k) : f l ({c} + S) c = 0 := by
        unfold f
        exact ite_eq_right fun h' ↦ he (mark_delete h'.2 h'.1).2
      simp only [hv, mul_zero, sum_const_zero, g, ite_eq_right he, le_refl]

end

end

end Papers.arxiv_2611_05981.LocalRepair.Independent
