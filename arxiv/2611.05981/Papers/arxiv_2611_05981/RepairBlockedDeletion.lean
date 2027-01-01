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

public import Papers.arxiv_2611_05981.RepairBlockedMark
public import Papers.arxiv_2611_05981.PoissonDeletion
import Mathlib.Tactic.Positivity

/-!
# Deleting a blocked clause in Lemma 7.11(i)

For a fixed avoided set, allow the forbidden roots to depend on the entire
draw. Inserting a clause whose true literals lie inside the avoided set
must leave the forbidden roots outside it unchanged. The tail estimate
includes the event that at most half of all roots are forbidden.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation

variable {n k m : ℕ} {z : Assignment n} {B : Finset (Fin n)}
  {D : Multiset (RandomClause n k) → Finset (Fin n)}

/-- Restoring a clause whose true literals all lie in the avoided set
does not affect the forbidden roots outside that set. -/
@[expose] def StableRoots (z : Assignment n) (B : Finset (Fin n))
    (D : Multiset (RandomClause n k) → Finset (Fin n)) : Prop :=
  ∀ S c, sat (drawClause c) z ⊆ B →
    (D S).card ≤ (D ({c} + S)).card ∧ B ∪ D ({c} + S) = B ∪ D S

theorem forcedVars_stable (z : Assignment n) (B : Finset (Fin n)) :
    StableRoots z B (k := k) (forcedVars z) := by
  intro S c h
  have hs : forcedVars z S ⊆ forcedVars z ({c} + S) := by
    intro i hi
    obtain ⟨d, hd, hf⟩ := mem_forcedVars.mp hi
    exact mem_forcedVars.mpr ⟨d, Multiset.mem_add.mpr (Or.inr hd), hf⟩
  refine ⟨card_le_card hs, Subset.antisymm ?_ (union_subset_union_right hs)⟩
  intro i hi
  rcases mem_union.mp hi with hit | hit
  · exact mem_union_left _ hit
  obtain ⟨d, hd, hf⟩ := mem_forcedVars.mp hit
  rcases Multiset.mem_add.mp hd with hd | hd
  · obtain rfl := Multiset.mem_singleton.mp hd
    exact mem_union_left _ (h (hf.symm ▸ mem_singleton_self _))
  · exact mem_union_right _ (mem_forcedVars.mpr ⟨d, hd, hf⟩)

variable {u : ℝ}

private theorem delete_mark (h : StableRoots z B D) {S : Multiset (RandomClause n k)}
    {c : RandomClause n k} {r : ℕ}
    (hc : blockedMark z B (D ({c} + S)) c)
    (hs : ((D ({c} + S)).card : ℝ) ≤ u ∧
      r + 1 ≤ ({c} + S).countP (blockedMark z B (D ({c} + S)))) :
    blockedMark z B (D S) c ∧ ((D S).card : ℝ) ≤ u ∧
      r ≤ S.countP (blockedMark z B (D S)) := by
  obtain ⟨hl, hu⟩ := h S c hc.1
  have he (d : RandomClause n k) : blockedMark z B (D ({c} + S)) d = blockedMark z B (D S) d := by
    simp only [blockedMark, hu]
  refine ⟨(he c).mp hc, (Nat.cast_le.mpr hl).trans hs.1, ?_⟩
  have hr := hs.2
  rw [Multiset.singleton_add] at hr hc he
  rw [Multiset.countP_cons_of_pos _ hc] at hr
  exact (Nat.le_of_succ_le_succ hr).trans_eq (Multiset.countP_congr rfl fun d _ ↦ he d)

/-- Deletion bound with a one-clause mass limit `p` valid for every
possible forbidden set of size at most the specified cutoff. -/
theorem blocked_tail (hkn : k ≤ n) (m : ℕ) (hD : StableRoots z B D) {p : ℝ}
    (hp : 0 ≤ p) (hb : ∀ A : Finset (Fin n), (A.card : ℝ) ≤ u →
      (∑ c, if blockedMark z B A c then clauseWeight hkn c else 0) ≤ p) (r : ℕ) :
    poissonMass (clauseWeight hkn) (fun S ↦
      if ((D S).card : ℝ) ≤ u ∧ r ≤ S.countP (blockedMark z B (D S)) then 1 else 0) m ≤
      ((m : ℝ) * p) ^ r / r.factorial := by
  let E (l : ℕ) (S : Multiset (RandomClause n k)) :=
    ((D S).card : ℝ) ≤ u ∧ l ≤ S.countP (blockedMark z B (D S))
  let g (l : ℕ) (S : Multiset (RandomClause n k)) := if E l S then (1 : ℝ) else 0
  let f (l : ℕ) (S : Multiset (RandomClause n k)) (c : RandomClause n k) :=
    if E (l + 1) S ∧ blockedMark z B (D S) c then (1 : ℝ) else 0
  refine poisson_deletion_tail (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
    (by positivity) g (by intro l S; unfold g; split <;> simp) f ?_ ?_ r
  · intro l j d
    by_cases h : E (l + 1) (bag d)
    · have ht := h.2
      rw [countP_bag] at ht
      simp only [f, g, h, true_and, ite_true, mul_one, sum_boole]
      exact_mod_cast ht
    · simp [g, f, h]
  · intro l S
    by_cases h : E l S
    · simp only [g, h, ite_true, mul_one]
      refine mul_le_mul_of_nonneg_left ((sum_le_sum ?_).trans (hb _ h.1)) (Nat.cast_nonneg m)
      intro c _
      unfold f
      split
      · next h' =>
        rw [ite_eq_left (delete_mark hD h'.2 h'.1).1, mul_one]
      · rw [mul_zero]
        exact ite_nonneg (clauseWeight_pos hkn c).le le_rfl
    · have he (c : RandomClause n k) : f l ({c} + S) c = 0 := by
        unfold f
        exact ite_eq_right fun h' ↦ h (delete_mark hD h'.2 h'.1).2
      simp only [he, mul_zero, sum_const_zero, g, ite_eq_right h, le_refl]

end

end Papers.arxiv_2611_05981.LocalRepair
