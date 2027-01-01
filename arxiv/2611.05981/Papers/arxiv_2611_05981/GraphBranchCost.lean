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

public import Papers.arxiv_2611_05981.GraphBranch

/-!
# Accounting for cyclic neighborhoods and degree overflow
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n d m N l K r : ℕ}

open scoped Classical in
/-- Indicator of a failed disjoint tree exploration with cutoff K. -/
@[expose] def failed (K r : ℕ) (F : Instance n (d + 1)) (v : Fin n) : ℝ :=
  if Branch K r F v then 0 else 1

theorem failed_mem (K r : ℕ) (F : Instance n (d + 1)) (v : Fin n) :
    failed K r F v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold failed
  split <;> simp

theorem separate_of_cost (F : Instance n (d + 1)) (r : ℕ) (I : Fin l → Fin n)
    (h : pairCost (closePair (r + r) F) I < 1) : Separate F r I := by
  intro i j hij
  refine disjoint_left.mpr fun b hi hj ↦ ?_
  have he : Reach F (r + r) (I i) (I j) :=
    (show Reach F r (I i) b from hi).trans (Reach.symm hj)
  have hp := pairCost_at (closePair_pos (r + r) F) I hij
  unfold Reach at he
  rw [closePair, ite_eq_left he] at hp
  exact h.not_ge hp

theorem branches_of_cost (F : Instance n (d + 1)) (K r : ℕ) (I : Fin l → Fin n)
    (h : singleCost (failed K r F) I < 1) : ∀ i, Branch K r F (I i) := by
  intro i
  have hs := single_le_sum (f := fun j ↦ failed K r F (I j))
    (fun _ _ ↦ (failed_mem _ _ _ _).1) (mem_univ i)
  by_contra hh
  rw [failed, ite_eq_right hh] at hs
  exact h.not_ge hs

/-- A child failure or an intersection of two child neighborhoods. -/
@[expose] def branchCost (K r : ℕ) (F : Instance n (d + 1)) (I : Fin l → Fin n) :=
  singleCost (failed K r F) I + pairCost (closePair (r + r) F) I

theorem branchCost_pos (F : Instance n (d + 1)) (K r : ℕ) (I : Fin l → Fin n) :
    0 ≤ branchCost K r F I :=
  add_nonneg (sum_nonneg fun _ _ ↦ (failed_mem _ _ _ _).1)
    (pairCost_pos (closePair_pos _ _) I)

theorem failed_rebuild (h : N < K) (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) (r : ℕ) :
    failed K (r + 1) (rebuild v y x) v ≤ branchCost K r (bag y) (partners x) := by
  by_cases hc : branchCost K r (bag y) (partners x) < 1
  · have hs := separate_of_cost (bag y) r (partners x) ((le_add_of_nonneg_left
      (show 0 ≤ singleCost (failed K r (bag y)) (partners x) from
        sum_nonneg fun _ _ ↦ (failed_mem _ _ _ _).1)).trans_lt hc)
    have hb := branches_of_cost (bag y) K r (partners x) ((le_add_of_nonneg_right
      (pairCost_pos (closePair_pos _ _) _)).trans_lt hc)
    rw [failed, ite_eq_left (branch_rebuild v y x h hs hb)]
    exact branchCost_pos _ _ _ _
  exact (failed_mem _ _ _ _).2.trans (le_of_not_gt hc)

theorem branchCost_le (hn : 0 < n) (K r l : ℕ) (F : Instance n (d + 1)) :
    E (sites hn l) (branchCost K r F) ≤
      l * E (uniformIdx hn) (failed K r F) +
        l * (l * E (uniformIdx hn) (portion (r + r) F)) := by
  unfold branchCost sites
  rw [E_add, singleCost_eq]
  refine add_le_add le_rfl ?_
  simpa only [closePair_eq] using
    pairCost_le (uniformIdx hn) _ (closePair_pos (r + r) F) l

theorem failed_ordered (hn : 0 < n) (hd : d ≤ n) (h : N < K) (v : Fin (n + 1))
    (y : FormulaDraw n (d + 1) m) (r : ℕ) :
    E (iid (ordered hd) N) (fun x ↦ failed K (r + 1) (rebuild v y x) v) ≤
      ratio n d N * (↑(N * d) * E (uniformIdx hn) (failed K r (bag y)) +
        ↑(N * d) * (↑(N * d) * E (uniformIdx hn) (portion (r + r) (bag y)))) :=
  (partners_le hn hd _ _ (branchCost_pos (bag y) K r)
    (fun x ↦ failed_rebuild h v y x r)).trans
      (mul_le_mul_of_nonneg_left (branchCost_le _ _ _ _ _) (ratio_nonneg _ _ _))

end

end

end Papers.arxiv_2611_05981.GraphLaw
