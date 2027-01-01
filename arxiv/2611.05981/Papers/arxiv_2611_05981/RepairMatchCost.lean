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

public import Papers.arxiv_2611_05981.RepairLoopCost

/-!
# Scans in the two shortest-path computations for one repair step
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open PairMatching RepairAugment

/-- Scan every neighbor and each entry of the previous table for every row.
Include the final search from the unmatched copy. -/
@[expose] def tableWork (F : Formula n m) (A : Finset (Copy m))
    (f : Copy m → Fin n) (a : Copy m) : ℕ :=
  let T := suffixTable (neighbors F) A f (A.image f)
  (∑ r ∈ range A.card, ∑ i ∈ A, ((neighbors F i).card + (T r).card)) +
    ((neighbors F a).card + (T A.card).card)

/-- Worst-case scan count for one table of matched copies. -/
@[expose] def tableBudget (m k : ℕ) := ((2 * m) ^ 2 + 1) * (k + 2 * m)

theorem tableWork_le (hw : ∀ j, (F j).vars.card ≤ k)
    (A : Finset (Copy m)) (f : Copy m → Fin n) (a : Copy m) :
    tableWork F A f a ≤ tableBudget m k := by
  have hc : A.card ≤ 2 * m := by
    have he : Fintype.card (Copy m) = m * 2 := by
      rw [← Fintype.card_congr (toLex : Fin m × Bool ≃ Copy m)]
      simp
    exact (card_le_univ A).trans (he.trans (mul_comm _ _)).le
  have hn (i : Copy m) : (neighbors F i).card ≤ k := hw _
  exact (scan_bound (I := A) (f := f) (U := A.image f) (x := a) hn).trans
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_left hc _) _) (Nat.add_le_add_left hc _))

/-- Include the second table precisely when the first augmentation succeeds. -/
@[expose] def matchingWork : Charge F I x := fun s j ↦
  if j ∈ s.J then 0 else
  if h : 0 < n then
    let A := copies s.J
    let f := s.M.point ⟨0, h⟩
    let a := toLex (j, false)
    tableWork F A f a +
      match RepairAugment.augment (neighbors F) A f a with
      | none => 0
      | some g => tableWork F (insert a A) g (toLex (j, true))
  else 0

theorem matchingWork_le (hw : ∀ j, (F j).vars.card ≤ k) (s : State F I x) (j : Fin m) :
    matchingWork s j ≤ 2 * tableBudget m k := by
  unfold matchingWork
  rw [two_mul]
  split
  · exact Nat.zero_le _
  split
  · dsimp only
    refine Nat.add_le_add (tableWork_le hw _ _ _) ?_
    split
    · exact Nat.zero_le _
    · exact tableWork_le hw _ _ _
  · exact Nat.zero_le _

end

end

end Papers.arxiv_2611_05981.LocalRepair
