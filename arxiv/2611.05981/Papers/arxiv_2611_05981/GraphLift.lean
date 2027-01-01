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

public import Papers.arxiv_2611_05981.CavityInsert
public import Papers.arxiv_2611_05981.RandomFormula

/-!
# Reindexing a simple signed clause after deleting one variable
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {n d k : ℕ} {v : Fin (n + 1)}

/-- The order-preserving embedding skipping the deleted site. -/
@[expose] def skip (v : Fin (n + 1)) : Fin n ↪ Fin (n + 1) :=
  ⟨v.succAbove, Fin.succAbove_right_injective⟩

theorem skip_ne (v : Fin (n + 1)) (i : Fin n) : skip v i ≠ v :=
  Fin.succAbove_ne v i

theorem skip_mem (v : Fin (n + 1)) (i : Fin n) (s : Finset (Fin n)) :
    skip v i ∈ s.map (skip v) ↔ i ∈ s := mem_map' _

theorem skip_out (v : Fin (n + 1)) (s : Finset (Fin n)) : v ∉ s.map (skip v) := by
  intro h
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  exact skip_ne v i hi

/-- A clause on the surviving labels, regarded as a clause on the enlarged space. -/
@[expose] def lift (v : Fin (n + 1)) (c : RandomClause n k) : RandomClause (n + 1) k :=
  ⟨⟨c.1.val.map (skip v), mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_map]; exact (mem_powersetCard.mp c.1.property).2⟩⟩,
    fun i ↦ insertBit v false (drawClause c).sign i⟩

/-- The incident clause with a specified falsifying bit at the new root. -/
@[expose] def join (v : Fin (n + 1)) (b : Bool) (c : RandomClause n d) :
    RandomClause (n + 1) (d + 1) :=
  ⟨⟨insert v (c.1.val.map (skip v)), mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_insert_of_notMem (skip_out v _), card_map, (mem_powersetCard.mp c.1.property).2]⟩⟩,
    fun i ↦ insertBit v (!b) (drawClause c).sign i⟩

/-- Coordinate value that falsifies a literal. -/
@[expose] def wrong (c : RandomClause n k) (i : Fin n) := !(drawClause c).sign i

theorem wrong_at (c : RandomClause n k) (i : Fin n) (hi : i ∈ c.1.val) :
    wrong c i = !c.2 ⟨i, hi⟩ := by simp [wrong, drawClause, hi]

theorem lift_mem (v : Fin (n + 1)) (c : RandomClause n k) (i : Fin n) :
    skip v i ∈ (lift v c).1.val ↔ i ∈ c.1.val := skip_mem _ _ _

theorem join_mem (v : Fin (n + 1)) (b : Bool) (c : RandomClause n d) (i : Fin n) :
    skip v i ∈ (join v b c).1.val ↔ i ∈ c.1.val := by
  rw [join]
  exact (mem_insert.trans (or_iff_right (skip_ne v i))).trans (skip_mem _ _ _)

theorem join_root (v : Fin (n + 1)) (b : Bool) (c : RandomClause n d) :
    v ∈ (join v b c).1.val := mem_insert_self _ _

theorem lift_wrong (v : Fin (n + 1)) (c : RandomClause n k) (i : Fin n) (hi : i ∈ c.1.val) :
    wrong (lift v c) (skip v i) = wrong c i := by
  rw [wrong_at _ _ ((lift_mem v c i).mpr hi)]
  exact congrArg Bool.not (congrFun (drop_insert v false (drawClause c).sign) i)

theorem join_wrong (v : Fin (n + 1)) (b : Bool) (c : RandomClause n d) (i : Fin n)
    (hi : i ∈ c.1.val) : wrong (join v b c) (skip v i) = wrong c i := by
  rw [wrong_at _ _ ((join_mem v b c i).mpr hi)]
  exact congrArg Bool.not (congrFun (drop_insert v (!b) (drawClause c).sign) i)

theorem root_wrong (v : Fin (n + 1)) (b : Bool) (c : RandomClause n d) :
    wrong (join v b c) v = b := by
  rw [wrong_at _ _ (join_root v b c)]
  change (!(insertBit v (!b) (drawClause c).sign v)) = b
  rw [insert_root, Bool.not_not]

end

end

end Papers.arxiv_2611_05981.GraphLaw
