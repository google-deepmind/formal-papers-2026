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

public import Papers.arxiv_2611_05981.EscapeUnforcedScore
import Papers.arxiv_2611_05981.EscapeWitnessTree
import Mathlib.Tactic.Positivity

/-!
# A single-flip witness for the unforced and isolated scores

The update at a root exchanges two solutions differing at that coordinate
when the root passes the tree test. This is a symmetric partial permutation.
The retained multiset determines both legality and the tree test, even for
different enumerations with different sets of omitted occurrences.
-/

namespace Papers.arxiv_2611_05981.Escape

open Finset BooleanFunction ConnectEvents

variable {n k : ℕ}

private def Valid (S : Multiset (RandomClause n k)) (x : Assignment n) : Prop :=
  ∀ c ∈ S, (sat (drawClause c) x).Nonempty

private theorem valid_alive (S : Multiset (RandomClause n k)) (z x : Assignment n) :
    Valid (alive S z) x ↔ Satisfies (drawFormula (indexed S)) (kept S z) x := by
  constructor
  · intro h j hj
    have hc := (indexed_mem S _).mpr ⟨j, mem_univ _, rfl⟩
    exact h _ (Multiset.mem_filter.mpr ⟨hc, (mem_filter.mp hj).2⟩)
  · intro h c hc
    obtain ⟨hc, hz⟩ := Multiset.mem_filter.mp hc
    obtain ⟨j, hj, rfl⟩ := (indexed_mem S c).mp hc
    exact h j (mem_filter.mpr ⟨hj, hz⟩)

private def Permitted (D : ℕ) (S : Multiset (RandomClause n k)) (i : Fin n)
    (x y : Assignment n) : Prop :=
  y = flipCoord i x ∧ Valid S x ∧ Valid S y ∧
    ∃ R z, alive R z = S ∧
      LocallyTreeStructured (drawFormula (indexed R)) (kept R z) (2 * k + 4) D i

private theorem Permitted.reverse {D : ℕ} {S : Multiset (RandomClause n k)} {i : Fin n}
    {x y : Assignment n} (h : Permitted D S i x y) : Permitted D S i y x :=
  ⟨by rw [h.1, flipCoord_flipCoord], h.2.2.1, h.2.1, h.2.2.2⟩

open scoped Classical in
private noncomputable def exchange (D : ℕ) : Kernels n k :=
  fun S i x y ↦ if Permitted D S i x y then 1 else 0

open scoped Classical in
private theorem exchange_nonneg (D : ℕ) (S : Multiset (RandomClause n k))
    (i : Fin n) (x y : Assignment n) : 0 ≤ exchange D S i x y :=
  ite_nonneg zero_le_one le_rfl

private theorem exchange_symm (D : ℕ) (S : Multiset (RandomClause n k))
    (i : Fin n) (x y : Assignment n) : exchange D S i x y = exchange D S i y x := by
  classical
  exact if_congr (show Permitted D S i x y ↔ Permitted D S i y x from
    ⟨Permitted.reverse, Permitted.reverse⟩) rfl rfl

private theorem exchange_rows (D : ℕ) (S : Multiset (RandomClause n k))
    (i : Fin n) (x : Assignment n) : ∑ y, exchange D S i x y ≤ 1 := by
  calc
    _ ≤ ∑ y, if y = flipCoord i x then (1 : ℝ) else 0 := by
      refine sum_le_sum fun y _ ↦ ?_
      unfold exchange
      split
      next h => exact (ite_eq_left h.1).symm.le
      next => exact ite_nonneg zero_le_one le_rfl
    _ = _ := by simp

private theorem valid_unforced_flip (S : Multiset (RandomClause n k)) (z : Assignment n)
    (i : Fin n) (hi : ¬ ∃ c ∈ alive S z, Forces (drawClause c) z i) :
    Valid (alive S z) (flipCoord i z) := by
  rw [valid_alive]
  have hz : Satisfies (drawFormula (indexed S)) (kept S z) z :=
    fun j hj ↦ (mem_filter.mp hj).2
  rw [satisfies_flip_iff hz]
  intro j hj hf
  have hc := (indexed_mem S _).mpr ⟨j, mem_univ _, rfl⟩
  exact hi ⟨indexed S j, Multiset.mem_filter.mpr ⟨hc, (mem_filter.mp hj).2⟩, hf⟩

private theorem exchange_dominates (D : ℕ) :
    Dominates D (exchange (n := n) (k := k) D) unforcedScore := by
  intro S z i ht
  have hpos (y : Assignment n) (_ : y ∈ univ) :
      0 ≤ if z i ≠ y i then exchange D (alive S z) i z y / (hammingDist z y : ℝ) else 0 :=
    ite_nonneg (div_nonneg (exchange_nonneg _ _ _ _ _) (by positivity)) le_rfl
  unfold unforcedScore
  split
  · exact sum_nonneg hpos
  next hi =>
    have hz : Valid (alive S z) z := fun _ hc ↦ (Multiset.mem_filter.mp hc).2
    have hp : Permitted D (alive S z) i z (flipCoord i z) :=
      ⟨rfl, hz, valid_unforced_flip S z i hi, S, z, rfl, ht⟩
    have hne : z i ≠ flipCoord i z i := by simp
    have hd : hammingDist z (flipCoord i z) = 1 := by
      simpa using (hammingDist_flip_of_ne hne).symm
    refine le_trans ?_ (single_le_sum hpos (mem_univ (flipCoord i z)))
    rw [ite_eq_left hne, exchange, ite_eq_left hp, hd, Nat.cast_one, div_one]

private theorem exchange_updates (D : ℕ) :
    LocalUpdates D (exchange (n := n) (k := k) D) := by
  refine ⟨exchange_nonneg D, exchange_symm D, exchange_rows D, ?_⟩
  intro S z i x y _ hk
  have hp : Permitted D (alive S z) i x y := by
    by_contra h
    simp [exchange, h] at hk
  obtain ⟨rfl, hx, hy, R, a, he, ht⟩ := hp
  have hi : LocallyTreeStructured (drawFormula (indexed S)) (kept S z) (2 * k + 4) D i :=
    tree_mask_congr ((alive_kept R a).trans (he.trans (alive_kept S z).symm)) ht
  refine ⟨[i], .cons i ((valid_alive S z x).mp hx) (.nil ((valid_alive S z _).mp hy)), ?_⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  rw [truncatedBall, ite_eq_left hi]
  exact root_mem_ball _ _ _

/-- Each qualifying unforced root can be flipped by a reversible unit move. -/
public theorem unforced_updates (D : ℕ) :
    ∃ K : Kernels n k, LocalUpdates D K ∧ Dominates D K unforcedScore :=
  ⟨exchange D, exchange_updates D, exchange_dominates D⟩

/-- The isolated-root observable admits symmetric local kernels with legal
single-step paths and the required pointwise root-flow comparison. -/
public theorem isolated_updates (D : ℕ) :
    ∃ K : Kernels n k, LocalUpdates D K ∧ Dominates D K isolated :=
  ⟨exchange D, exchange_updates D, fun S z i h ↦
    (isolated_le_unforced _ _ _).trans (exchange_dominates D S z i h)⟩

end Papers.arxiv_2611_05981.Escape
