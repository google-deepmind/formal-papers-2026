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

public import Papers.arxiv_2611_05981.NeighborhoodLedger

/-!
# Positions and degrees in a collision-free row
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}

/-- Flatten the j groups of k-1 new variables in the order used by the tree law. -/
@[expose] def kids (d : Fin j → RowClause k z v) (i : Fin (j * (k - 1))) :=
  child (d (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

theorem kids_pair (d : Fin j → RowClause k z v) (a : Fin j) (i : Fin (k - 1)) :
    kids d (finProdFinEquiv (a, i)) = child (d a) i := by simp [kids]

variable {d : Fin j → RowClause k z v}

theorem kids_inj (hc : RowClean z v V d) : Function.Injective (kids d) := by
  intro i l he
  obtain ⟨⟨a, p⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, q⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [kids_pair, kids_pair] at he
  have hab : a = b := by
    by_contra h
    exact disjoint_left.mp (hc.2 a b h) (child_mem (d a) p)
      (he.symm ▸ child_mem (d b) q : child (d a) p ∈ rowPartners (d b))
  subst b
  rw [child_inj (d a) he]

/-- The labels discovered by the current row. -/
@[expose] def children (d : Fin j → RowClause k z v) := univ.image (kids d)

theorem mem_children : u ∈ children d ↔ ∃ i, u ∈ rowPartners (d i) := by
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := mem_image.mp h
    exact ⟨_, child_mem _ _⟩
  · rintro ⟨a, ha⟩
    obtain ⟨i, rfl⟩ := child_surj ha
    exact mem_image.mpr ⟨_, mem_univ _, kids_pair d a i⟩

theorem children_fresh (hc : RowClean z v V d) : Disjoint (children d) V := by
  refine disjoint_left.mpr fun u hu hv ↦ ?_
  obtain ⟨i, hi⟩ := mem_children.mp hu
  exact disjoint_left.mp (hc.1 i) hi hv

theorem children_card (hc : RowClean z v V d) : (children d).card = j * (k - 1) := by
  rw [children, card_image_of_injective _ (kids_inj hc), card_fin]

theorem mem_block {x : Cloud (Item k z v)} : c ∈ block x ↔ ∃ i, c = signed (x.2 i) := by
  simp [block, bag, Multiset.mem_sum]

theorem block_card (x : Cloud (Item k z v)) : (block x).card = x.1 := by
  simp [block, bag, Multiset.card_sum]

variable {s : Signs k} {a : Fin s.1 → RowClause k z v}

theorem children_block :
    u ∈ children a ↔ ∃ c ∈ block (tag s a), u ∈ (drawClause c).vars.erase v := by
  rw [mem_children]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, mem_block.mpr ⟨i, rfl⟩, hi⟩
  · rintro ⟨c, hc, hu⟩
    obtain ⟨i, rfl⟩ := mem_block.mp hc
    exact ⟨i, hu⟩

theorem degree_block (hc : RowClean z v V a) (hu : u ≠ v) :
    degree (block (tag s a)) u ≤ 1 := by
  rw [degree, block, countP_bag]
  refine card_le_one.mpr fun i hi l hl ↦ ?_
  by_contra h
  exact disjoint_left.mp (hc.2 i l h) (mem_erase.mpr ⟨hu, (mem_filter.mp hi).2⟩)
    (mem_erase.mpr ⟨hu, (mem_filter.mp hl).2⟩)

end

end

end Papers.arxiv_2611_05981.Neighborhood
