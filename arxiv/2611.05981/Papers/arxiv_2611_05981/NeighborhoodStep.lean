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

public import Papers.arxiv_2611_05981.NeighborhoodAdvance

/-!
# Preservation of the tree invariants during exploration
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {s : Signs k} {a : Fin s.1 → RowClause k z v}

/-- A collision-free, short row gives another valid partial neighborhood. -/
theorem Well.advance (h : Well L z o H) (hv : v ∈ L.pending H)
    (hj : s.1 < k ^ 4) (hc : RowClean z v L.seen a) :
    Well (advance L s a) z o H := by
  obtain ⟨hvs, hvl, hvd⟩ := mem_pending.mp hv
  have he := advance_extends hvd s a
  refine ⟨he.seen h.root, (he.level o h.root).trans h.zero, ?_, ?_, ?_, ?_, ?_,
    fun u _ ↦ h.advance_cap hv hj hc u, ?_⟩
  · intro u hu
    rcases mem_union.mp hu with hp | hp
    · rw [he.level u hp]
      exact h.depth u hp
    · rw [(h.new_child hvs hc hp).2.1]
      exact hvl
  · intro u hu
    rcases mem_insert.mp hu with rfl | hp
    · exact ⟨he.seen hvs, (he.level _ hvs).trans_lt hvl⟩
    · exact ⟨he.seen (h.sub hp), (he.level _ (h.sub hp)).trans_lt (h.inside _ hp).2⟩
  · intro u hu c hh
    rcases mem_insert.mp hu with rfl | hp
    · rw [advance_row] at hh
      obtain ⟨i, rfl⟩ := mem_block.mp hh
      exact ⟨signed_active _, signed_parent _⟩
    · rw [he.row u hp] at hh
      exact h.marks u hp c hh
  · intro w hw c hh u hu
    rcases mem_insert.mp hw with rfl | hp
    · rw [advance_row] at hh
      have hnew := h.new_child hvs hc (children_block.mpr ⟨c, hh, hu⟩)
      rw [he.level _ hvs]
      exact ⟨hnew.1, hnew.2.1⟩
    · rw [he.row w hp] at hh
      obtain ⟨ha, ht⟩ := h.step w hp c hh u hu
      rw [he.level _ (h.sub hp), he.level _ ha]
      exact ⟨he.seen ha, ht⟩
  · intro u hu hne
    rcases mem_union.mp hu with hp | hp
    · obtain ⟨w, hw, c, hh, hu⟩ := h.reached u hp hne
      exact ⟨w, he.done hw, c, (he.row w hw).symm ▸ hh, hu⟩
    · refine ⟨v, mem_insert_self _ _, ?_⟩
      rw [advance_row]
      exact children_block.mp hp
  · rw [advance_card hc, h.size, advance_form hvd, Multiset.card_add, block_card]
    change 1 + (k - 1) * L.form.card + s.1 * (k - 1) =
      1 + (k - 1) * (L.form.card + s.1)
    rw [mul_add, mul_comm s.1, add_assoc]

end

end

end Papers.arxiv_2611_05981.Neighborhood
