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

public import Papers.arxiv_2611_05981.NeighborhoodChildren

/-!
# Extending an exploration by one row
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {s : Signs k} {a : Fin s.1 → RowClause k z v}

/-- Inspect v, appending its new children without changing any old distance. -/
@[expose] def advance (L : Ledger n k) (s : Signs k) (a : Fin s.1 → RowClause k z v) :
    Ledger n k where
  seen := L.seen ∪ children a
  done := insert v L.done
  level := fun u ↦ if u ∈ L.seen then L.level u else L.level v + 1
  row := fun u ↦ if u = v then block (tag s a) else L.row u

theorem advance_extends (hv : v ∉ L.done) (s : Signs k) (a : Fin s.1 → RowClause k z v) :
    Extends L (advance L s a) :=
  ⟨subset_union_left, subset_insert _ _, fun _ hu ↦ ite_eq_left hu,
    fun u hu ↦ ite_eq_right (fun he : u = v ↦ hv (he ▸ hu))⟩

theorem advance_row (L : Ledger n k) (s : Signs k) (a : Fin s.1 → RowClause k z v) :
    (advance L s a).row v = block (tag s a) := ite_eq_left rfl

theorem advance_form (hv : v ∉ L.done) (s : Signs k) (a : Fin s.1 → RowClause k z v) :
    (advance L s a).form = L.form + block (tag s a) := by
  change ∑ u ∈ insert v L.done, (advance L s a).row u = _
  rw [sum_insert hv, advance_row, add_comm]
  exact congrArg (· + block (tag s a))
    (sum_congr rfl (fun u hu ↦ (advance_extends hv s a).row u hu))

theorem advance_card (hc : RowClean z v L.seen a) :
    (advance L s a).seen.card = L.seen.card + s.1 * (k - 1) :=
  (card_union_of_disjoint (children_fresh hc).symm).trans (by rw [children_card hc])

theorem Well.new_child (h : Well L z o H) (hv : v ∈ L.seen)
    (hc : RowClean z v L.seen a) (hu : u ∈ children a) :
    u ∈ (advance L s a).seen ∧ (advance L s a).level u = L.level v + 1 ∧
      u ∉ (advance L s a).done := by
  have hh := disjoint_left.mp (children_fresh hc) hu
  exact ⟨mem_union_right _ hu, ite_eq_right hh, fun hd ↦ hh (insert_subset_iff.mpr
    ⟨hv, h.sub⟩ hd)⟩

/-- Once these children are finished, exactly the old requests other
than v remain. This also covers a row at the last interior level. -/
theorem advance_pending (hc : RowClean z v L.seen a) :
    (advance L s a).pending H \ children a = (L.pending H).erase v ∧
    (L.pending H).erase v ⊆ (advance L s a).pending H := by
  have ho {u} (hu : u ∈ L.seen) :
      u ∈ (advance L s a).pending H ↔ u ∈ (L.pending H).erase v := by
    simp [mem_pending, advance, hu, and_left_comm]
  have hi : (L.pending H).erase v ⊆ (advance L s a).pending H := by
    intro u hu
    exact (ho (mem_pending.mp (mem_erase.mp hu).2).1).mpr hu
  refine ⟨Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_), hi⟩
  · obtain ⟨hp, hn⟩ := mem_sdiff.mp hu
    exact (ho ((mem_union.mp (mem_pending.mp hp).1).resolve_right hn)).mp hp
  · exact mem_sdiff.mpr ⟨hi hu, fun h ↦ disjoint_left.mp (children_fresh hc) h
      (mem_pending.mp (mem_erase.mp hu).2).1⟩

theorem Well.advance_cap (h : Well L z o H) (hv : v ∈ L.pending H)
    (hj : s.1 < k ^ 4) (hc : RowClean z v L.seen a) (u : Fin n) :
    degree (advance L s a).form u ≤ if u ∈ (advance L s a).done then k ^ 4 else 1 := by
  obtain ⟨hvs, _, hvd⟩ := mem_pending.mp hv
  rw [advance_form hvd, degree_add]
  change _ ≤ if u ∈ insert v L.done then _ else _
  by_cases he : u = v
  · subst u
    have hp := h.cap v hvs
    rw [ite_eq_right hvd] at hp
    rw [ite_eq_left (mem_insert_self _ _)]
    have hb : degree (block (tag s a)) v ≤ s.1 :=
      (Multiset.countP_le_card _ _).trans_eq (block_card _)
    omega
  simp only [mem_insert, he, false_or]
  by_cases hh : u ∈ L.seen
  · have h0 : degree (block (tag s a)) u = 0 := by
      apply degree_zero
      intro c hcc huc
      exact disjoint_left.mp (children_fresh hc)
        (children_block.mpr ⟨c, hcc, mem_erase.mpr ⟨he, huc⟩⟩) hh
    rw [h0, add_zero]
    exact h.cap u hh
  have h0 : degree L.form u = 0 := degree_zero fun _ hcc huc ↦ hh (h.scope hcc huc)
  rw [h0, zero_add, ite_eq_right (show u ∉ L.done from fun hd ↦ hh (h.sub hd))]
  exact degree_block hc he

end

end

end Papers.arxiv_2611_05981.Neighborhood
