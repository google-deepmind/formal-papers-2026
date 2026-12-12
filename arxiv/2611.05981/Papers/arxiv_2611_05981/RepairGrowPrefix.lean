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

public import Papers.arxiv_2611_05981.RepairGrow

/-!
# Prefixes of an accepted tree

Restrict the target tree to any subset of its clauses. This determines
the variables as its root and the children of the chosen clauses, and
the corresponding entries in all three tables. A prefix with no remaining
obligation must be the full tree, by induction on the variable depth.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

variable {n m b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {s : State F I x} {j : Fin m}

namespace TreeCode

variable {g : TreeCode n m} {C : Finset (Fin m)}

theorem eq_tables {t u : TreeCode n m} (hr : t.root = u.root) (hv : t.vars = u.vars)
    (hc : t.clauses = u.clauses) (hp : ∀ c, t.parent c = u.parent c)
    (hw : ∀ c, t.child c = u.child c) (hl : ∀ v, t.level v = u.level v) : t = u := by
  cases t
  cases u
  exact (TreeCode.mk.injEq ..).mpr ⟨hr, hv, hc, funext hp, funext hw, funext hl⟩

/-- The canonical restriction to the selected occurrences. Only the root
and the children of those occurrences retain their level entries. -/
@[expose] def part (g : TreeCode n m) (C : Finset (Fin m)) : TreeCode n m where
  root := g.root
  vars := insert g.root (C.image g.child)
  clauses := C
  parent i := if i ∈ C then g.parent i else g.root
  child i := if i ∈ C then g.child i else g.root
  level v := if v ∈ insert g.root (C.image g.child) then g.level v else ⟨0, g.root.pos⟩

theorem mem_todo {t : TreeCode n m} {a : Fin n ×ₗ Fin m} :
    a ∈ todo F I x t ↔
      (ofLex a).1 ∈ t.vars ∧ (ofLex a).2 ∈ I ∧ (ofLex a).2 ∉ t.clauses ∧
        Forces (F (ofLex a).2) x (ofLex a).1 := by
  constructor
  · intro h
    obtain ⟨⟨v, c⟩, hvc, rfl⟩ := mem_image.mp h
    obtain ⟨hp, hf⟩ := mem_filter.mp hvc
    obtain ⟨hv, hc⟩ := mem_product.mp hp
    exact ⟨hv, (mem_sdiff.mp hc).1, (mem_sdiff.mp hc).2, hf⟩
  · rintro ⟨hv, hc, hn, hf⟩
    exact mem_image.mpr ⟨ofLex a, mem_filter.mpr
      ⟨mem_product.mpr ⟨hv, mem_sdiff.mpr ⟨hc, hn⟩⟩, hf⟩, rfl⟩

theorem Accept.prefix_empty (h : Accept s b j g) : g.part ∅ = seed m g.root := by
  refine eq_tables rfl (by simp [part, seed]) rfl
    (fun _ ↦ by simp [part, seed]) (fun _ ↦ by simp [part, seed]) ?_
  intro v
  by_cases hv : v = g.root
  · subst v
    simp [part, seed, h.2.1]
  · simp [part, seed, hv]

theorem Accept.prefix_subset (h : Accept s b j g) (hc : C ⊆ g.clauses) :
    (g.part C).vars ⊆ g.vars := by
  intro v hv
  rcases mem_insert.mp hv with rfl | hmem
  · exact h.1
  obtain ⟨c, hd, rfl⟩ := mem_image.mp hmem
  exact (g.piece h).tree.child_mem c (hc hd)

theorem Accept.prefix_full (h : Accept s b j g) : g.part g.clauses = g := by
  have hv : (g.part g.clauses).vars = g.vars := by
    refine Subset.antisymm (h.prefix_subset (Subset.refl _)) ?_
    intro v hv
    by_cases he : v = g.root
    · exact mem_insert.mpr (.inl he)
    obtain ⟨c, ⟨hc, hchild⟩, _⟩ := (g.piece h).tree.incoming v hv he
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨c, hc, hchild⟩))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hoff, hl⟩ := h
  refine eq_tables rfl hv rfl ?_ ?_ ?_
  · intro c
    by_cases hc : c ∈ g.clauses
    · exact ite_eq_left hc
    · exact (ite_eq_right hc).trans (hoff c hc).1.symm
  · intro c
    by_cases hc : c ∈ g.clauses
    · exact ite_eq_left hc
    · exact (ite_eq_right hc).trans (hoff c hc).2.symm
  · intro v
    change (if v ∈ (g.part g.clauses).vars then g.level v else ⟨0, g.root.pos⟩) = g.level v
    rw [hv]
    split
    · rfl
    · next h => exact Fin.ext (hl v h).symm

private theorem complete_contains (h : Accept s b j g)
    (hn : ¬ (todo F I x (g.part C)).Nonempty) (v : Fin n) (hv : v ∈ g.vars) :
    v ∈ (g.part C).vars := by
  by_cases he : v = g.root
  · exact mem_insert.mpr (.inl he)
  obtain ⟨c, ⟨hc, hchild⟩, _⟩ := (g.piece h).tree.incoming v hv he
  have hp := complete_contains h hn (g.parent c) ((g.piece h).tree.parent_mem c hc)
  have hC : c ∈ C := by
    by_contra hm
    exact hn ⟨toLex (g.parent c, c), mem_todo.mpr
      ⟨hp, (g.piece h).tree.clauses_sub hc, hm, (g.piece h).tree.forces c hc⟩⟩
  exact mem_insert.mpr (.inr (mem_image.mpr ⟨c, hC, hchild⟩))
termination_by (g.level v).val
decreasing_by
  have hu : g.child c = v := hchild
  have hl : (g.level (g.child c)).val = (g.level (g.parent c)).val + 1 :=
    (g.piece h).tree.level_child c hc
  rw [hu] at hl
  omega

/-- If no further obligation is visible then the selected part of the
target tree is its entire support. -/
theorem Accept.close (h : Accept s b j g) (hc : C ⊆ g.clauses)
    (hn : ¬ (todo F I x (g.part C)).Nonempty) : g.part C = g := by
  have he : C = g.clauses := by
    refine Subset.antisymm hc ?_
    intro c hcg
    by_contra hm
    have hp := complete_contains h hn (g.parent c) ((g.piece h).tree.parent_mem c hcg)
    exact hn ⟨toLex (g.parent c, c), mem_todo.mpr
      ⟨hp, (g.piece h).tree.clauses_sub hcg, hm, (g.piece h).tree.forces c hcg⟩⟩
  rw [he, h.prefix_full]

/-- The child prescribed by the target is fresh, since it cannot have
a second incoming clause. -/
theorem Accept.fresh (h : Accept s b j g) (hc : C ⊆ g.clauses)
    {c : Fin m} (hj : c ∈ g.clauses) (hn : c ∉ C) :
    g.child c ∉ (g.part C).vars := by
  have hne : g.child c ≠ g.root := (g.piece h).child_ne hj
  intro hv
  rcases mem_insert.mp hv with he | hm
  · exact hne he
  obtain ⟨d, hd, hchild⟩ := mem_image.mp hm
  have hu := (g.piece h).tree.incoming (g.child c) ((g.piece h).tree.child_mem c hj) hne
  have he : d = c := hu.unique ⟨hc hd, hchild⟩ ⟨hj, rfl⟩
  exact hn (he ▸ hd)

theorem part_insert_vars (g : TreeCode n m) (C : Finset (Fin m)) (c : Fin m) :
    (g.part (insert c C)).vars = insert (g.child c) (g.part C).vars := by
  simp only [part, image_insert, insert_comm]

private theorem attach_part (h : Accept s b j g) {c : Fin m} (hj : c ∈ g.clauses)
    (hp : g.parent c ∈ (g.part C).vars) :
    (g.part C).attach (g.parent c) c (g.child c) = g.part (insert c C) := by
  refine eq_tables rfl (part_insert_vars _ _ _).symm rfl ?_ ?_ ?_
  · intro d
    by_cases hd : d = c <;> simp [attach, part, hd]
  · intro d
    by_cases hd : d = c <;> simp [attach, part, hd]
  · intro v
    have hlev : (g.part C).level (g.parent c) = g.level (g.parent c) := ite_eq_left hp
    have hl : (g.level (g.child c)).val = (g.level (g.parent c)).val + 1 :=
      (g.piece h).tree.level_child c hj
    have hlt : (g.level (g.parent c)).val + 1 < n := hl ▸ (g.level (g.child c)).isLt
    have hpart (B : Finset (Fin m)) : (g.part B).level v =
        if v ∈ (g.part B).vars then g.level v else ⟨0, g.root.pos⟩ := rfl
    rw [hpart (insert c C), part_insert_vars]
    simp only [attach, hlev, dite_eq_left hlt, hpart, mem_insert]
    by_cases hv : v = g.child c
    · subst v
      simp only [true_or, ↓reduceIte]
      exact Fin.ext hl.symm
    · simp [hv]

/-- One visible obligation determines the parent in the target code.
Its prescribed child occurs among the search branches and restores
the canonical restriction to the enlarged clause set. -/
theorem Accept.advance (h : Accept s b j g) (hc : C ⊆ g.clauses) {a : Fin n ×ₗ Fin m}
    (ha : a ∈ todo F I x (g.part C)) :
    let p := (ofLex a).1
    let c := (ofLex a).2
    insert c C ⊆ g.clauses ∧
      g.child c ∈ (F c).vars \ (g.part C).vars ∧
      (g.part C).attach p c (g.child c) = g.part (insert c C) ∧
      (g.part (insert c C)).vars.card = (g.part C).vars.card + 1 := by
  dsimp only
  obtain ⟨hp, hi, hn, hf⟩ := mem_todo.mp ha
  have hj := (g.piece h).complete _ (h.prefix_subset hc hp) _ hi hf
  have he : g.parent (ofLex a).2 = (ofLex a).1 :=
    singleton_injective (((g.piece h).tree.forces _ hj).symm.trans hf)
  have hu := h.fresh hc hj hn
  refine ⟨insert_subset hj hc, mem_sdiff.mpr ⟨(g.piece h).tree.incident _ hj, hu⟩, ?_, ?_⟩
  · rw [← he]
    exact attach_part h hj (he.symm ▸ hp)
  · rw [part_insert_vars, card_insert_of_notMem hu]

end TreeCode

end

end Papers.arxiv_2611_05981.LocalRepair
