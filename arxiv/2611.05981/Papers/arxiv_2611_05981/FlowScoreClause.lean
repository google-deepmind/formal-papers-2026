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

public import Papers.arxiv_2611_05981.FlowScoreDiagram

/-!
# Signed clauses for every planting of an ordered tree
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset TreeFlow SoftField Reveal

namespace Diagram

variable {d t n m : ℕ} {S : Finset (Shape d)} (D : Diagram S t)
  (u : D.V ≃ Fin n) (x : Assignment n) (j : D.C)

theorem child_ne (i : Fin d) : u (D.child j i) ≠ u (D.parent j) := by
  intro hh
  have he := D.step j i
  rw [u.injective hh] at he
  omega

theorem child_inj : Function.Injective (u ∘ D.child j) :=
  u.injective.comp (D.distinct j)

/-- A clause on the parent and all children, with the prescribed truth pattern. -/
@[expose] def clause : Clause n where
  vars := insert (u (D.parent j)) (univ.image (u ∘ D.child j))
  sign i := if (if i = u (D.parent j) then (D.pattern j).val.1
    else decide (i ∈ (D.pattern j).val.2.image (u ∘ D.child j))) then x i else !(x i)

theorem mem_clause (v : D.V) :
    u v ∈ (D.clause u x j).vars ↔ v = D.parent j ∨ ∃ i, D.child j i = v := by
  simp [clause, Function.comp_def]

theorem parent_mem : u (D.parent j) ∈ (D.clause u x j).vars :=
  (D.mem_clause u x j _).mpr (.inl rfl)

theorem child_mem (i : Fin d) : u (D.child j i) ∈ (D.clause u x j).vars :=
  (D.mem_clause u x j _).mpr (.inr ⟨i, rfl⟩)

theorem card_clause : (D.clause u x j).vars.card = d + 1 := by
  have hh : u (D.parent j) ∉ univ.image (u ∘ D.child j) :=
    fun h ↦ by obtain ⟨i, _, hi⟩ := mem_image.mp h; exact D.child_ne u j i hi
  rw [clause]
  simp only [card_insert_of_notMem hh, card_image_of_injective _ (D.child_inj u j),
    card_univ, Fintype.card_fin]

theorem sat_parent : x (u (D.parent j)) = (D.clause u x j).sign (u (D.parent j)) ↔
    (D.pattern j).val.1 = true := by
  simp [clause]

theorem sat_child (i : Fin d) :
    x (u (D.child j i)) = (D.clause u x j).sign (u (D.child j i)) ↔
    i ∈ (D.pattern j).val.2 := by
  simp [clause, D.child_ne u j i, (D.distinct j).eq_iff]

theorem sat_clause (hs : Admissible S) : (sat (D.clause u x j) x).Nonempty := by
  have hh : 1 ≤ truths (D.pattern j).val := (mem_filter.mp (hs.sound (D.pattern j).property)).2
  by_cases hp : (D.pattern j).val.1 = true
  · exact ⟨_, mem_sat.mpr ⟨D.parent_mem u x j, (D.sat_parent u x j).mpr hp⟩⟩
  rw [truths, ite_eq_right hp, zero_add] at hh
  obtain ⟨i, hi⟩ := card_pos.mp hh
  exact ⟨_, mem_sat.mpr ⟨D.child_mem u x j i, (D.sat_child u x j i).mpr hi⟩⟩


/-- The positional numbering is a bijection onto the other clause variables. -/
@[expose] def labels : Labels (D.clause u x j) (u (D.parent j)) d := by
  let f (i : Fin d) : ↥((D.clause u x j).vars.erase (u (D.parent j))) :=
    ⟨u (D.child j i), mem_erase.mpr ⟨D.child_ne u j i, D.child_mem u x j i⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ h ↦ D.child_inj u j (congrArg Subtype.val h), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨v, rfl⟩ := u.surjective y
  obtain ⟨hne, hh⟩ := mem_erase.mp hy
  obtain ⟨i, hi⟩ := ((D.mem_clause u x j _).mp hh).resolve_left (mt (congrArg u) hne)
  exact ⟨i, Subtype.ext (congrArg u hi)⟩

theorem shape_clause :
    shape (D.clause u x j) x (u (D.parent j)) (D.labels u x j) = (D.pattern j).val := by
  apply Prod.ext
  · simp [shape, D.sat_parent u x j]
  · ext i
    exact (mem_filter.trans (and_iff_right (mem_univ i))).trans (D.sat_child u x j i)

end Diagram

end

end

end Papers.arxiv_2611_05981.FlowScore
