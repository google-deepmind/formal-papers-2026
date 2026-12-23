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

public import Papers.arxiv_2611_05981.ExcessBound

/-!
# Counting tree edges that reach outside a set of old variables
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}

theorem no_root (hi : i ∈ T.clauses) : T.child i ≠ T.root := by
  intro he
  have h := T.level_child i hi
  rw [he, T.level_root] at h
  omega

theorem parent_var (hi : i ∈ T.clauses) : T.parent i ∈ (F i).vars := by
  exact (mem_sat.mp (show T.parent i ∈ sat (F i) x from
    (T.forces i hi).symm ▸ mem_singleton_self _)).1

theorem different (hi : i ∈ T.clauses) : T.child i ≠ T.parent i := by
  intro he
  have h := T.level_child i hi
  rw [he] at h
  omega

theorem child_inj (T : ForcingTree F univ x) : Set.InjOn T.child ↑T.clauses := by
  intro i hi j hj he
  exact (T.incoming _ (T.child_mem i hi) (no_root hi)).unique ⟨hi, rfl⟩ ⟨hj, he.symm⟩

theorem children (T : ForcingTree F univ x) (S : Finset (Fin n)) :
    (T.clauses.filter fun i ↦ T.child i ∉ S).image T.child = (T.vars \ S).erase T.root := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨no_root hi, mem_sdiff.mpr ⟨T.child_mem i hi, hn⟩⟩
  · intro hv
    obtain ⟨hne, h⟩ := mem_erase.mp hv
    obtain ⟨hv, hn⟩ := mem_sdiff.mp h
    obtain ⟨i, ⟨hi, rfl⟩, _⟩ := T.incoming v hv hne
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hn⟩, rfl⟩

theorem count_children (h : T.root ∉ S) :
    #{i ∈ T.clauses | T.child i ∉ S} + 1 = (T.vars \ S).card := by
  rw [← card_image_of_injOn ((child_inj T).mono (filter_subset _ _)), children,
    card_erase_add_one (mem_sdiff.mpr ⟨T.root_mem, h⟩)]

theorem tree_size (T : ForcingTree F univ x) : T.clauses.card + 1 = T.vars.card := by
  simpa using count_children (T := T) (S := ∅) (notMem_empty _)

/-- Tree clauses with at least one new endpoint. -/
@[expose] def live (T : ForcingTree F univ x) (S : Finset (Fin n)) :=
  T.clauses.filter fun i ↦ T.child i ∉ S ∨ T.parent i ∉ S

theorem live_sub (T : ForcingTree F univ x) (S : Finset (Fin n)) :
    (T.clauses.filter fun i ↦ T.child i ∉ S) ⊆ live T S := by
  intro i hi
  obtain ⟨hi, hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, Or.inl hn⟩

theorem live_lower (h : T.root ∉ S) : (T.vars \ S).card ≤ (live T S).card + 1 := by
  rw [← count_children h]
  exact Nat.add_le_add_right (card_le_card (live_sub T S)) _

theorem live_overlap (h : T.root ∉ S) (hs : ¬Disjoint T.vars S) :
    (T.vars \ S).card ≤ (live T S).card := by
  have hn : (T.vars ∩ S).Nonempty := not_disjoint_iff_nonempty_inter.mp hs
  obtain ⟨v, hv, hmin⟩ := (T.vars ∩ S).exists_min_image T.level hn
  obtain ⟨hv, hv'⟩ := mem_inter.mp hv
  obtain ⟨i, ⟨hi, rfl⟩, _⟩ := T.incoming v hv (fun e ↦ h (e ▸ hv'))
  have hp : T.parent i ∉ S := by
    intro hu
    have hl := hmin _ (mem_inter.mpr ⟨T.parent_mem i hi, hu⟩)
    rw [T.level_child i hi] at hl
    omega
  rw [← count_children h]
  refine card_lt_card ⟨live_sub T S, ?_⟩
  intro hd
  exact (mem_filter.mp (hd (mem_filter.mpr ⟨hi, Or.inr hp⟩))).2 hv'

end

end

end Papers.arxiv_2611_05981.Looseness
