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

public import Papers.arxiv_2611_05981.LooseAppend
public import Papers.arxiv_2611_05981.AuxiliaryCore

/-!
# Satisfaction at every prefix of a completed flip list
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

open BooleanFunction AuxiliaryCore

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {w a b : List (Fin n)}

theorem edge_valid {C : Clause n} (e : Edge C x (a ++ b) p u) :
    (sat C (flipSet x a.toFinset)).Nonempty := by
  by_contra h
  have he := (violation_iff.mp h).trans e.forces
  have hp : p ∈ a := List.mem_toFinset.mp (mem_inter.mp
    (show p ∈ C.vars ∩ a.toFinset from he.symm ▸ mem_singleton_self _)).2
  have hu : u ∈ a := (List.mem_append.mp e.child).resolve_right
    fun hb ↦ (List.pairwise_append.mp e.order).2.2 p hp u hb rfl rfl
  have hc : u ∈ C.vars ∩ a.toFinset :=
    mem_inter.mpr ⟨e.incident, List.mem_toFinset.mpr hu⟩
  rw [he] at hc
  exact e.ne (mem_singleton.mp hc)

theorem Script.valid (s : Script F x w I) (ha : total F w.toFinset < w.toFinset.card)
    (hf : forcing F x w.toFinset ⊆ I) (hx : Satisfies F univ x) (he : w = a ++ b) :
    Satisfies F univ (flipSet x a.toFinset) := by
  intro i hi
  by_cases h : i ∈ I
  · obtain ⟨p, u, e⟩ := s.edge i h
    subst w
    exact edge_valid e
  · by_contra hn
    have hv := violation_iff.mp hn
    have hs : a.toFinset ⊆ w.toFinset := by rw [he, List.toFinset_append]; exact subset_union_left
    have ht : sat (F i) x ⊆ (F i).vars ∩ w.toFinset := by
      rw [← hv]
      exact inter_subset_inter_left hs
    have hc := (card_le_card ht).trans (s.outside ha h)
    have hp := card_pos.mpr (hx i hi)
    obtain ⟨v, hv'⟩ := card_eq_one.mp (Nat.le_antisymm hc hp)
    have hu := ht (show v ∈ sat (F i) x from hv'.symm ▸ mem_singleton_self _)
    exact h (hf (mem_forcing.mpr ⟨v, (mem_inter.mp hu).2, hv'⟩))

theorem prefix_path (hx : ∀ a b : List (Fin n), w = a ++ b →
    Satisfies F univ (flipSet x a.toFinset)) (hd : w.Nodup) (he : w = a ++ b) :
    SatisfyingPath F univ (flipSet x a.toFinset) (flipSet x w.toFinset) b := by
  induction b generalizing a with
  | nil =>
    rw [List.append_nil] at he
    subst a
    exact .nil (hx w [] (by simp))
  | cons u b ih =>
    have hu : u ∉ a := by
      intro ha
      have hg := List.nodup_append.mp (he ▸ hd : (a ++ u :: b).Nodup)
      exact hg.2.2 u ha u List.mem_cons_self rfl
    have hf : flipCoord u (flipSet x a.toFinset) = flipSet x (a ++ [u]).toFinset := by
      funext v
      by_cases hv : v = u
      · subst v
        simp [flipSet, hu]
      · simp [flipCoord_of_ne _ hv, flipSet, hv]
    refine .cons u (hx _ _ he) ?_
    rw [hf]
    exact ih (by simpa only [List.append_assoc, List.singleton_append] using he)

theorem Script.path (s : Script F x w I) (ha : total F w.toFinset < w.toFinset.card)
    (hf : forcing F x w.toFinset ⊆ I) (hx : Satisfies F univ x) (hv : v ∈ w) :
    ∃ y, SatisfyingPath F univ x y w ∧ y v ≠ x v := by
  refine ⟨flipSet x w.toFinset, ?_, by simp [flipSet, hv]⟩
  have he := prefix_path (a := []) (b := w) (fun _ _ h ↦ s.valid ha hf hx h) s.nodup rfl
  have ht : flipSet x ∅ = x := by funext i; simp [flipSet]
  simpa only [List.toFinset_nil, ht] using he

end

end

end Papers.arxiv_2611_05981.Looseness
