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

public import Papers.arxiv_2611_05981.ForcingTree

/-!
# Shortest satisfying paths in a forest

If every disagreement were forced, the forcing clauses would be distinct.
Each would contain a second disagreement because the target satisfies it.
These incidences give at least as many edges as vertices in a nonempty
subgraph of the forest.
-/

namespace Papers.arxiv_2611_05981

public section

open SimpleGraph BooleanFunction

/-- In a forest with all diagonal incidences, some right vertex has
no second left neighbor. -/
private theorem forest_diagonal {D : Type} [Finite D] [Nonempty D]
    {G : SimpleGraph (D ⊕ D)} (ha : G.IsAcyclic) (hd : ∀ v, G.Adj (.inl v) (.inr v)) :
    ∃ v, ∀ u, G.Adj (.inl u) (.inr v) → u = v := by
  by_contra! h
  choose f hf hne using h
  let e : D ⊕ D → G.edgeSet
    | .inl v => ⟨s(.inl v, .inr v), hd v⟩
    | .inr v => ⟨s(.inl (f v), .inr v), hf v⟩
  have hinj : Function.Injective e := by
    intro a b he
    have he' := congrArg Subtype.val he
    cases a <;> cases b <;>
      simp only [e, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self,
        or_false] at he' ⊢
    · exact he'
    · obtain ⟨h, rfl⟩ := he'
      exact hne _ h.symm
    · obtain ⟨h, rfl⟩ := he'
      exact hne _ h
    · exact he'.2
  have hcard := Nat.card_le_card_of_injective e hinj
  rw [Nat.card_coe_set_eq] at hcard
  exact (Nat.not_succ_le_self _) (ha.ncard_edgeSet_add_one_le_card.trans hcard)

variable {n m : ℕ} {F : Formula n m} {I : Finset (Fin m)} {U : Finset (Fin n)}
  {x y : Assignment n}

private theorem forest_step (ha : (restrictedFactorGraph F I U).leviGraph.IsAcyclic)
    (hx : Satisfies F I x) (hy : Satisfies F I y) (hu : ∀ i, x i ≠ y i → i ∈ U)
    (hne : x ≠ y) : ∃ i, x i ≠ y i ∧ Satisfies F I (flipCoord i x) := by
  let D := {i // x i ≠ y i}
  have : Nonempty D := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨⟨i, hi⟩⟩
  by_contra! h
  have forced (i : D) : ∃ j ∈ I, Forces (F j) x i.val := by
    have hi := h i.val i.property
    rw [satisfies_flip_iff hx] at hi
    push Not at hi
    exact hi
  choose c hc hf using forced
  have hinj : Function.Injective c := by
    intro i j he
    have hi := hf i
    rw [he] at hi
    exact Subtype.ext (Finset.singleton_inj.mp (Eq.trans (Eq.symm hi) (hf j)))
  let g : D ⊕ D → Fin n ⊕ Fin m := Sum.map Subtype.val c
  let G := (restrictedFactorGraph F I U).leviGraph.comap g
  have hG : G.IsAcyclic := IsAcyclic.comap (Hom.comap g _)
    (Subtype.val_injective.sumMap hinj) ha
  have hadj (i j : D) (hij : i.val ∈ (F (c j)).vars) : G.Adj (.inl i) (.inr j) :=
    restrictedFactorGraph_adj.mpr ⟨hc j, hij, hu _ i.property⟩
  have hd (i : D) : G.Adj (.inl i) (.inr i) := by
    apply hadj
    have hi : i.val ∈ sat (F (c i)) x := by
      rw [show sat (F (c i)) x = {i.val} from hf i]
      exact Finset.mem_singleton_self _
    exact (mem_sat.mp hi).1
  obtain ⟨i, hi⟩ := forest_diagonal hG hd
  obtain ⟨w, hw, hwi, hxy⟩ := (hf i).other_change (hy _ (hc i)) i.property
  exact hwi (congrArg Subtype.val (hi ⟨w, hxy⟩ (hadj _ _ hw)))

/-- Any two satisfying assignments disagreeing only on a forest are joined
by a shortest satisfying path, flipping only coordinates on which they differ. -/
theorem forest_route {x y : Assignment n} (ha : (restrictedFactorGraph F I U).leviGraph.IsAcyclic)
    (hx : Satisfies F I x) (hy : Satisfies F I y) (hu : ∀ i, x i ≠ y i → i ∈ U) :
    ∃ w, SatisfyingPath F I x y w ∧ w.length = hammingDist x y ∧ ∀ i ∈ w, x i ≠ y i := by
  by_cases he : x = y
  · subst y
    exact ⟨[], .nil hx, by simp, by simp⟩
  obtain ⟨i, hi, hflip⟩ := forest_step ha hx hy hu he
  have hsub (j : Fin n) (hj : flipCoord i x j ≠ y j) : x j ≠ y j := by
    by_cases hji : j = i
    · exact hji.symm ▸ hi
    · rwa [flipCoord_of_ne x hji] at hj
  obtain ⟨w, hw, hl, hd⟩ := forest_route ha hflip hy (fun j hj ↦ hu j (hsub j hj))
  refine ⟨i :: w, .cons i hx hw, ?_, ?_⟩
  · rw [List.length_cons, hl, hammingDist_flip_of_ne hi]
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact hsub j (hd j hj)
termination_by hammingDist x y
decreasing_by exact Nat.lt_of_succ_le (hammingDist_flip_of_ne hi).le

end

end Papers.arxiv_2611_05981
