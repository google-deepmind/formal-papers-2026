module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Colorwise pinning and induced subgraphs

Revealing the classes of the colors outside a palette leaves an ordinary proper
coloring on the induced subgraph of the unrevealed vertices.
-/

namespace Papers.arxiv_2607_10119

public section

variable {V C : Type*} {G : SimpleGraph V} [DecidableEq C]

/-- The result of disclosing the color classes whose colors are outside `S`.
An unrevealed vertex is recorded as `none`. -/
@[expose] def revealOutside (S : Finset C) (σ : G.Coloring C) (v : V) : Option C :=
  if σ v ∈ S then none else some (σ v)

/-- The vertices not assigned a color by the pinning outside `S`. -/
@[expose] def unpinnedVertices (S : Finset C) (σ : G.Coloring C) : Set V :=
  {v | σ v ∈ S}

private theorem mem_palette_of_reveal_eq {S : Finset C} {σ τ : G.Coloring C}
    (h : revealOutside S τ = revealOutside S σ) (v : V) :
    τ v ∈ S ↔ σ v ∈ S := by
  have hv := congrFun h v
  by_cases hσ : σ v ∈ S <;> by_cases hτ : τ v ∈ S <;>
    simp_all [revealOutside]

/-- A revealed vertex has the same color in every coloring in the reveal fiber. -/
theorem eq_of_not_mem_palette_of_reveal_eq {S : Finset C} {σ τ : G.Coloring C}
    (h : revealOutside S τ = revealOutside S σ) {v : V} (hv : σ v ∉ S) :
    τ v = σ v := by
  have ht : τ v ∉ S := fun ht ↦ hv ((mem_palette_of_reveal_eq h v).mp ht)
  simpa [revealOutside, hv, ht] using congrFun h v

private def extendPinnedColoring (S : Finset C) (σ : G.Coloring C)
    (τ : (G.induce (unpinnedVertices S σ)).Coloring S) : G.Coloring C :=
  SimpleGraph.Coloring.mk
    (fun v ↦ if hv : σ v ∈ S then (τ ⟨v, hv⟩ : C) else σ v) (by
      intro v w hadj
      by_cases hv : σ v ∈ S <;> by_cases hw : σ w ∈ S
      · rw [dite_eq_left hv, dite_eq_left hw]
        intro heq
        exact τ.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hadj (Subtype.ext heq)
      · rw [dite_eq_left hv, dite_eq_right hw]
        intro heq
        exact hw (heq ▸ (τ ⟨v, hv⟩).property)
      · rw [dite_eq_right hv, dite_eq_left hw]
        intro heq
        exact hv (heq.symm ▸ (τ ⟨w, hw⟩).property)
      · rw [dite_eq_right hv, dite_eq_right hw]
        exact σ.valid hadj)

/-- A coloring extending a fixed reveal is equivalent to a coloring of the
induced graph on the unpinned vertices, using only the remaining colors. -/
def pinnedColoringEquiv (S : Finset C) (σ : G.Coloring C) :
    {τ : G.Coloring C // revealOutside S τ = revealOutside S σ} ≃
      (G.induce (unpinnedVertices S σ)).Coloring S where
  toFun τ :=
    SimpleGraph.Coloring.mk
      (fun v ↦ ⟨τ.val v, (mem_palette_of_reveal_eq τ.property v).mpr v.property⟩)
      (fun hadj heq ↦ τ.val.valid hadj (congrArg Subtype.val heq))
  invFun τ := ⟨extendPinnedColoring S σ τ, by
    funext v
    by_cases hv : σ v ∈ S
    · have hτ : (τ ⟨v, hv⟩ : C) ∈ S := (τ ⟨v, hv⟩).property
      simp [revealOutside, extendPinnedColoring, SimpleGraph.Coloring.mk, hv, hτ]
    · simp [revealOutside, extendPinnedColoring, SimpleGraph.Coloring.mk, hv]⟩
  left_inv τ := by
    apply Subtype.ext
    apply RelHom.ext
    intro v
    by_cases hv : σ v ∈ S
    · simp [extendPinnedColoring, SimpleGraph.Coloring.mk, hv]
    · simpa [extendPinnedColoring, SimpleGraph.Coloring.mk, hv] using
        (eq_of_not_mem_palette_of_reveal_eq τ.property hv).symm
  right_inv τ := by
    apply RelHom.ext
    intro v
    apply Subtype.ext
    have hv : σ v ∈ S := v.property
    simp [extendPinnedColoring, SimpleGraph.Coloring.mk, hv]

/-- On the surviving vertices, the equivalence preserves the original color. -/
theorem pinnedColoringEquiv_apply (S : Finset C) (σ : G.Coloring C)
    (τ : {τ : G.Coloring C // revealOutside S τ = revealOutside S σ})
    (v : unpinnedVertices S σ) :
    ((pinnedColoringEquiv S σ τ) v).val = τ.val v.val := by
  rw [pinnedColoringEquiv]
  rfl

/-- Revealing more colors determines the reveal of any smaller collection of colors. -/
theorem revealOutside_refines {S T : Finset C} (hTS : T ⊆ S) {σ τ : G.Coloring C}
    (h : revealOutside T τ = revealOutside T σ) :
    revealOutside S τ = revealOutside S σ := by
  funext v
  by_cases hv : σ v ∈ T
  · have ht : τ v ∈ T := (mem_palette_of_reveal_eq h v).mpr hv
    simp [revealOutside, hTS hv, hTS ht]
  · simp [revealOutside, eq_of_not_mem_palette_of_reveal_eq h hv]

/-- The next reveal within a pinned fiber is exactly the given color class
of the proper coloring of the induced graph. -/
theorem revealOutside_erase_eq_iff (S : Finset C) (σ : G.Coloring C) (c : S)
    (x y : {τ : G.Coloring C // revealOutside S τ = revealOutside S σ}) :
    revealOutside (S.erase c.val) x.val = revealOutside (S.erase c.val) y.val ↔
      (pinnedColoringEquiv S σ x).colorClass c = (pinnedColoringEquiv S σ y).colorClass c := by
  have hLocal (z : {τ : G.Coloring C // revealOutside S τ = revealOutside S σ})
      {v : V} (hv : σ v ∈ S) :
      revealOutside (S.erase c.val) z.val v =
        if z.val v = c.val then some c.val else none := by
    have hz : z.val v ∈ S := (mem_palette_of_reveal_eq z.property v).mpr hv
    by_cases heq : z.val v = c.val <;> simp [revealOutside, Finset.mem_erase, hz, heq]
  have hColor (z : {τ : G.Coloring C // revealOutside S τ = revealOutside S σ})
      (v : unpinnedVertices S σ) :
      v ∈ (pinnedColoringEquiv S σ z).colorClass c ↔ z.val v = c.val :=
    Subtype.ext_iff
  constructor
  · intro h
    ext v
    have hv : σ v ∈ S := v.property
    have heq := congrFun h v
    rw [hLocal x hv, hLocal y hv] at heq
    rw [hColor x v, hColor y v]
    by_cases hx : x.val v = c.val <;> by_cases hy : y.val v = c.val <;> simp_all
  · intro h
    funext v
    by_cases hv : σ v ∈ S
    · let v' : unpinnedVertices S σ := ⟨v, hv⟩
      have hmem := Set.ext_iff.mp h v'
      rw [hColor x v', hColor y v'] at hmem
      change x.val v = c.val ↔ y.val v = c.val at hmem
      simp only [hLocal x hv, hLocal y hv, hmem]
    · have hx : x.val v = σ v := eq_of_not_mem_palette_of_reveal_eq x.property hv
      have hy : y.val v = σ v := eq_of_not_mem_palette_of_reveal_eq y.property hv
      simp [revealOutside, hx, hy]

end

end Papers.arxiv_2607_10119
