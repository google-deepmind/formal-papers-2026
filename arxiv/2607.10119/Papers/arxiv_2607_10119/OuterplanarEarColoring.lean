module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.EdgePinning
public import Papers.arxiv_2607_10119.OuterplanarStructure

/-!
# Proper colorings across an outerplanar ear

Fixing the coloring of the retained graph pins just the two endpoints of the
ear's closing edge on the cycle.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph

variable {V C : Type*} {G : SimpleGraph V}

namespace OuterplanarCycleEar

/-- The vertices retained when the interior of an ear is removed. -/
abbrev retained (e : OuterplanarCycleEar G) : Set V := e.interiorᶜ

theorem left_retained (e : OuterplanarCycleEar G) : e.embed 0 ∈ e.retained := by
  rintro ⟨i, h0, -, h⟩
  exact h0 (e.embed.injective h)

theorem right_retained (e : OuterplanarCycleEar G) :
    e.embed (Fin.last (e.lengthOffset + 2)) ∈ e.retained := by
  rintro ⟨i, -, hl, h⟩
  exact hl (e.embed.injective h)

/-- The left endpoint of the closing edge, viewed in the retained graph. -/
@[expose] def retainedLeft (e : OuterplanarCycleEar G) : e.retained :=
  ⟨e.embed 0, e.left_retained⟩

/-- The right endpoint of the closing edge, viewed in the retained graph. -/
@[expose] def retainedRight (e : OuterplanarCycleEar G) : e.retained :=
  ⟨e.embed (Fin.last (e.lengthOffset + 2)), e.right_retained⟩

theorem retained_boundary_adj (e : OuterplanarCycleEar G) :
    (G.induce e.retained).Adj e.retainedLeft e.retainedRight := by
  change G.Adj (e.embed 0) (e.embed (Fin.last (e.lengthOffset + 2)))
  apply e.embed.map_rel_iff.mpr
  rw [cycleGraph_adj']
  left
  rw [Fin.val_sub]
  simp only [Fin.val_zero, Fin.val_last, Nat.add_zero]
  rw [show e.lengthOffset + 3 - (e.lengthOffset + 2) = 1 by omega]
  exact Nat.mod_eq_of_lt (by omega)

/-- Restrict a coloring to the vertices outside the ear interior. -/
def restrictColoring (e : OuterplanarCycleEar G) (σ : G.Coloring C) :
    (G.induce e.retained).Coloring C :=
  Coloring.mk (fun v ↦ σ v.val) (fun hadj ↦ σ.valid hadj)

theorem restrictColoring_apply (e : OuterplanarCycleEar G) (σ : G.Coloring C) (v : e.retained) :
    e.restrictColoring σ v = σ v.val := by
  unfold restrictColoring
  rfl

private def onCycle (e : OuterplanarCycleEar G) (σ : G.Coloring C) :
    (cycleGraph (e.lengthOffset + 3)).Coloring C :=
  Coloring.mk (fun i ↦ σ (e.embed i)) (fun hadj ↦ σ.valid (e.embed.map_rel_iff.mpr hadj))

private noncomputable def mergeColors (e : OuterplanarCycleEar G)
    (τ : (G.induce e.retained).Coloring C)
    (σ : EdgePinnedColoring (cycleGraph (e.lengthOffset + 3)) 0
      (Fin.last (e.lengthOffset + 2)) (τ e.retainedLeft) (τ e.retainedRight))
    (v : V) : C := by
  classical
  exact if hv : v ∈ e.interior then σ.val (Classical.choose hv) else τ ⟨v, hv⟩

private theorem mergeColors_retained (e : OuterplanarCycleEar G)
    (τ : (G.induce e.retained).Coloring C)
    (σ : EdgePinnedColoring (cycleGraph (e.lengthOffset + 3)) 0
      (Fin.last (e.lengthOffset + 2)) (τ e.retainedLeft) (τ e.retainedRight)) (v : e.retained) :
    e.mergeColors τ σ v.val = τ v := by
  unfold mergeColors
  exact dite_eq_right v.property

private theorem mergeColors_cycle (e : OuterplanarCycleEar G)
    (τ : (G.induce e.retained).Coloring C)
    (σ : EdgePinnedColoring (cycleGraph (e.lengthOffset + 3)) 0
      (Fin.last (e.lengthOffset + 2)) (τ e.retainedLeft) (τ e.retainedRight))
    (i : Fin (e.lengthOffset + 3)) :
    e.mergeColors τ σ (e.embed i) = σ.val i := by
  classical
  by_cases h0 : i = 0
  · subst i
    exact (e.mergeColors_retained τ σ e.retainedLeft).trans σ.property.1.symm
  by_cases hl : i = Fin.last (e.lengthOffset + 2)
  · subst i
    exact (e.mergeColors_retained τ σ e.retainedRight).trans σ.property.2.symm
  have hi : e.embed i ∈ e.interior := ⟨i, h0, hl, rfl⟩
  unfold mergeColors
  rw [dite_eq_left hi]
  have he := (Classical.choose_spec hi).2.2
  rw [e.embed.injective he]

private noncomputable def mergeColoring (e : OuterplanarCycleEar G)
    (τ : (G.induce e.retained).Coloring C)
    (σ : EdgePinnedColoring (cycleGraph (e.lengthOffset + 3)) 0
      (Fin.last (e.lengthOffset + 2)) (τ e.retainedLeft) (τ e.retainedRight)) :
    G.Coloring C := by
  classical
  refine Coloring.mk (e.mergeColors τ σ) ?_
  have hInside {v w : V} (hv : v ∈ e.interior) (hvw : G.Adj v w) :
      e.mergeColors τ σ v ≠ e.mergeColors τ σ w := by
    obtain ⟨i,h0,hl,rfl⟩ := hv
    obtain ⟨j,rfl⟩ := e.neighbors_mem h0 hl hvw
    rw [e.mergeColors_cycle, e.mergeColors_cycle]
    exact σ.val.valid (e.embed.map_rel_iff.mp hvw)
  intro v w hvw
  by_cases hv : v ∈ e.interior
  · exact hInside hv hvw
  by_cases hw : w ∈ e.interior
  · exact (hInside hw hvw.symm).symm
  rw [e.mergeColors_retained τ σ ⟨v,hv⟩, e.mergeColors_retained τ σ ⟨w,hw⟩]
  exact τ.valid hvw

/-- The fiber of a retained coloring is exactly the proper colorings of the
cycle with its two attachment vertices pinned. -/
noncomputable def coloringFiberEquiv (e : OuterplanarCycleEar G)
    (τ : (G.induce e.retained).Coloring C) :
    {σ : G.Coloring C // e.restrictColoring σ = τ} ≃
      EdgePinnedColoring (cycleGraph (e.lengthOffset + 3)) 0
        (Fin.last (e.lengthOffset + 2)) (τ e.retainedLeft) (τ e.retainedRight) where
  toFun σ := ⟨e.onCycle σ.val, by
    constructor
    · change σ.val (e.embed 0) = τ e.retainedLeft
      have h := congrArg (fun x ↦ x e.retainedLeft) σ.property
      rw [e.restrictColoring_apply] at h
      exact h
    · change σ.val (e.embed (Fin.last (e.lengthOffset + 2))) = τ e.retainedRight
      have h := congrArg (fun x ↦ x e.retainedRight) σ.property
      rw [e.restrictColoring_apply] at h
      exact h⟩
  invFun σ := ⟨e.mergeColoring τ σ, by
    apply RelHom.ext
    intro v
    rw [e.restrictColoring_apply]
    change e.mergeColors τ σ v.val = τ v
    exact e.mergeColors_retained τ σ v⟩
  left_inv σ := by
    apply Subtype.ext
    apply RelHom.ext
    intro v
    change e.mergeColors τ ⟨e.onCycle σ.val, _⟩ v = σ.val v
    by_cases hv : v ∈ e.interior
    · obtain ⟨i, -, -, rfl⟩ := hv
      rw [e.mergeColors_cycle]
      rfl
    · rw [e.mergeColors_retained τ _ ⟨v,hv⟩]
      have h := congrArg (fun x ↦ x ⟨v,hv⟩) σ.property
      rw [e.restrictColoring_apply] at h
      exact h.symm
  right_inv σ := by
    apply Subtype.ext
    apply RelHom.ext
    intro i
    change e.mergeColors τ σ (e.embed i) = σ.val i
    exact e.mergeColors_cycle τ σ i

theorem coloringFiberEquiv_apply (e : OuterplanarCycleEar G)
    (τ : (G.induce e.retained).Coloring C)
    (σ : {σ : G.Coloring C // e.restrictColoring σ = τ}) (i : Fin (e.lengthOffset + 3)) :
    (e.coloringFiberEquiv τ σ).val i = σ.val (e.embed i) := by
  unfold coloringFiberEquiv onCycle
  rfl

end OuterplanarCycleEar

end

end Papers.arxiv_2607_10119
