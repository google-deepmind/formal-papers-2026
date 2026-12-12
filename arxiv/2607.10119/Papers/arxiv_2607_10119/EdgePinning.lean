module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.ChordalPinning

/-!
# Two-vertex pinning

A common two-endpoint carrier for pinned cycles, paths obtained by deleting an edge,
and the coloring fibers of outerplanar ears.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph

variable {V C : Type*}

/-- A proper coloring with prescribed colors at the two specified vertices. -/
abbrev EdgePinnedColoring (G : SimpleGraph V) (u v : V) (ξ ζ : C) :=
  {σ : G.Coloring C // σ u = ξ ∧ σ v = ζ}

/-- The proper coloring of a two-vertex attachment given distinct colors. -/
noncomputable def edgePinColoring {G : SimpleGraph V} (u v : V) (ξ ζ : C) (hξζ : ξ ≠ ζ) :
    (G.induce ({u, v} : Set V)).Coloring C := by
  classical
  refine Coloring.mk (fun w ↦ if w.val = u then ξ else ζ) ?_
  intro x y hadj
  have hx := Set.mem_insert_iff.mp x.property
  have hy := Set.mem_insert_iff.mp y.property
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact False.elim (hadj.ne (Subtype.ext (hx.trans hy.symm)))
  · have hne : y.val ≠ u := fun hyu ↦ hadj.ne (Subtype.ext (hx.trans hyu.symm))
    simpa only [ite_eq_left hx, ite_eq_right hne] using hξζ
  · have hne : x.val ≠ u := fun hxu ↦ hadj.ne (Subtype.ext (hxu.trans hy.symm))
    simpa only [ite_eq_left hy, ite_eq_right hne] using hξζ.symm
  · exact False.elim (hadj.ne (Subtype.ext (hx.trans hy.symm)))

/-- The first prescribed vertex has its first specified color. -/
theorem edgePinColoring_left {G : SimpleGraph V} (u v : V) (ξ ζ : C) (hξζ : ξ ≠ ζ) :
    (edgePinColoring (G := G) u v ξ ζ hξζ) ⟨u, Set.mem_insert u _⟩ = ξ := by
  unfold edgePinColoring
  exact ite_eq_left rfl

/-- A distinct second prescribed vertex has its second specified color. -/
theorem edgePinColoring_right {G : SimpleGraph V} (u v : V) (huv : u ≠ v)
    (ξ ζ : C) (hξζ : ξ ≠ ζ) :
    (edgePinColoring (G := G) u v ξ ζ hξζ) ⟨v, Set.mem_insert_of_mem u rfl⟩ = ζ := by
  unfold edgePinColoring
  exact ite_eq_right huv.symm

/-- The two pointwise pins agree with prescribing a coloring of their induced subgraph. -/
def edgePinnedColoringEquiv {G : SimpleGraph V} (u v : V) (huv : u ≠ v)
    (ξ ζ : C) (hξζ : ξ ≠ ζ) :
    EdgePinnedColoring G u v ξ ζ ≃
      PinnedColoring {u, v} (edgePinColoring (G := G) u v ξ ζ hξζ) where
  toFun σ := ⟨σ.val, fun w ↦ by
    rcases Set.mem_insert_iff.mp w.property with h | h
    · have hw : w = ⟨u, Set.mem_insert u _⟩ := Subtype.ext h
      rw [hw, edgePinColoring_left]
      exact σ.property.1
    · have hw : w = ⟨v, Set.mem_insert_of_mem u rfl⟩ := Subtype.ext h
      rw [hw, edgePinColoring_right u v huv]
      exact σ.property.2⟩
  invFun σ := ⟨σ.val, (σ.property ⟨u, Set.mem_insert u _⟩).trans
    (edgePinColoring_left u v ξ ζ hξζ), (σ.property ⟨v, Set.mem_insert_of_mem u rfl⟩).trans
    (edgePinColoring_right u v huv ξ ζ hξζ)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem edgePinnedColoringEquiv_val {G : SimpleGraph V} (u v : V) (huv : u ≠ v)
    (ξ ζ : C) (hξζ : ξ ≠ ζ) (σ : EdgePinnedColoring G u v ξ ζ) :
    (edgePinnedColoringEquiv u v huv ξ ζ hξζ σ).val = σ.val := by
  unfold edgePinnedColoringEquiv
  rfl

end

end Papers.arxiv_2607_10119
