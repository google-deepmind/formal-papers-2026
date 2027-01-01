/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.BlindCounts
public import Papers.arxiv_2612_40165.Equality.BlindColours
public import Papers.arxiv_2612_40165.EdgeBound.HigherDimensions

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Reading colour and face data from the projected labels

The bipartition is defined on the actual polytope vertices through
their label equivalence. Every edge flips one sign, and each incident
face direction contributes one term to the corresponding incidence sum.
-/

open Finset
attribute [local instance low] Classical.propDecidable
open PolytopeGeometry

noncomputable section

namespace Cubical.ConeSeven.ElementaryFive

open ElementaryData Bipartite

variable (D : Data 5) (P : ConvexPolytope 5)

/-- Every edge changes exactly one bit in the prescribed labelling. -/
def oneFlip (e : Label D ≃ VertexType P) : Prop :=
  ∀ x y, (polytopeGraph P).Adj (e x) (e y) →
    ∃ i, x.val i ≠ y.val i ∧ ∀ j, j ≠ i → x.val j = y.val j

/-- Pull the parity colouring back from the labels to the geometric graph. -/
def colouring (e : Label D ≃ VertexType P) (h : oneFlip D P e) :
    (polytopeGraph P).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v => parity (e.symm v).val) fun {v w} hvw => by
    apply parity_ne
    apply h
    simpa only [e.apply_symm_apply] using hvw

theorem colour_card (hd : 5 ≤ D.visible.card) (e : Label D ≃ VertexType P)
    (h : oneFlip D P e) (a : Bool) :
    Fintype.card {v : VertexType P // colouring D P e h v = a} +
      (if false = a then 1 else 0) + (if parity (excluded D ∅) = a then 1 else 0) = 32 := by
  let r : {v : VertexType P // colouring D P e h v = a} ≃
      {s : Label D // parity s.val = a} := e.symm.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr r]
  exact parity_total D hd a

/-- Absolute difference of the two colour-class sizes. -/
def imbalance (c : (polytopeGraph P).Coloring Bool) : ℕ :=
  Nat.dist (Fintype.card (Black c)) (Fintype.card (White c))

theorem four_imbalance (e : Label four ≃ VertexType P) (h : oneFlip four P e) :
    imbalance P (colouring four P e h) = 0 := by
  have h₀ := colour_card four P (by decide) e h false
  have h₁ := colour_card four P (by decide) e h true
  simp only [four_excluded_parity, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte] at h₀ h₁
  unfold imbalance Black White
  rw [show Fintype.card {v : VertexType P // colouring four P e h v = false} = 31 by omega,
    show Fintype.card {v : VertexType P // colouring four P e h v = true} = 31 by omega]
  rfl

theorem five_imbalance (e : Label five ≃ VertexType P) (h : oneFlip five P e) :
    imbalance P (colouring five P e h) = 2 := by
  have h₀ := colour_card five P (by decide) e h false
  have h₁ := colour_card five P (by decide) e h true
  simp only [five_excluded_parity, Bool.false_eq_true,
    ↓reduceIte] at h₀ h₁
  unfold imbalance Black White
  rw [show Fintype.card {v : VertexType P // colouring five P e h v = false} = 30 by omega,
    show Fintype.card {v : VertexType P // colouring five P e h v = true} = 32 by omega]
  rfl

/-- Counts of nonempty proper faces, in dimensions zero through four. -/
def faceVector (P : ConvexPolytope 5) (i : Fin 5) := faceNumber P i.val

theorem faceVector_eq (hd : 5 ≤ D.visible.card)
    (hi : ∀ k : ℕ, k < 5 → faceNumber P k * 2 ^ k =
      ∑ A ∈ (univ : Finset (Index 5)).powersetCard k,
        Fintype.card {v : Label D // Fixed D.visible v.val A}) :
    faceVector P = ![62, 180, 210, 120, 30] := by
  funext i
  have he := (hi _ i.isLt).trans (incidence_total D hd i i.isLt)
  fin_cases i <;> norm_num [faceVector, Nat.choose] at he ⊢ <;> omega

end Cubical.ConeSeven.ElementaryFive

end
end Papers.arxiv_2612_40165
