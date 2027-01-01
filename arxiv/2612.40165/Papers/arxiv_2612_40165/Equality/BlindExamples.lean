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

public import Papers.arxiv_2612_40165.Equality.BlindVerification
public import Papers.arxiv_2612_40165.ConeSeven.ElementaryModel

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The two geometric examples after Corollary 3.3

Both are convex cubical five-polytopes. Their common face vector does
not determine their colour imbalance. In the normalization of (3.4)
the resulting lower bounds are 170 and 174 edges respectively.
-/

open Finset
attribute [local instance low] Classical.propDecidable
open PolytopeGeometry

noncomputable section

namespace Cubical.ConeSeven.ElementaryFive

open ElementaryData

/-- The colouring induced by the parity of the six signs. -/
def naturalColour (D : Data 5) : (polytopeGraph (config D).poly).Coloring Bool :=
  colouring D (config D).poly (config D).equiv (adjacent D (by decide))

theorem common_vector (D : Data 5) (hd : 5 ≤ D.visible.card) :
    faceVector (config D).poly = ![62, 180, 210, 120, 30] :=
  faceVector_eq D _ hd (incidence D (by decide))

/-- The right side in (3.4) is `b`, written without division or subtraction. -/
def boundIs (P : ConvexPolytope 5) (c : (polytopeGraph P).Coloring Bool) (b : ℕ) : Prop :=
  (P.dim + 1) * P.vertices.card + (P.dim - 1) * imbalance P c = 2 * b + 2 ^ P.dim

theorem vertex_count (D : Data 5) (hd : 5 ≤ D.visible.card) :
    (config D).poly.vertices.card = 62 := by
  rw [← faceNumber_zero]
  exact congrFun (common_vector D hd) (0 : Fin 5)

/-- The four-elementary example `P₄`. -/
theorem four_example :
    let P := (config four).poly
    IsCubical P ∧ P.dim = 5 ∧ faceVector P = ![62, 180, 210, 120, 30] ∧
      imbalance P (naturalColour four) = 0 ∧ boundIs P (naturalColour four) 170 := by
  have he : imbalance (config four).poly (naturalColour four) = 0 :=
    four_imbalance (config four).poly (config four).equiv (adjacent four (by decide))
  refine ⟨cubical four (by decide), dimension four, common_vector four (by decide), he, ?_⟩
  unfold boundIs
  rw [dimension, vertex_count four (by decide), he]
  decide

/-- The five-elementary example `P₅`. -/
theorem five_example :
    let P := (config five).poly
    IsCubical P ∧ P.dim = 5 ∧ faceVector P = ![62, 180, 210, 120, 30] ∧
      imbalance P (naturalColour five) = 2 ∧ boundIs P (naturalColour five) 174 := by
  have he : imbalance (config five).poly (naturalColour five) = 2 :=
    five_imbalance (config five).poly (config five).equiv (adjacent five (by decide))
  refine ⟨cubical five (by decide), dimension five, common_vector five (by decide), he, ?_⟩
  unfold boundIs
  rw [dimension, vertex_count five (by decide), he]
  decide

end Cubical.ConeSeven.ElementaryFive

end
end Papers.arxiv_2612_40165
