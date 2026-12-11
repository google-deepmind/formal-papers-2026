module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Geometry.HalfspaceOutwardNormal
public import Papers.arxiv_2610_02983.Geometry.ClosedCoordinateFaces

/-! Coordinate boxes as actual halfspace intersections, with explicit facet witnesses. -/
public noncomputable section

open Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The coordinate functional for a lower face and its negative for an upper face, so both box
inequalities have the same orientation. -/
@[expose]
def coordinateBoxFunctional (j : Fin d × Bool) : SpatialCoordinates d →L[ℝ] ℝ :=
  if j.2 then -(InnerProductSpace.toDual ℝ _ (EuclideanSpace.basisFun (Fin d) ℝ j.1))
  else InnerProductSpace.toDual ℝ _ (EuclideanSpace.basisFun (Fin d) ℝ j.1)

/-- The lower endpoint in a lower-face inequality, or the negative upper endpoint when the
signed upper-face functional is used. -/
@[expose]
def coordinateBoxThreshold (a b : Fin d → ℝ) (j : Fin d × Bool) : ℝ :=
  if j.2 then -b j.1 else a j.1

theorem coordinateBoxFunctional_apply (j : Fin d × Bool) (x : SpatialCoordinates d) :
    coordinateBoxFunctional j x=if j.2 then -x j.1 else x j.1 := by
  rcases j with ⟨i,e⟩
  have he : InnerProductSpace.toDual ℝ _ (EuclideanSpace.basisFun (Fin d) ℝ i) x=x i :=
    EuclideanSpace.basisFun_inner (Fin d) ℝ x i
  cases e
  · exact he
  · exact congrArg Neg.neg he

theorem openCoordinateBox_halfspaces (a b : Fin d → ℝ) :
    {x | ∀ j, coordinateBoxThreshold a b j < coordinateBoxFunctional j x}=
      openCoordinateBox a b := by
  ext x
  constructor
  · intro h i
    have h0 := h (i,false)
    have h1 := h (i,true)
    exact ⟨by simpa [coordinateBoxThreshold,coordinateBoxFunctional_apply] using h0,
      by simpa [coordinateBoxThreshold,coordinateBoxFunctional_apply] using h1⟩
  · intro h
    rintro ⟨i,e⟩
    cases e
    · simpa [coordinateBoxThreshold,coordinateBoxFunctional_apply] using (h i).1
    · simpa [coordinateBoxThreshold,coordinateBoxFunctional_apply] using (h i).2

theorem closedCoordinateBox_halfspaces (a b : Fin d → ℝ) :
    {x | ∀ j, coordinateBoxThreshold a b j ≤ coordinateBoxFunctional j x}=
      closedCoordinateBox a b := by
  ext x
  constructor
  · intro h i
    have h0 := h (i,false)
    have h1 := h (i,true)
    exact ⟨by simpa [coordinateBoxThreshold,coordinateBoxFunctional_apply] using h0,
      by simpa [coordinateBoxThreshold,coordinateBoxFunctional_apply] using h1⟩
  · intro h
    rintro ⟨i,e⟩
    cases e
    · simpa [coordinateBoxThreshold,coordinateBoxFunctional_apply] using (h i).1
    · simpa [coordinateBoxThreshold,coordinateBoxFunctional_apply] using (h i).2

theorem coordinateBoxFunctional_normal (j : Fin d × Bool) :
    halfspaceOutwardNormal (coordinateBoxFunctional j)=
      if j.2 then EuclideanSpace.basisFun (Fin d) ℝ j.1
      else -(EuclideanSpace.basisFun (Fin d) ℝ j.1) := by
  rcases j with ⟨i,e⟩
  cases e <;> simp [coordinateBoxFunctional,halfspaceOutwardNormal]

theorem coordinateBox_face_witness (a b : Fin d → ℝ) (hpos : ∀ i, a i < b i)
    (j : Fin d × Bool) :
    ∃ w : SpatialCoordinates d,
      coordinateBoxFunctional j w=coordinateBoxThreshold a b j ∧
      ∀ k, k ≠ j → coordinateBoxThreshold a b k < coordinateBoxFunctional k w := by
  classical
  let w : SpatialCoordinates d := WithLp.toLp 2 (Function.update
    (fun i => (a i+b i)/2) j.1 (if j.2 then b j.1 else a j.1))
  refine ⟨w,?_,?_⟩
  · rw [coordinateBoxFunctional_apply]
    cases h : j.2 <;> simp [w,coordinateBoxThreshold,h]
  · rintro ⟨i,e⟩ hne
    rw [coordinateBoxFunctional_apply]
    by_cases hi : i=j.1
    · subst i
      have he : e ≠ j.2 := by
        intro h
        apply hne
        exact Prod.ext rfl h
      cases hj : j.2 <;> cases e <;>
        simp_all [w,coordinateBoxThreshold]
    · have hmid := hpos i
      cases e <;> simp only [coordinateBoxThreshold, Bool.false_eq_true, ↓reduceIte, ne_eq,
          hi, not_false_eq_true, Function.update_of_ne, gt_iff_lt, w, neg_lt_neg_iff] <;> linarith

end Papers.arxiv_2610_02983
