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

public import Papers.arxiv_2610_02983.Geometry.FiniteHalfspaceCharts
public import Papers.arxiv_2610_02983.Geometry.CoordinateBoxChart

/-! Positive coordinate boxes have genuine local Lipschitz graph charts,
including corners where several faces are simultaneously active. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

theorem openCoordinateBox_bounded_lipschitz {d : ℕ} (lo hi : Fin (d + 1) → ℝ)
    (hpos : ∀ i, lo i < hi i) :
    IsBoundedLipschitzDomain (openCoordinateBox lo hi) (SpatialCoordinates d) := by
  let ℓ : Fin (d+1) × Bool → SpatialCoordinates (d+1) →L[ℝ] ℝ :=
    fun i => if i.2 then EuclideanSpace.proj i.1 else -(EuclideanSpace.proj i.1)
  let b : Fin (d+1) × Bool → ℝ := fun i => if i.2 then lo i.1 else -hi i.1
  let x₀ : SpatialCoordinates (d+1) := WithLp.toLp 2 (fun i => (lo i+hi i)/2)
  have hx₀ : ∀ i, b i < ℓ i x₀ := by
    rintro ⟨i,e⟩
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_apply, PiLp.proj_apply,
        neg_lt_neg_iff, b, ℓ, x₀] <;> linarith [hpos i]
  have hS : {x | ∀ i, b i < ℓ i x}=openCoordinateBox lo hi := by
    ext x
    constructor
    · intro h i
      have hl := h (i,true)
      have hu := h (i,false)
      exact ⟨by simpa [ℓ,b] using hl,by simpa [ℓ,b] using hu⟩
    · intro h
      rintro ⟨i,e⟩
      cases e
      · simpa [ℓ,b] using (h i).2
      · simpa [ℓ,b] using (h i).1
  have hb : Bornology.IsBounded {x | ∀ i, b i < ℓ i x} := by
    rw [hS]
    exact openCoordinateBox_isBounded lo hi
  rw [← hS]
  exact finite_halfspace_bounded_lipschitz ℓ b x₀ hx₀ hb

end Papers.arxiv_2610_02983
