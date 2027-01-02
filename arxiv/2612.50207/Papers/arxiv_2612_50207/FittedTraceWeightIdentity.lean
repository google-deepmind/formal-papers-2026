/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedTraceWeightIdentitySpectral
public import Papers.arxiv_2612_50207.FittedResolventTrace
public import Papers.arxiv_2612_50207.WhitenedModeWeights
public import Papers.arxiv_2612_50207.WhitenedLeadingDirection
import Mathlib.Tactic

/-! # The fitted smoothed ridge trace as three normalized weighted resolvents -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "XMat" => Matrix (Fin n) (Fin p) ℝ
local notation "YMat" => Matrix (Fin n) (Fin q) ℝ

/-- At any real spectral parameter, the smoothed ridge trace equals the real parts
of three normalized weighted resolvents. Both cross entries use the same symmetric weight. -/
theorem smoothedRidgeTrace_eq_fittedWeightedResolventTrace (X : XMat) (Y : YMat)
    {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (t : ℝ) :
    let S := empiricalGram (fromCols X Y)
    let H := whitenedRidgePencil S x y
    let A := ridgeWhitenedSample X x
    let B := ridgeWhitenedSample Y y
    let T := fun W : M ↦ (fittedWeightedResolventTrace n H W t η).re
    smoothedRidgeTrace n S x y η t =
      (!![T (whitenedWeightXX A q), T (whitenedWeightXY A B);
           T (whitenedWeightXY A B), T (whitenedWeightYY p B)] : Two) := by
  intro S H A B T
  let weights : Matrix (Fin 2) (Fin 2) M :=
    !![whitenedWeightXX A q, whitenedWeightXY A B; whitenedWeightXY A B, whitenedWeightYY p B]
  have hS : S.PosSemidef := empiricalGram_posSemidef _
  obtain ⟨G, hroot, _, hdir⟩ := selectedWhitenedRidgeBasis_spec S hS hx hy
  have qform (k) (i j : Fin 2) :
      edgeModeWeight S (selectedRidgeDirection x y k S) i j =
        G.basis k ⬝ᵥ ((weights i j) *ᵥ G.basis k) := by
    have h := edgeModeWeight_eq_whitenedWeight_quadratics X Y hx hy (G.basis k)
    rw [← hdir k, h]
    fin_cases i <;> fin_cases j <;> rfl
  have re (W : M) : T W = -((n:ℝ)⁻¹ * ∑ k, smoothedInverseWeight η (t-G.root k) *
      (G.basis k ⬝ᵥ (W *ᵥ G.basis k))) := G.weighted_resolvent_trace_re n W t hη
  ext i j
  calc
    smoothedRidgeTrace n S x y η t i j = T (weights i j) := by
      rw [re]
      simp only [smoothedRidgeTrace, ridgeMatrixTraceTest, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul, qform, hroot]
    _ = _ := by fin_cases i <;> fin_cases j <;> rfl

/-- The estimator evaluates the full resolvent at the fitted leading root. Its real
part gives zero weight to every mode at that root, including all tied modes. -/
theorem smoothedRidgeTraceMatrix_eq_fittedWeightedResolventTrace (X : XMat) (Y : YMat)
    (dim : 2 ≤ Fintype.card I) {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) :
    let S := empiricalGram (fromCols X Y)
    let H := whitenedRidgePencil S x y
    let s := selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S
    let A := ridgeWhitenedSample X x
    let B := ridgeWhitenedSample Y y
    let T := fun W : M ↦ (fittedWeightedResolventTrace n H W s η).re
    smoothedRidgeTraceMatrix n S dim x y η =
      (!![T (whitenedWeightXX A q), T (whitenedWeightXY A B);
           T (whitenedWeightXY A B), T (whitenedWeightYY p B)] : Two) := by
  intro S H s A B T
  rw [smoothedRidgeTraceMatrix_eq_at_leadingRoot n S (empiricalGram_posSemidef _).isHermitian]
  exact smoothedRidgeTrace_eq_fittedWeightedResolventTrace X Y hx hy hη s

end Papers.arxiv_2612_50207
