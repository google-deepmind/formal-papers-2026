/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeterministicBlockConvergence
import Mathlib.Tactic

/-! # Fixed polynomials for the shifted feature pencil in one ambient GOE matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix Polynomial Filter
open scoped Topology

/-- The seven deterministic letters accompanying the GOE letter. The last
letter absorbs the change from the ambient GOE variance to the Gram divisor. -/
inductive ShiftedBlockLetter
  | sampleX | sampleY | featureX | featureY | observation | penalty | scale
  deriving DecidableEq

instance : Fintype ShiftedBlockLetter where
  elems := {.sampleX, .sampleY, .featureX, .featureY, .observation, .penalty, .scale}
  complete i := by cases i <;> decide

/-- Deterministic coefficient for each generator of the shifted pencil. -/
noncomputable def shiftedBlockCoefficient (x y s r : ℝ) : ShiftedBlockLetter → NoiseBlock ℝ
  | .sampleX => noiseBlockGenerator ℝ .sampleX
  | .sampleY => noiseBlockGenerator ℝ .sampleY
  | .featureX => noiseBlockGenerator ℝ .featureX
  | .featureY => noiseBlockGenerator ℝ .featureY
  | .observation => (!![s, -1; -1, s], 0, 0)
  | .penalty => (0,x,y)
  | .scale => r • 1

theorem shiftedBlockCoefficient_tendsto (x y s : ℝ) {r : ℕ → ℝ} {a : ℝ}
    (hr : Tendsto r atTop (𝓝 a)) (i : ShiftedBlockLetter) :
    Tendsto (fun n ↦ shiftedBlockCoefficient x y s (r n) i) atTop
      (𝓝 (shiftedBlockCoefficient x y s a i)) := by
  cases i <;> first | exact tendsto_const_nhds | exact hr.smul tendsto_const_nhds

theorem shiftedBlockCoefficient_selfAdjoint (x y s r : ℝ) (i : ShiftedBlockLetter) :
    IsSelfAdjoint (shiftedBlockCoefficient x y s r i) := by
  change star _ = _
  cases i <;> refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals first
    | ext a b; fin_cases a <;> fin_cases b <;>
        simp [shiftedBlockCoefficient, noiseBlockGenerator, Matrix.star_apply, Matrix.single]
    | simp [shiftedBlockCoefficient, noiseBlockGenerator]

/-- Polynomials in the deterministic generators and the Gaussian matrix. -/
abbrev ShiftedGOEPolynomial := FreeAlgebra ℝ (Option ShiftedBlockLetter)

variable {m p q : ℕ}
local notation "S" => Fin m ⊕ Fin m
local notation "K" => Fin p ⊕ Fin q
local notation "I" => NoiseBlockIndex m p q

/-- Matrix tuple for evaluating the polynomial of the shifted pencil. -/
noncomputable def shiftedGOETuple (n : ℕ) (G : Matrix I I ℝ) (x y s : ℝ) :
    Option ShiftedBlockLetter → Matrix I I ℝ
  | none => G
  | some i => noiseBlockMatrix m p q
      (shiftedBlockCoefficient x y s (Real.sqrt (Fintype.card I : ℝ) / Real.sqrt n) i)

/-- The canonical normalized GOE is real symmetric for every choice of entries. -/
theorem normalizedGaussianSymmetric_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : Sym2 ι → ℝ) : (normalizedGaussianSymmetric z).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [normalizedGaussianSymmetric, eq_comm, Sym2.eq_swap]

namespace ShiftedGOEPolynomial
/-- Generator corresponding to a deterministic block. -/
noncomputable abbrev v (i : ShiftedBlockLetter) : ShiftedGOEPolynomial := FreeAlgebra.ι ℝ (some i)
/-- Generator representing the symmetric Gaussian matrix. -/
noncomputable abbrev w : ShiftedGOEPolynomial := FreeAlgebra.ι ℝ none
/-- Polynomial representing the design matrix in the enlarged space. -/
noncomputable abbrev design : ShiftedGOEPolynomial :=
  v .scale * (v .sampleX * w * v .featureX + v .sampleY * w * v .featureY)
/-- Polynomial representing the transpose of the design matrix. -/
noncomputable abbrev designAdjoint : ShiftedGOEPolynomial :=
  (v .featureX * w * v .sampleX + v .featureY * w * v .sampleY) * v .scale
end ShiftedGOEPolynomial
open ShiftedGOEPolynomial

/-- Projection onto the two feature blocks in the polynomial representation. -/
noncomputable def shiftedFeatureProjection : ShiftedGOEPolynomial := v .featureX + v .featureY

/-- Polynomial representing the feature block C−sB padded by zero. -/
noncomputable def shiftedDifferencePolynomial (s : ℝ) : ShiftedGOEPolynomial :=
  -(s • v .penalty + designAdjoint * v .observation * design)

/-- Evaluation of a scalar polynomial at the shifted matrix polynomial. -/
noncomputable def shiftedScalarPolynomial (s : ℝ) (P : ℝ[X]) : ShiftedGOEPolynomial :=
  shiftedFeatureProjection * aeval (shiftedDifferencePolynomial s) P * shiftedFeatureProjection

/-- Polynomial used to test positivity of the shifted pencil. -/
noncomputable def shiftedPositivePolynomial (s M : ℝ) : ShiftedGOEPolynomial :=
  shiftedFeatureProjection * (algebraMap ℝ _ M + shiftedDifferencePolynomial s) *
    shiftedFeatureProjection

section Involution
variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

omit [StarModule ℝ A] in
theorem shiftedFeatureProjection_isSelfAdjoint (V : Option ShiftedBlockLetter → A)
    (hV : ∀ i, IsSelfAdjoint (V i)) :
    IsSelfAdjoint (FreeAlgebra.lift ℝ V shiftedFeatureProjection) := by
  simpa [shiftedFeatureProjection, v] using (hV (some .featureX)).add (hV (some .featureY))

omit [StarModule ℝ A] in
private theorem designAdjoint_eval (V : Option ShiftedBlockLetter → A)
    (hV : ∀ i, IsSelfAdjoint (V i)) :
    FreeAlgebra.lift ℝ V designAdjoint = star (FreeAlgebra.lift ℝ V design) := by
  simp [designAdjoint, design, v, w, star_mul, star_add, fun i ↦ (hV i).star_eq, mul_assoc]

theorem shiftedDifferencePolynomial_isSelfAdjoint (s : ℝ) (V : Option ShiftedBlockLetter → A)
    (hV : ∀ i, IsSelfAdjoint (V i)) :
    IsSelfAdjoint (FreeAlgebra.lift ℝ V (shiftedDifferencePolynomial s)) := by
  change star _ = _
  simp only [shiftedDifferencePolynomial, map_neg, map_add, map_smul, map_mul, v,
    FreeAlgebra.lift_ι_apply, star_neg, star_add, star_smul,
    star_trivial, star_mul, fun i ↦ (hV i).star_eq, mul_assoc]

theorem shiftedScalarPolynomial_isSelfAdjoint (s : ℝ) (P : ℝ[X])
    (V : Option ShiftedBlockLetter → A) (hV : ∀ i, IsSelfAdjoint (V i)) :
    IsSelfAdjoint (FreeAlgebra.lift ℝ V (shiftedScalarPolynomial s P)) := by
  simp only [shiftedScalarPolynomial, map_mul, ← aeval_algHom_apply]
  apply IsSelfAdjoint.conjugate_self _ (shiftedFeatureProjection_isSelfAdjoint V hV)
  let H := FreeAlgebra.lift ℝ V (shiftedDifferencePolynomial s)
  change IsSelfAdjoint (aeval H P)
  have hH : IsSelfAdjoint H := shiftedDifferencePolynomial_isSelfAdjoint s V hV
  induction P using Polynomial.induction_on' with
  | add u v hu hv => simpa only [map_add] using hu.add hv
  | monomial j a =>
    rw [aeval_monomial, ← Algebra.smul_def]
    exact (show IsSelfAdjoint a from rfl).smul (hH.pow j)

theorem shiftedPositivePolynomial_isSelfAdjoint (s M : ℝ)
    (V : Option ShiftedBlockLetter → A) (hV : ∀ i, IsSelfAdjoint (V i)) :
    IsSelfAdjoint (FreeAlgebra.lift ℝ V (shiftedPositivePolynomial s M)) := by
  simp only [shiftedPositivePolynomial, map_mul, map_add, map_smul, map_one,
    Algebra.algebraMap_eq_smul_one]
  exact (((show IsSelfAdjoint M from rfl).smul (IsSelfAdjoint.one A)).add
    (shiftedDifferencePolynomial_isSelfAdjoint s V hV)).conjugate_self
      (shiftedFeatureProjection_isSelfAdjoint V hV)

end Involution

private theorem projection_eval (n : ℕ) (G : Matrix I I ℝ) (x y s : ℝ) :
    FreeAlgebra.lift ℝ (shiftedGOETuple n G x y s) shiftedFeatureProjection =
      fromBlocks (0 : Matrix S S ℝ) 0 0 (1 : Matrix K K ℝ) := by
  simp only [shiftedFeatureProjection, map_add, v, FreeAlgebra.lift_ι_apply,
    shiftedGOETuple, shiftedBlockCoefficient, ← noiseBlockMatrix_add]
  have h := (noiseBlockMatrix_observation_penalty m p q s 1 1).2
  convert h using 1
  · congr 1
    simp [noiseBlockGenerator]
  · simp [penalty, frame, fromBlocks_one]

theorem shiftedGOETuple_selfAdjoint (n : ℕ) (G : Matrix I I ℝ) (hG : G.IsHermitian)
    (x y s : ℝ) (i : Option ShiftedBlockLetter) :
    IsSelfAdjoint (shiftedGOETuple n G x y s i) := by
  cases i with
  | none => exact hG
  | some i =>
    change star (noiseBlockMatrix m p q _) = _
    rw [← noiseBlockMatrix_star, (shiftedBlockCoefficient_selfAdjoint x y s _ i).star_eq]
    rfl

private theorem design_eval (n : ℕ) (G : Matrix I I ℝ) (x y s : ℝ) :
    FreeAlgebra.lift ℝ (shiftedGOETuple n G x y s) design =
      (Real.sqrt (Fintype.card I : ℝ) / Real.sqrt n) • gaussianCornerPolynomial G := by
  have h₀ := noiseBlockMatrix_projections (𝕜 := ℝ) m p q false
  have h₁ := noiseBlockMatrix_projections (𝕜 := ℝ) m p q true
  simp at h₀ h₁
  simp [design, v, w, shiftedGOETuple, shiftedBlockCoefficient, noiseBlockMatrix_smul,
    noiseBlockMatrix_one, h₀.1, h₀.2, h₁.1, h₁.2, gaussianCornerPolynomial]

theorem shiftedDifferencePolynomial_eval (n : ℕ) (G : Matrix I I ℝ) (hG : G.IsHermitian)
    (x y s : ℝ) :
    FreeAlgebra.lift ℝ (shiftedGOETuple n G x y s) (shiftedDifferencePolynomial s) =
      fromBlocks (0 : Matrix S S ℝ) 0 0 (-(bulkShiftedPencil n (noiseFromCorners G) x y s)) := by
  let V := shiftedGOETuple n G x y s
  have h := paddedShiftedPencil_noiseFromCorners n G x y s
  have hneg (H : Matrix K K ℝ) :
      fromBlocks (0 : Matrix S S ℝ) 0 0 (-H) = -(fromBlocks 0 0 0 H) := by
    ext (i|i) (j|j) <;> simp [fromBlocks]
  rw [hneg, h]
  let φ := FreeAlgebra.lift ℝ V
  change φ (-(s • v .penalty + designAdjoint * v .observation * design)) = _
  rw [map_neg, map_add, map_smul, map_mul, map_mul]
  have hd : φ design = _ := design_eval n G x y s
  have had : φ designAdjoint = star (φ design) :=
    designAdjoint_eval V (shiftedGOETuple_selfAdjoint n G hG x y s)
  rw [had, hd]
  simp only [φ, V, v, FreeAlgebra.lift_ι_apply, shiftedGOETuple, shiftedBlockCoefficient,
    (noiseBlockMatrix_observation_penalty m p q s x y).1,
    (noiseBlockMatrix_observation_penalty m p q s x y).2,
    Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
theorem shiftedScalarPolynomial_eval (n : ℕ) (G : Matrix I I ℝ) (hG : G.IsHermitian)
    (x y s : ℝ) (P : ℝ[X]) :
    FreeAlgebra.lift ℝ (shiftedGOETuple n G x y s) (shiftedScalarPolynomial s P) =
      fromBlocks (0 : Matrix S S ℝ) 0 0
        (aeval (-(bulkShiftedPencil n (noiseFromCorners G) x y s)) P) := by
  simp only [shiftedScalarPolynomial, map_mul, ← aeval_algHom_apply, projection_eval,
    shiftedDifferencePolynomial_eval n G hG x y s, polynomial_paddedFeature]
  simp [fromBlocks_multiply]

theorem shiftedPositivePolynomial_eval (n : ℕ) (G : Matrix I I ℝ) (hG : G.IsHermitian)
    (x y s M : ℝ) :
    FreeAlgebra.lift ℝ (shiftedGOETuple n G x y s) (shiftedPositivePolynomial s M) =
      fromBlocks (0 : Matrix S S ℝ) 0 0
        (M • 1 + -(bulkShiftedPencil n (noiseFromCorners G) x y s)) := by
  let H := -bulkShiftedPencil n (noiseFromCorners G) x y s
  have h₁ : aeval (shiftedDifferencePolynomial s) (C M + X : ℝ[X]) =
      algebraMap ℝ _ M + shiftedDifferencePolynomial s := by rw [map_add, aeval_C, aeval_X]
  have h₂ : aeval H (C M + X : ℝ[X]) = M • 1 + H := by
    rw [map_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
  have h := shiftedScalarPolynomial_eval n G hG x y s (C M + X)
  unfold shiftedScalarPolynomial at h
  rw [h₁, h₂] at h
  exact h
/-- A positive power of the feature-supported translation still vanishes
on the sample coordinates. The zeroth power is the full ambient identity. -/
theorem shiftedPositivePolynomial_pow_eval (n : ℕ) (G : Matrix I I ℝ) (hG : G.IsHermitian)
    (x y s M : ℝ) (j : ℕ) (hj : 0 < j) :
    FreeAlgebra.lift ℝ (shiftedGOETuple n G x y s) (shiftedPositivePolynomial s M ^ j) =
      fromBlocks (0 : Matrix S S ℝ) 0 0
        ((M • 1 + -(bulkShiftedPencil n (noiseFromCorners G) x y s)) ^ j) := by
  rw [map_pow, shiftedPositivePolynomial_eval n G hG x y s M]
  let H := M • 1 + -(bulkShiftedPencil n (noiseFromCorners G) x y s)
  simpa [hj.ne'] using polynomial_paddedFeature (α := S) H ((X : ℝ[X]) ^ j)

end Papers.arxiv_2612_50207.SphericalDesign
