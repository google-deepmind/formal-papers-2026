/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNoiseCorners
public import Mathlib.Algebra.FreeAlgebra
import Mathlib.Tactic

/-! # The deterministic algebra of the Gaussian block model

Each pair of matching sample coordinates sees the same two by two matrix.
Each feature space sees a scalar. This gives one fixed algebra for every
choice of the three block dimensions.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped Matrix

/-- A matrix on the two observation blocks and one scalar for each feature block. -/
abbrev NoiseBlock (𝕜 : Type*) := Matrix (Fin 2) (Fin 2) 𝕜 × (𝕜 × 𝕜)

variable {𝕜 : Type*} [RCLike 𝕜]
/-- Indices for the observation and feature blocks of both views. -/
abbrev NoiseBlockIndex (m p q : ℕ) := (Fin m ⊕ Fin m) ⊕ (Fin p ⊕ Fin q)

/-- Repeat the two by two sample matrix along the sample coordinates and the
two scalar entries on the corresponding feature coordinates. -/
def noiseBlockMatrix (m p q : ℕ) (a : NoiseBlock 𝕜) :
    Matrix (NoiseBlockIndex m p q) (NoiseBlockIndex m p q) 𝕜 :=
  fromBlocks (fromBlocks (a.1 0 0 • 1) (a.1 0 1 • 1) (a.1 1 0 • 1) (a.1 1 1 • 1))
    0 0 (fromBlocks (a.2.1 • 1) 0 0 (a.2.2 • 1))

theorem noiseBlockMatrix_one (m p q : ℕ) :
    noiseBlockMatrix m p q (1 : NoiseBlock 𝕜) = 1 := by
  simp [noiseBlockMatrix, fromBlocks_one]

theorem noiseBlockMatrix_mul (m p q : ℕ) (a b : NoiseBlock 𝕜) :
    noiseBlockMatrix m p q (a*b) = noiseBlockMatrix m p q a * noiseBlockMatrix m p q b := by
  simp [noiseBlockMatrix, fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two,
    smul_smul, add_smul, mul_comm]

theorem noiseBlockMatrix_add (m p q : ℕ) (a b : NoiseBlock 𝕜) :
    noiseBlockMatrix m p q (a+b) = noiseBlockMatrix m p q a + noiseBlockMatrix m p q b := by
  ext i j
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp [noiseBlockMatrix, add_smul]

theorem noiseBlockMatrix_smul (m p q : ℕ) (c : 𝕜) (a : NoiseBlock 𝕜) :
    noiseBlockMatrix m p q (c • a) = c • noiseBlockMatrix m p q a := by
  ext i j
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp [noiseBlockMatrix, smul_eq_mul, mul_assoc]

/-- The representation of the deterministic algebra is unital and multiplicative. -/
def noiseBlockHom (m p q : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    NoiseBlock 𝕜 →ₐ[𝕜] Matrix (NoiseBlockIndex m p q) (NoiseBlockIndex m p q) 𝕜 where
  toFun := noiseBlockMatrix m p q
  map_one' := noiseBlockMatrix_one m p q
  map_mul' := noiseBlockMatrix_mul m p q
  map_zero' := by simp [noiseBlockMatrix, fromBlocks_zero]
  map_add' := noiseBlockMatrix_add m p q
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, noiseBlockMatrix_smul, noiseBlockMatrix_one]

@[simp] theorem noiseBlockHom_apply (m p q : ℕ) (a : NoiseBlock 𝕜) :
    noiseBlockHom m p q 𝕜 a = noiseBlockMatrix m p q a := rfl

/-- The same representation intertwines adjoints, over the real or complex field. -/
theorem noiseBlockMatrix_star (m p q : ℕ) (a : NoiseBlock 𝕜) :
    noiseBlockMatrix m p q (star a) = star (noiseBlockMatrix m p q a) := by
  simp [noiseBlockMatrix, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
    Matrix.conjTranspose_smul]

/-- A noncommutative polynomial, evaluated in the sample matrices, is
the representation of its value in the fixed algebra. Variables may also
index adjoints, by the preceding identity. -/
theorem noiseBlockMatrix_polynomial (m p q : ℕ) {ι : Type*} (a : ι → NoiseBlock 𝕜)
    (P : FreeAlgebra 𝕜 ι) :
    FreeAlgebra.lift 𝕜 (fun i ↦ noiseBlockMatrix m p q (a i)) P =
      noiseBlockMatrix m p q (FreeAlgebra.lift 𝕜 a P) := by
  let f := noiseBlockHom m p q 𝕜
  have h : FreeAlgebra.lift 𝕜 (fun i ↦ noiseBlockMatrix m p q (a i)) =
      f.comp (FreeAlgebra.lift 𝕜 a) := by
    apply FreeAlgebra.hom_ext
    funext i
    simp [Function.comp_def, f, noiseBlockHom]
  exact DFunLike.congr_fun h P

/-- The four block projections, the map from the second sample copy to the
first, and its adjoint. -/
inductive NoiseBlockGenerator
  | sampleX | sampleY | featureX | featureY | transfer | transferAdjoint
  deriving DecidableEq

instance : Fintype NoiseBlockGenerator where
  elems := {.sampleX, .sampleY, .featureX, .featureY, .transfer, .transferAdjoint}
  complete := by intro i; cases i <;> simp

/-- Coefficients of the six matrices in the fixed product algebra. -/
def noiseBlockGenerator (𝕜 : Type*) [RCLike 𝕜] : NoiseBlockGenerator → NoiseBlock 𝕜
  | .sampleX => (Matrix.single 0 0 1, 0, 0)
  | .sampleY => (Matrix.single 1 1 1, 0, 0)
  | .featureX => (0, 1, 0)
  | .featureY => (0, 0, 1)
  | .transfer => (Matrix.single 0 1 1, 0, 0)
  | .transferAdjoint => (Matrix.single 1 0 1, 0, 0)

/-- Taking adjoints permutes the generators. -/
def NoiseBlockGenerator.adjoint : NoiseBlockGenerator → NoiseBlockGenerator
  | .transfer => .transferAdjoint
  | .transferAdjoint => .transfer
  | i => i

theorem noiseBlockGenerator_adjoint (i : NoiseBlockGenerator) :
    noiseBlockGenerator 𝕜 i.adjoint = star (noiseBlockGenerator 𝕜 i) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a b
    cases i <;> fin_cases a <;> fin_cases b <;>
      simp [NoiseBlockGenerator.adjoint, noiseBlockGenerator, Matrix.star_apply, Matrix.single]
  · cases i <;> simp [NoiseBlockGenerator.adjoint, noiseBlockGenerator]
  · cases i <;> simp [NoiseBlockGenerator.adjoint, noiseBlockGenerator]

/-- Matrix units and feature projections span the entire fixed algebra. -/
theorem noiseBlockGenerator_decomposition (a : NoiseBlock 𝕜) :
    a = a.1 0 0 • noiseBlockGenerator 𝕜 .sampleX +
      a.1 1 1 • noiseBlockGenerator 𝕜 .sampleY +
      a.1 0 1 • noiseBlockGenerator 𝕜 .transfer +
      a.1 1 0 • noiseBlockGenerator 𝕜 .transferAdjoint +
      a.2.1 • noiseBlockGenerator 𝕜 .featureX + a.2.2 • noiseBlockGenerator 𝕜 .featureY := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [noiseBlockGenerator, Matrix.single]
  · simp [noiseBlockGenerator]
  · simp [noiseBlockGenerator]

/-- The one-sided transfer is the identity from the second copy of the
sample coordinates to the first and zero on the other blocks. -/
theorem noiseBlockMatrix_transfer (m p q : ℕ) :
    noiseBlockMatrix m p q (noiseBlockGenerator 𝕜 .transfer) =
      fromBlocks (fromBlocks 0 1 0 0) 0 0 0 := by
  simp [noiseBlockMatrix, noiseBlockGenerator, Matrix.single, fromBlocks_zero]

theorem noiseBlockMatrix_transferAdjoint (m p q : ℕ) :
    noiseBlockMatrix m p q (noiseBlockGenerator 𝕜 .transferAdjoint) =
      star (noiseBlockMatrix m p q (noiseBlockGenerator 𝕜 .transfer)) := by
  rw [← noiseBlockMatrix_star]
  exact congrArg (noiseBlockMatrix m p q)
    (noiseBlockGenerator_adjoint (𝕜 := 𝕜) .transfer)

/-- After extending scalars, the sample and feature generators agree with
the four coordinate projections in the real Gaussian embedding. -/
theorem noiseBlockMatrix_projections (m p q : ℕ) (b : Bool) :
    noiseBlockMatrix m p q (noiseBlockGenerator 𝕜 (if b then .sampleY else .sampleX)) =
      (noiseSampleProjection (m := m) (p := p) (q := q) b).map (algebraMap ℝ 𝕜) ∧
    noiseBlockMatrix m p q (noiseBlockGenerator 𝕜 (if b then .featureY else .featureX)) =
      (noiseFeatureProjection (m := m) (p := p) (q := q) b).map (algebraMap ℝ 𝕜) := by
  cases b <;> constructor <;> ext i j <;>
    rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp [noiseBlockMatrix, noiseBlockGenerator, noiseSampleProjection, noiseFeatureProjection,
      diagonal_apply, Matrix.single, Matrix.one_apply, apply_ite]

/-- The padded observation form is represented by its two by two matrix;
the padded penalty has just the two feature scalars. -/
theorem noiseBlockMatrix_observation_penalty (m p q : ℕ) (s x y : ℝ) :
    noiseBlockMatrix m p q ((!![s, -1; -1, s]), 0, 0) =
      fromBlocks (observationForm m s) 0 0 0 ∧
    noiseBlockMatrix m p q ((0 : Matrix (Fin 2) (Fin 2) ℝ), x, y) =
      fromBlocks 0 0 0 (penalty p q x y) := by
  simp [noiseBlockMatrix, observationForm, penalty, frame, fromBlocks_zero]

section Padding
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
open Polynomial

/-- A scalar polynomial in the padded feature matrix is block diagonal.
Its value on the sample space is the constant term times the identity. -/
theorem polynomial_paddedFeature (H : Matrix β β 𝕜) (P : Polynomial 𝕜) :
    aeval (fromBlocks (0 : Matrix α α 𝕜) 0 0 H) P =
      fromBlocks (P.eval 0 • (1 : Matrix α α 𝕜)) 0 0 (aeval H P) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one]
    rw [← fromBlocks_one (l := α) (m := β), fromBlocks_smul]
    simp
  | add P Q hP hQ => simp [hP, hQ, fromBlocks_add, add_smul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    simp [h, fromBlocks_multiply]

/-- The unnormalized trace includes one copy of the constant term for each
sample coordinate. Here the two sample blocks each have size m. -/
theorem trace_polynomial_paddedFeature (m : ℕ) (H : Matrix β β 𝕜) (P : Polynomial 𝕜) :
    (aeval (fromBlocks (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) 𝕜) 0 0 H) P).trace =
      2*(m:𝕜)*P.eval 0 + (aeval H P).trace := by
  rw [polynomial_paddedFeature]
  change (∑ i : (Fin m ⊕ Fin m) ⊕ β, _) = _
  rw [Fintype.sum_sum_type]
  simp [Matrix.trace, Matrix.diag, fromBlocks]
  ring_nf
  simp

end Padding

end Papers.arxiv_2612_50207.SphericalDesign
