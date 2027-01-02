/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeterministicBlockConvergence
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic

/-! # The external GOE strong-convergence input

Fan, Sun and Wang, Theorem 4.3, gives joint normalized trace and operator
norm convergence after adjoining a GOE matrix to a strongly converging
deterministic tuple. We use its in-probability consequence for real symmetric
matrices with the deterministic limiting algebra M₂(ℂ) ⊕ ℂ ⊕ ℂ. The
deterministic premise tests all complex polynomials. Only real test
polynomials and the real part of the limiting trace are needed in the
conclusion. No ridge pencil or spectral edge enters this hypothesis.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The real coordinate blocks viewed in the complex limiting algebra. -/
noncomputable def complexNoiseBlock (a : NoiseBlock ℝ) : NoiseBlock ℂ :=
  (a.1.map (algebraMap ℝ ℂ), (a.2.1 : ℂ), (a.2.2 : ℂ))

theorem complexNoiseBlock_continuous : Continuous complexNoiseBlock := by
  unfold complexNoiseBlock
  apply Continuous.prodMk
  · exact continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_fst.matrix_elem i j)
  · exact (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).prodMk
      (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd))

theorem complexNoiseBlock_matrix (m p q : ℕ) (a : NoiseBlock ℝ) :
    (noiseBlockMatrix m p q a).map (algebraMap ℝ ℂ) = noiseBlockMatrix m p q (complexNoiseBlock a) := by
  ext i j
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp [complexNoiseBlock, noiseBlockMatrix, Matrix.map_apply, Matrix.fromBlocks,
      Matrix.one_apply, smul_eq_mul, apply_ite] <;> split <;> simp_all

/-- A single limiting tracial algebra and tuple for all polynomial tests. -/
structure GOETracialModel (ι : Type) where
  /-- Ambient algebra of the limiting operators. -/
  carrier : Type
  /-- Complex C-star algebra structure on the carrier. -/
  [algebra : CStarAlgebra carrier]
  /-- Order used to express positivity. -/
  [order : PartialOrder carrier]
  /-- Compatibility between order and involution. -/
  [starOrder : StarOrderedRing carrier]
  /-- The zero and unit elements are distinct. -/
  [nontrivial : Nontrivial carrier]
  /-- Random and deterministic limiting operators. -/
  letter : Option ι → carrier
  selfAdjoint : ∀ i, IsSelfAdjoint (letter i)
  /-- Normalized tracial functional. -/
  trace : carrier →ₗ[ℂ] ℂ
  normalized : trace 1 = 1
  cyclic : ∀ a b, trace (a*b) = trace (b*a)
  positive : ∀ a, 0 ≤ a → 0 ≤ trace a
  faithful : ∀ a, 0 ≤ a → trace a = 0 → a = 0

attribute [instance] GOETracialModel.algebra GOETracialModel.order GOETracialModel.starOrder
  GOETracialModel.nontrivial

/-- Add a single real GOE generator to a finite tuple of deterministic matrices. -/
noncomputable def jointGOEGenerator {ι I : Type} [Fintype I] [DecidableEq I]
    (D : ι → Matrix I I ℝ) (z : Sym2 I → ℝ) : Option ι → Matrix I I ℝ
  | none => normalizedGaussianSymmetric z
  | some i => D i

/-- The joint law required here is the real-polynomial consequence of the
published strong-convergence theorem. The use of a single faithful trace
and a single tuple for all tests is essential. -/
def FanSunWangGOEPolynomialConvergence : Prop :=
  ∀ (ι : Type) [Fintype ι] (I : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)],
    Tendsto (fun n ↦ Fintype.card (I n)) atTop atTop →
    ∀ (D : ∀ n, ι → Matrix (I n) (I n) ℝ) (b : ι → NoiseBlock ℂ) (g k : ℝ),
    0 < g → 0 < k → (∀ n i, (D n i).IsHermitian) → (∀ i, IsSelfAdjoint (b i)) →
    (∀ P : FreeAlgebra ℂ ι,
      let A (n : ℕ) := FreeAlgebra.lift ℂ (fun i ↦ (D n i).map (algebraMap ℝ ℂ)) P
      let B := FreeAlgebra.lift ℂ b P
      Tendsto (fun n ↦ (A n).trace / (Fintype.card (I n) : ℂ)) atTop
        (𝓝 (noiseBlockLimitTrace g k B)) ∧ Tendsto (fun n ↦ ‖A n‖) atTop (𝓝 ‖B‖)) →
    ∃ T : GOETracialModel ι, ∀ P : FreeAlgebra ℝ (Option ι),
      let μ (n : ℕ) : Measure (Sym2 (I n) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
      let A (n : ℕ) (z : Sym2 (I n) → ℝ) := FreeAlgebra.lift ℝ (jointGOEGenerator (D n) z) P
      let B := FreeAlgebra.lift ℝ T.letter P
      TendsToZeroInProbability μ (fun n z ↦ (A n z).trace / (Fintype.card (I n) : ℝ) -
        (T.trace B).re) ∧ TendsToZeroInProbability μ (fun n z ↦ ‖A n z‖ - ‖B‖)

end Papers.arxiv_2612_50207.SphericalDesign
