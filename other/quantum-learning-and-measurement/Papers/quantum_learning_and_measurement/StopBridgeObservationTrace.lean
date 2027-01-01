/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeSensitivity
public import Papers.quantum_learning_and_measurement.StopBridgeSector

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

/-- `cross` has type `Mat (Slots n D) →L[ℝ] ℂ` in the companion construction. -/
def cross (n : ℕ) (U V : Mat D) : Mat (Slots n D) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (IsLinearMap.mk'
    (fun G : Mat (Slots n D) => star (productKet n U) ⬝ᵥ G *ᵥ productKet n V) (by
      constructor <;> intros <;> simp only [Matrix.add_mulVec,dotProduct_add,
        Matrix.smul_mulVec,dotProduct_smul]))

/-- `probability` is given by `Complex.reCLM.comp (cross n U U)`. -/
def probability (n : ℕ) (U : Mat D) : Mat (Slots n D) →L[ℝ] ℝ :=
  Complex.reCLM.comp (cross n U U)

omit [DecidableEq D] in
theorem probability_eq (M : Mat (Slots n D)) (U : Mat D) :
    probability n U M = rp M (copies n (choiOp U)) := by
  rw [rp,product_outer,trace_outer]
  rfl

omit [DecidableEq D] in
theorem cross_eq (R : Mat (Slots n D)) (U V : Mat D) :
    cross n U V (Rᴴ * R) = star (R *ᵥ productKet n U) ⬝ᵥ (R *ᵥ productKet n V) := by
  change star _ ⬝ᵥ (Rᴴ * R) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec]

omit [DecidableEq D] in
theorem positive (hp : M.PosSemidef) (U : Mat D) : 0 ≤ probability n U M := by
  rw [probability_eq,product_outer]
  exact rp_nonneg hp (Matrix.posSemidef_vecMulVec_self_star _)

omit [DecidableEq D] in
theorem square (R : Mat (Slots n D)) (U : Mat D) :
    probability n U (Rᴴ * R) = ∑ i, ‖(R *ᵥ productKet n U) i‖^2 := by
  change (cross n U U (Rᴴ * R)).re = _
  rw [cross_eq]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]

omit [DecidableEq D] in
theorem root (hp : M.PosSemidef) (U V : Mat D) :
    ‖cross n U V M‖ ≤ √(probability n U M) * √(probability n V M) := by
  classical
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  change M = Rᴴ * R at hR
  rw [hR,cross_eq,square,square,dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simp only [Pi.star_apply,Complex.star_def,norm_mul,Complex.norm_conj]
  simpa only [squareLaw,sqrt_sq (norm_nonneg _)] using
    block_bound (R *ᵥ productKet n U) (R *ᵥ productKet n V)

end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
