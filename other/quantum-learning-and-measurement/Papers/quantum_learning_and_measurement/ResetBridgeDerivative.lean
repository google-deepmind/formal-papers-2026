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

public import Papers.quantum_learning_and_measurement.ResetBridgeMass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Actual derivatives through one archive instruction and tensor product
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

/-- `action` in actual derivatives through one archive instruction and tensor product. -/
def action (A : Matrix β α ℂ) : Mat α →ₗ[ℝ] Mat β where
  toFun Z := A * Z * Aᴴ
  map_add' := by intro U W; rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intro t U; rw [Matrix.mul_smul,Matrix.smul_mul];rfl

variable {t : ℝ} {Z : Mat α} {ρ : ℝ → Mat α} {f : ℝ → Mat n}

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
lemma action_derivative [Finite β] (h : HasDerivAt ρ Z t) (A : Matrix β α ℂ) :
    HasDerivAt (fun u => A * ρ u * Aᴴ) (A * Z * Aᴴ) t := by
  classical
  let _ := Fintype.ofFinite β
  exact (action A).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
lemma tensor_derivative [Finite α] [Finite β] {σ : ℝ → Mat β} {T : Mat β}
    (h : HasDerivAt ρ Z t) (g : HasDerivAt σ T t) :
    HasDerivAt (fun u => ρ u ⊗ₖ σ u) (Z ⊗ₖ σ t + ρ t ⊗ₖ T) t := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have h' : HasDerivAt (fun u => fun i j => (ρ u ⊗ₖ σ u) i j)
      (fun i j => (Z ⊗ₖ σ t + ρ t ⊗ₖ T) i j) t := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    exact (derivative_entry h i.1 j.1).mul (derivative_entry g i.2 j.2)
  exact h'

variable {B : Matrix γ (Fin M → n) ℂ}

omit [DecidableEq n] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype β] [Fintype γ] in
lemma branch_derivative [Finite β] [Finite γ] (A : Matrix β α ℂ) (B : Matrix γ (Fin M → n) ℂ)
    (h : HasDerivAt ρ Z t) (g : HasDerivAt f E t) :
    HasDerivAt (fun u => branch A B (f u) (ρ u))
      ((A * Z * Aᴴ) ⊗ₖ output B (f t) + (A * ρ t * Aᴴ) ⊗ₖ change B (f t) E) t := by
  classical
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite γ
  exact tensor_derivative (action_derivative h A) (action_derivative (copies_derivative g M) B)

variable {κ : Type} [Fintype κ] {U W : Matrix α κ ℂ}

/-- `remainder` is given by `((A*U)*(A*U)ᴴ) ⊗ₖ (change B X R + (change B X E).trace.re • output B
X)`. -/
def remainder (A : Matrix β α ℂ) (B : Matrix γ (Fin M → n) ℂ)
    (X E R : Mat n) (U : Matrix α κ ℂ) : Mat (β × γ) :=
  ((A*U)*(A*U)ᴴ) ⊗ₖ (change B X R + (change B X E).trace.re • output B X)

omit [DecidableEq n] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype β] in
theorem product_derivative [Finite β] (A : Matrix β α ℂ)
    (hρ : ρ t = U * Uᴴ) (h : HasDerivAt ρ (velocityOf U W + Z) t)
    (g : HasDerivAt f (E + R) t)
    {D T : Matrix γ (Fin M → n) ℂ}
    (hD : output B (f t) = D * Dᴴ)
    (hT : change B (f t) E = velocityOf D T + (change B (f t) E).trace.re • output B (f t)) :
    let u := (A*U) ⊗ₖ D
    let w := productVelocity (A*U) (A*W) D T
    branch A B (f t) (ρ t) = u * uᴴ ∧
      HasDerivAt (fun x => branch A B (f x) (ρ x))
        (velocityOf u w + (branch A B (f t) Z + remainder A B (f t) E R U)) t := by
  classical
  let _ := Fintype.ofFinite β
  dsimp only
  constructor
  · rw [branch,hρ,transport_rect,hD,conjTranspose_kronecker,← mul_kronecker_mul]
  · have hb := branch_derivative A B h g
    rw [hρ,transport_rect,Matrix.mul_add,Matrix.add_mul,change_add,hT] at hb
    have he : A * velocityOf U W * Aᴴ = velocityOf (A*U) (A*W) := by
      rw [velocityOf,Matrix.mul_add,Matrix.add_mul,transport_rect,transport_rect,velocityOf]
    rw [he,add_kronecker,kronecker_add,kronecker_add] at hb
    rw [product_law,← hD,branch,remainder,kronecker_add]
    convert hb using 1
    abel

end Archive
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
