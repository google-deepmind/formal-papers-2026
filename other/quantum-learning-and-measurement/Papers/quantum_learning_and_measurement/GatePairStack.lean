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

public import Papers.quantum_learning_and_measurement.GatePairSimulation
public import Papers.quantum_learning_and_measurement.UnitaryChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Stacked output operators and arbitrary subsequent measurements

The first factor of the stack is the Kraus label. An observable on
the second factor evaluates the original output map after the label
has been discarded. The formulas also apply at zero probability.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {n q e : Type} [Fintype n] [Fintype q] [Fintype e]

/-- `stack` is given by `Matrix.of fun p i => A p.1 p.2 i`. -/
def stack (A : e → Matrix q n ℂ) : Matrix (e × q) n ℂ :=
  Matrix.of fun p i => A p.1 p.2 i

omit [Fintype n] in
theorem stack_gram (A : e → Matrix q n ℂ) :
    (stack A)ᴴ * stack A = ∑ k, (A k)ᴴ * A k := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,stack,Matrix.of_apply,
    Matrix.sum_apply]

omit [Fintype n] in
theorem stack_pull (A : e → Matrix q n ℂ) (f : e → ℂ) (F : Mat q) [DecidableEq e] :
    (stack A)ᴴ * (diagonal f ⊗ₖ F) * stack A = ∑ k, f k • ((A k)ᴴ * F * A k) := by
  ext i j
  suffices h :
      (∑ k, ∑ a, ∑ b, star (A k b i) * (f k * F b a) * A k a j) =
      ∑ k, ∑ a, ∑ b, f k * (star (A k b i) * F b a * A k a j) by
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, stack,
      Matrix.sum_apply, Matrix.diagonal_apply, Finset.mul_sum, Finset.sum_mul,
      mul_ite, ite_mul] using! h
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

theorem stack_pairing (A : e → Matrix q n ℂ) (f : e → ℂ) (F : Mat q) [DecidableEq e]
    (x : Ket n) :
    ⟪act (stack A) x, act (diagonal f ⊗ₖ F) (act (stack A) x)⟫_ℂ =
    ∑ k, f k * (((A k)ᴴ * F * A k) * vecMulVec x.ofLp (star x.ofLp)).trace := by
  rw [← act_mul,act_inner,← Matrix.mul_assoc,stack_pull,← trace_outer, Matrix.sum_mul,
    trace_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- Retaining only the quantum output register recovers all observables
of the operator sum. -/
theorem stack_response [DecidableEq e] (A : e → Matrix q n ℂ) (F : Mat q) (x : Ket n) :
    ⟪act (stack A) x, act ((1 : Mat e) ⊗ₖ F) (act (stack A) x)⟫_ℂ =
    ∑ k, (F * (A k * vecMulVec x.ofLp (star x.ofLp) * (A k)ᴴ)).trace := by
  rw [← diagonal_one, stack_pairing]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_mul,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (A k)ᴴ,Matrix.mul_assoc]

/-- Measuring the first register reproduces each classical outcome. -/
theorem stack_label [DecidableEq e] [DecidableEq q] (A : e → Matrix q n ℂ)
    (x : Ket n) (k : e) :
    ⟪act (stack A) x, act (diagonal (fun j => if j = k then (1 : ℂ) else 0) ⊗ₖ
      (1 : Mat q)) (act (stack A) x)⟫_ℂ =
    ((A k)ᴴ * A k * vecMulVec x.ofLp (star x.ofLp)).trace := by
  rw [stack_pairing]
  simp

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
