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

public import Papers.quantum_learning_and_measurement.StopBridgeCoupling
public import Papers.quantum_learning_and_measurement.StopBridgeInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The retained qubit after the controlled call

The local Kraus rows are indexed by the discarded sensor output.
Their action on an arbitrary qubit and a Choi factor is computed
entrywise, with the Choi scale removed exactly once.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

variable {n d : Type} [Fintype n] [Fintype d]

/-- `controlled` is given by `Matrix.of fun i z => if z.1 = i then T i k z.2 else 0`. -/
def controlled (T : Bool → Matrix d n ℂ) (k : d) : Matrix Bool (Bool × n) ℂ :=
  Matrix.of fun i z => if z.1 = i then T i k z.2 else 0

omit [Fintype d] in
theorem controlled_row (T : Bool → Matrix d n ℂ) (k : d) (Q : Mat Bool)
    (X : Mat n) (i j : Bool) (b : n) :
    (controlled T k * (Q ⊗ₖ X)) i (j,b) = Q i j * (T i * X) k b := by
  simp [controlled,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,sum_ite_irrel,
    Finset.mul_sum,mul_left_comm]

omit [Fintype d] in
theorem controlled_entry (T : Bool → Matrix d n ℂ) (k : d) (Q : Mat Bool)
    (X : Mat n) (i j : Bool) :
    (controlled T k * (Q ⊗ₖ X) * (controlled T k)ᴴ) i j =
      Q i j * (T i * X * (T j)ᴴ) k k := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [controlled_row]
  cases j <;> simp [controlled, Matrix.mul_apply, ← Finset.mul_sum, mul_assoc]

/-- `discard` in the retained qubit after the controlled call. -/
def discard (T : Bool → Matrix d n ℂ) (c : ℝ) : Operation (Bool × n) Bool where
  aux := d
  finite := inferInstance
  op k := c • controlled T k

theorem discard_entry (T : Bool → Matrix d n ℂ) (c : ℝ) (Q : Mat Bool)
    (X : Mat n) (i j : Bool) :
    (discard T c).push (Q ⊗ₖ X) i j =
      Q i j * ((c : ℂ)^2 * ((T j)ᴴ * T i * X).trace) := by
  rw [← trace_mul_cycle (T i) X (T j)ᴴ,Operation.push,Matrix.sum_apply]
  simp only [discard,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_apply,Complex.real_smul,controlled_entry,
    trace,diag_apply,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

namespace Gate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (a : Gate E)

/-- `step` is given by `Matrix.of fun i j => Q i j * a.contrast (u i) (u j) Y`. -/
def step (u : a.Pair) (Q : Mat Bool) (Y : Mat a.Site) : Mat Bool :=
  Matrix.of fun i j => Q i j * a.contrast (u i) (u j) Y

/-- `circuit` is given by `discard (fun i => a.transfer (u i)) (√(Fintype.card a.space : ℝ))⁻¹`.
-/
def circuit (u : a.Pair) :=
  discard (fun i => a.transfer (u i)) (√(Fintype.card a.space : ℝ))⁻¹

theorem circuit_eq (u : a.Pair) (Q : Mat Bool) (Y : Mat a.Site) :
    (a.circuit u).push (Q ⊗ₖ Y) = a.step u Q Y := by
  ext i j
  rw [circuit,discard_entry,step,of_apply,contrast,← Complex.ofReal_pow,inv_pow,
    Real.sq_sqrt (by positivity),Complex.ofReal_inv,Complex.ofReal_natCast]

theorem step_trace (u : a.Pair) (Q : Mat Bool) {Y : Mat a.Site} (hy : proc a.slice Y) :
    (a.step u Q Y).trace = Q.trace := by
  simp only [trace,diag_apply,step,of_apply,fun i => a.contrast_total (u i) hy,mul_one]

theorem step_unitary (u : a.Pair) (Q : Mat Bool) (x : E) (i j : Bool) :
    a.step u Q (StopHull.Unitary.matrix (a.U x)) i j =
      Q i j * a.coefficient (u i) (u j) x := by
  rw [step,of_apply,contrast_unitary]
  rfl

theorem step_zero (u : a.Pair) (Q : Mat Bool) :
    a.step u Q (StopHull.Unitary.matrix (a.U 0)) = Q := by
  ext i j
  rw [step_unitary,coefficient_zero,mul_one]

end Gate


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
