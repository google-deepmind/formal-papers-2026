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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityPlug

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {C : ι → Operation (Entry D A) B}
/-- `state` is given by `vecMulVec x.ofLp (star x.ofLp)`. -/
def state (x : Ket A) : Mat A := vecMulVec x.ofLp (star x.ofLp)

/-- `source` is given by `choiOp U ⊗ₖ X`. -/
def source (U : Mat D) (X : Mat A) : Mat (Entry D A) := choiOp U ⊗ₖ X

/-- `input` is given by `choiKet U j.1 * x j.2`. -/
def input (U : Mat D) (x : Ket A) (j : Entry D A) := choiKet U j.1 * x j.2

omit [DecidableEq A] in
theorem state_trace (x : Ket A) : (state x).trace.re = ‖x‖^2 := by
  rw [state,trace_vecMulVec,← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re]

omit [DecidableEq A] [DecidableEq D] [Fintype A] [Fintype D] in
theorem source_state (U : Mat D) (x : Ket A) :
    source U (state x) = vecMulVec (input U x) (star (input U x)) := by
  ext i j
  simp only [source,choiOp,input,state,kroneckerMap_apply,vecMulVec_apply,
    Pi.star_apply,star_mul]
  ring

omit [DecidableEq A] [DecidableEq D] [Fintype B] [DecidableEq B] in
theorem plug_apply (T : Matrix B (Entry D A) ℂ) (U : Mat D) (x : Ket A) :
    plug T U *ᵥ x.ofLp = T *ᵥ input U x := by
  funext b
  simp only [Matrix.mulVec,dotProduct,input,Fintype.sum_prod_type,plug,Matrix.of_apply,
    Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq A] [DecidableEq D] [Fintype B] [DecidableEq B] in
theorem plug_state (T : Matrix B (Entry D A) ℂ) (U : Mat D) (x : Ket A) :
    T * source U (state x) * Tᴴ = state (WithLp.toLp 2 (plug T U *ᵥ x.ofLp)) := by
  rw [source_state,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,plug_apply]
  rfl

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
