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

public import Papers.quantum_learning_and_measurement.EchoObstructCircuit
public import Papers.quantum_learning_and_measurement.EchoObstructChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact-budget implementation and the fixed-order lower bound

The remaining m % 4 calls act on a separate qubit initialized to the plus
state.  Its final trace is one, so discarding it leaves the same target
on every input matrix, including off-diagonal matrix units.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.UnitaryMemory

/-- `echoPadded` has type `Mat (Fin 2)` in exact-budget implementation and the fixed-order lower
bound. -/
def echoPadded (m : ℕ) (V X : Mat (Fin 2)) : Mat (Fin 2) :=
  let U := (V ^ (m%4)) ⊗ₖ echoFour m V
  QuantumLearning.CombFactor.traceOut (U * (echoPlus ⊗ₖ X) * Uᴴ)

theorem echoPadded_eq (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) (X : Mat (Fin 2)) :
    echoPadded m V X = echoFour m V * X * (echoFour m V)ᴴ := by
  have hpow : (V ^ (m%4))ᴴ * V ^ (m%4) = 1 :=
    mem_unitaryGroup_iff'.mp (pow_mem (mem_unitaryGroup_iff'.mpr hv) (m%4))
  have ht := echoPlusOut_trace hpow
  dsimp only [echoPadded]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  ext i j : 1
  simp only [QuantumLearning.CombFactor.traceOut, Matrix.of_apply, Matrix.kroneckerMap_apply,
    ← Finset.sum_mul]
  change (echoPlusOut (V ^ (m%4))).trace * _ = _
  rw [ht, one_mul]

theorem echoPadded_choi (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) (p q : Fin 2) :
    echoPadded m V (Matrix.single p q 1) = echoSlice (echoChoi (echoFour m V)) p q := by
  rw [echoPadded_eq m hv]
  ext i j : 1
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, echoSlice, echoChoi, choiOp, choiKet,
    vecMulVec]

theorem echoPadded_state (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) :
    echoPadded m V echoPlus = echoPlusOut (echoFour m V) :=
  echoPadded_eq m hv _

theorem echoFixedOrderChannelLower {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ) (F : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2 × Fin 2))
    (hf : ∀ C, Channel C → Channel (F C)) :
    ∃ V : Mat (Fin 2), Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      min 1 ((n : ℝ)*((m : ℝ)*δ)^2) / 57624 ≤
        echoHalfDiamond (echoChannelCopies n (F (echoChoi (pureGate m 1 V))))
          (echoChannelCopies n (echoChoi (echoFour m V))) := by
  obtain ⟨s,hball,he⟩ := echoChannelLower hm hn hd F hf
  exact ⟨echoZ s, echoZ_unitary s, hball, by rw [echo_pureGate_id hm, echoFour_comm]; exact he⟩

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
