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

public import Papers.quantum_learning_and_measurement.ResetBridgeLabels
public import Papers.quantum_learning_and_measurement.ResetBridgeFringeSpectral
public import Papers.quantum_learning_and_measurement.ResetBridgeDiamondEcho

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two ordinary unitary gates for the noisy phase experiment
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

open _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory (choiKet choiOp
    unitary_channel)
open QuantumLearning.Reset.Testing.Diamond (channel_proc normalize)


/-- `gate` is given by `diagonal ![1,z]`. -/
def gate (z : ℂ) : Mat Q := diagonal ![1,z]
/-- `output` is given by `normalize (choiOp (gate (v+Complex.I*t)))`. -/
def output (v t : ℝ) := normalize (choiOp (gate (v+Complex.I*t)))

theorem unitary {z : ℂ} (hz : ‖z‖ = 1) : (gate z)ᴴ * gate z = 1 := by
  have he : conj z * z = 1 := by
    rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,hz,one_pow,Complex.ofReal_one]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [gate,Matrix.mul_apply,Fin.sum_univ_two,he]

theorem gate_choi {z : ℂ} (hz : ‖z‖ = 1) :
    choiOp (gate z) = embed (correlation z) := by
  have he : z * conj z = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,hz,one_pow,Complex.ofReal_one]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases h : i = j
  · subst j
    by_cases h' : k = l
    · subst l
      fin_cases i <;> fin_cases k <;>
        simp [choiOp,choiKet,gate,embed,correlation,vecMulVec,he]
    · simp [choiOp,choiKet,gate,embed,vecMulVec,h']
  · simp [choiOp,choiKet,gate,embed,vecMulVec,h]

theorem unit (ht : v ^ 2 + t ^ 2 = 1) : ‖(v:ℂ)+Complex.I*t‖ = 1 := by
  have he : ‖(v:ℂ)+Complex.I*t‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa [sq] using ht
  nlinarith only [he,norm_nonneg ((v:ℂ)+Complex.I*t)]

theorem output_eq (ht : v ^ 2 + t ^ 2 = 1) :
    output v t = channel v + t • phaseDerivative 1 := by
  have he := disk_affine v 1 t
  rw [one_mul,sub_self,zero_smul,one_smul,zero_add] at he
  rw [output,Reset.Testing.Diamond.normalize,gate_choi (unit ht),← he,scaled]
  norm_num [Q,← Complex.coe_smul]

theorem output_valid (ht : v ^ 2 + t ^ 2 = 1) : proc channelSpace (output v t) :=
  Reset.Testing.Diamond.channel_proc (unitary_channel _ (unitary (unit ht)))

theorem action {R : Type*} (A : Mat Q) (ρ : Mat (Q × R)) (i j : Q × R) :
    Block.Last.channel (scaled A) ρ i j = A i.1 j.1 * ρ i j := by
  simp [Block.Last.channel,scaled,embed,Q,ite_mul,Complex.real_smul]
  ring

theorem phase_action {R : Type*} (v t : ℝ) (ρ : Mat (Q × R)) (i j : R) :
    Block.Last.channel (phaseAt v 1 t) ρ (1,i) (0,j) =
      ((v:ℂ) * Complex.exp ((t:ℂ)*Complex.I)) * ρ (1,i) (0,j) := by
  rw [phaseAt_exp,action,one_mul]
  rfl

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
