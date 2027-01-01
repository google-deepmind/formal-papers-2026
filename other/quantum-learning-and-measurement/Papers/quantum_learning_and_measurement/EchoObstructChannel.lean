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

public import Papers.quantum_learning_and_measurement.EchoObstructTensor
public import Papers.quantum_learning_and_measurement.EchoObstructScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Lower bound for the actual n-copy half diamond distance

The simulator need only be complex linear on the Choi matrix and send
channels to channels.  In particular the argument does not need to assume
complete positivity of the simulator.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory

theorem echoChannel_disk {C : Mat (Fin 2 × Fin 2)} (hc : Channel C) :
    ‖C (0,0) (1,1)‖ ≤ 1 := by
  have h (i : Fin 2) : C (0,i) (0,i) + C (1,i) (1,i) = 1 := by
    have hh := congrArg (fun X : Mat (Fin 2) => X i i) hc.2
    simpa [QuantumLearning.CombFactor.traceOut, Fin.sum_univ_two] using hh
  have h0 : C (0,0) (0,0) ≤ 1 :=
    (le_add_of_nonneg_right hc.1.diag_nonneg).trans_eq (h 0)
  have h1 : C (1,1) (1,1) ≤ 1 :=
    (le_add_of_nonneg_left hc.1.diag_nonneg).trans_eq (h 1)
  have hdet := (hc.1.submatrix (fun b : Fin 2 => (b,b))).det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply] at hdet
  rw [← hc.1.isHermitian.apply (1,1) (0,0), Complex.star_def, Complex.mul_conj,
    sub_nonneg] at hdet
  have hh := hdet.trans (mul_le_mul_of_nonneg_left h1 hc.1.diag_nonneg)
  rw [mul_one] at hh
  have he := (Complex.le_def.mp (hh.trans h0)).1
  rw [Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at he
  apply le_of_sq_le_sq _ (by norm_num)
  simpa using he

/-- `echoChannelReadout` in lower bound for the actual n-copy half diamond distance. -/
def echoChannelReadout
    (F : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2 × Fin 2)) :
    Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ where
  toFun X := F X (0,0) (1,1)
  map_add' X Y := by simp
  map_smul' c X := by simp

theorem echoChannelLower {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n) {δ : ℝ} (hd : 0 ≤ δ)
    (F : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2 × Fin 2))
    (hf : ∀ C, Channel C → Channel (F C)) :
    ∃ s : ℝ, ‖echoZ s - 1‖ ≤ δ ∧
      min 1 ((n : ℝ)*((m : ℝ)*δ)^2) / 57624 ≤
        echoHalfDiamond (echoChannelCopies n (F (echoChoi (echoZ s ^ m))))
          (echoChannelCopies n (echoChoi (echoComm (((m / 4 : ℕ) : ℝ) * s)))) := by
  have hs : ‖echoChannelReadout F (echoChoi echoPauliZ)‖ ≤ 1 :=
    echoChannel_disk (hf _ (unitary_channel _ echoPauliZ_unitary))
  obtain ⟨s,hball,j,hj,he⟩ := echoChannelPowerLower hm hn hd _ hs
  have hc : Channel (F (echoChoi (echoZ s ^ m))) := by
    rw [echoZ_pow]
    exact hf _ (unitary_channel _ (echoZ_unitary _))
  exact ⟨s,hball,he.trans (echoPower_diamond hc (unitary_channel _ (echoComm_unitary _)) hj.2)⟩

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
