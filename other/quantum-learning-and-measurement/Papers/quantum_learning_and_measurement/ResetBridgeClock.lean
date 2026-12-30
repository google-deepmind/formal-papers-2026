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

public import Papers.quantum_learning_and_measurement.ResetBridgeContrastPrice
public import Papers.quantum_learning_and_measurement.GuardedPhaseLaw
public import Papers.quantum_learning_and_measurement.GuardedPhaseArms

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A noiseless phase process and its centered amplitude
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


open QuantumLearning.GuardedPhase Phase.UnitaryMemory
namespace Precision.Clock

variable {M : ℕ} {L : Set (List ℕ)} {t : ℝ}


/-- `spin` is given by `Complex.exp ((t:ℂ)*Complex.I)`. -/
def spin (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
/-- `gate` is given by `diagonal ![1,spin t]`. -/
def gate (t : ℝ) : Mat Q := diagonal ![1,spin t]
/-- `X` is given by `scaled (correlation (spin t))`. -/
def X (t : ℝ) := scaled (correlation (spin t))
/-- `slope` is given by `!![0,-Complex.I*conj (spin t); Complex.I*spin t,0]`. -/
def slope (t : ℝ) : Mat Q := !![0,-Complex.I*conj (spin t); Complex.I*spin t,0]
/-- `D` is given by `scaled (slope t)`. -/
def D (t : ℝ) := scaled (slope t)

/-- `a` is given by `!![1,0; spin t,0]`. -/
def a (t : ℝ) : Mat Q := !![1,0; spin t,0]
/-- `b` is given by `!![-Complex.I/2,0; Complex.I*spin t/2,0]`. -/
def b (t : ℝ) : Mat Q := !![-Complex.I/2,0; Complex.I*spin t/2,0]
/-- `U` is given by `scaledAmp (a t)`. -/
def U (t : ℝ) := scaledAmp (a t)
/-- `W` is given by `scaledAmp (b t)`. -/
def W (t : ℝ) := scaledAmp (b t)

lemma norm_spin (t : ℝ) : ‖spin t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma spin_conj (t : ℝ) : spin t * conj (spin t) = 1 := by
  rw [Complex.mul_conj',norm_spin]
  norm_num

theorem gate_unitary (t : ℝ) : (gate t)ᴴ * gate t = 1 := by
  have hh : conj (spin t)*spin t = 1 := (mul_comm _ _).trans (spin_conj t)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gate,Matrix.mul_apply,Fin.sum_univ_two,hh]

theorem gate_process (t : ℝ) : X t = (2:ℝ) • choiOp (gate t) := by
  unfold X GuardedPhase.scaled
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [embed,correlation,choiOp,vecMulVec_apply,choiKet,gate,spin_conj]

theorem valid (t : ℝ) : proc channelSpace (X t) := disk_proc (norm_spin t).le

theorem amplitude (t : ℝ) : X t = U t * (U t)ᴴ := by
  rw [X,U,scaled_overlap]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a,correlation,Matrix.mul_apply,Fin.sum_univ_two,spin_conj]

theorem centered (t : ℝ) : D t = W t * (U t)ᴴ + U t * (W t)ᴴ := by
  rw [D,U,W,scaled_overlap,scaled_overlap,← scaled_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    norm_num [a,b,slope] <;> ring

theorem energy (t : ℝ) :
    W t * (W t)ᴴ = (1/4:ℝ) • scaled (correlation (-spin t)) := by
  rw [W,scaled_overlap,← scaled_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
    norm_num [b,correlation,Complex.real_smul] <;> ring_nf <;>
    simp [Complex.I_sq,spin_conj] <;> ring

end Precision.Clock
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
