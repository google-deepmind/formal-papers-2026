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

public import Papers.quantum_learning_and_measurement.GateTetraOptimal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A partial swap without an auxiliary control system
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- Squared amplitude assigned to swapping the qutrits after the first
call. The run always executes the same three queries. -/
def w : ℝ := 160593069073757 / 501815990194176
/-- `direct` is given by `(Real.sqrt (1-w) : ℂ)`. -/
def direct : ℂ := (Real.sqrt (1-w) : ℂ)
/-- `rotated` is given by `Complex.I * (Real.sqrt w : ℂ)`. -/
def rotated : ℂ := Complex.I * (Real.sqrt w : ℂ)

/-- `exchange` is given by `Matrix.of fun i j => if i.swap = j then 1 else 0`. -/
def exchange : Mat Port := Matrix.of fun i j => if i.swap = j then 1 else 0
/-- `mix` is given by `direct • (1:Mat Port) + rotated • exchange`. -/
def mix : Mat Port := direct • (1:Mat Port) + rotated • exchange

lemma direct_real : star direct = direct := by
  rw [direct,Complex.star_def,Complex.conj_ofReal]

lemma rotated_imag : star rotated = -rotated := by
  rw [rotated,Complex.star_def,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul]

lemma direct_sq : direct^2 = (↑(1-w) : ℂ) := by
  rw [direct,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num [w])]

lemma rotated_sq : rotated^2 = -(w:ℂ) := by
  rw [rotated,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num [w])]
  ring

lemma exchange_star : exchangeᴴ = exchange := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [exchange,and_comm,eq_comm]

lemma exchange_square : exchange * exchange = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i.swap (Finset.mem_univ _)]
  · simp [exchange,Matrix.one_apply]
  intro k _ hk
  simp [exchange,Ne.symm hk]

theorem mixer : mixᴴ * mix = 1 := by
  have hr : direct*direct - rotated*rotated = 1 := by
    rw [← sq,← sq,direct_sq,rotated_sq]
    push_cast
    ring
  simp only [mix,conjTranspose_add,conjTranspose_smul,conjTranspose_one,
    direct_real,rotated_imag,exchange_star,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,exchange_square,smul_add,
        smul_smul,
    neg_mul,mul_comm rotated direct,neg_smul,smul_neg]
  have he := congrArg (fun x : ℂ => x • (1 : Mat Port)) hr
  simp only [sub_smul,one_smul] at he
  exact Eq.trans (by abel) he

end QuantumLearning.GateTetra.Herald
end

end Papers.quantum_learning_and_measurement
