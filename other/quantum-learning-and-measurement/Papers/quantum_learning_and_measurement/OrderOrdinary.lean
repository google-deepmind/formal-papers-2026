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

public import Papers.quantum_learning_and_measurement.OrderRecord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ordinary product Choi labels in output and input order
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



/-- Abbreviation for `n × n`. -/
abbrev Socket (n : Type) := n × n
/-- Abbreviation for `Mat (Socket Bit)`. -/
abbrev Device := Mat (Socket Bit)
/-- Abbreviation for `Socket Ix`. -/
abbrev Triple := Socket Ix
/-- Abbreviation for `Socket PairIx`. -/
abbrev DoublePin := Socket PairIx

/-- `TP` is given by `∀ i j, ∑ a, G (a,i) (a,j) = if i = j then 1 else 0`. -/
def TP {n : Type} [Fintype n] [DecidableEq n] (G : Mat (Socket n)) :=
  ∀ i j, ∑ a, G (a,i) (a,j) = if i = j then 1 else 0

/-- `Fits` is given by `G.PosSemidef ∧ TP G`. -/
def Fits {n : Type} [Fintype n] [DecidableEq n] (G : Mat (Socket n)) : Prop :=
  G.PosSemidef ∧ TP G

/-- `ports` is given by `(f u.1,f u.2)`. -/
def ports {n : Type} (f : n → Bit) (u : Socket n) : Socket Bit := (f u.1,f u.2)

/-- `tensor3` is given by `Matrix.of fun i j => X (ports high i) (ports high j) * Y (ports mid i)
(ports mid j) * Z (ports low i) (ports low j)`. -/
def tensor3 (X Y Z : Device) : Mat Triple := Matrix.of fun i j =>
  X (ports high i) (ports high j) * Y (ports mid i) (ports mid j) * Z (ports low i) (ports low j)

/-- `tensor2` is given by `Matrix.of fun i j => X (ports topBit i) (ports topBit j) * Y (ports
botBit i) (ports botBit j)`. -/
def tensor2 (X Y : Device) : Mat DoublePin := Matrix.of fun i j =>
  X (ports topBit i) (ports topBit j) * Y (ports botBit i) (ports botBit j)

theorem tp_ordinary {n : Type} [Fintype n] [DecidableEq n] (M : Mat n)
    (d : ∀ i, M i i = 1) : TP (ordinary M) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp [basis_choi,d]
  · have g (a : n) : ¬(a = i ∧ a = j) := fun e => h (e.1.symm.trans e.2)
    simp [basis_choi,g,h]

theorem physical_qubit {x : ℂ} (h : ‖x‖ ≤ 1) : Fits (ordinary (qubit x)) := by
  obtain ⟨A,ha⟩ := phase_noise h
  let K : Mat Bit := Matrix.of fun i j => A j i
  have e : qubit x = K * Kᴴ := by
    ext i j
    exact (ha i j).symm
  refine ⟨?_,tp_ordinary _ (qubit_diag x)⟩
  rw [ordinary,e]
  exact (posSemidef_self_mul_conjTranspose K).mul_mul_conjTranspose_same _

theorem edge_id (i j : Ix) : high i = high j ∧ mid i = mid j ∧ low i = low j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem product_choi (x y z : ℂ) :
    tensor3 (ordinary (qubit x)) (ordinary (qubit y)) (ordinary (qubit z)) =
      ordinary (state3 x y z) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [basis_choi, tensor3, Matrix.of_apply,ports,state3,ite_mul,zero_mul,mul_ite,
    mul_zero,← ite_and]
  congr 1
  simp only [← edge_id i k, ← edge_id j l]
  apply propext
  tauto

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
