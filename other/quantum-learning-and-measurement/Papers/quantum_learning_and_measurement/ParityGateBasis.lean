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

public import Papers.quantum_learning_and_measurement.GateTetraInterleave

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A binary decision on a real, labelled qubit ensemble
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- Abbreviation for `Fin 2`. -/
abbrev D := Fin 2
/-- Abbreviation for `Mat D`. -/
abbrev G := Mat D
/-- Abbreviation for `D × D`. -/
abbrev Port := D × D
/-- Abbreviation for `Port × Port`. -/
abbrev Space := Port × Port
/-- Abbreviation for `Fin 8`. -/
abbrev Label := Fin 8
/-- Abbreviation for `Space → ℂ`. -/
abbrev KetPair := Space → ℂ

/-- `X` is given by `!![0,1;1,0]`. -/
def X : G := !![0,1;1,0]
/-- `Y` is given by `!![1,0;0,-1]`. -/
def Y : G := !![1,0;0,-1]
/-- `Z` is given by `!![0,-1;1,0]`. -/
def Z : G := !![0,-1;1,0]
/-- `τ` is given by `(Real.sqrt 2 : ℂ)/2`. -/
def τ : ℂ := (Real.sqrt 2 : ℂ)/2
/-- `P` is given by `τ • (X+Y)`. -/
def P : G := τ • (X+Y)
/-- `Q` is given by `τ • (X-Y)`. -/
def Q : G := τ • (X-Y)

/-- `pair` is given by `![(X,X),(Y,Y),(X,1),(1,X),(P,Q),(Q,P),(Y,Z),(Z,Y)]`. -/
def pair : Label → G × G := ![(X,X),(Y,Y),(X,1),(1,X),(P,Q),(Q,P),(Y,Z),(Z,Y)]
/-- `negBit` is given by `decide (4 ≤ i.val)`. -/
def negBit (i : Label) : Bool := decide (4 ≤ i.val)
/-- `sign` is given by `if negBit i then -1 else 1`. -/
def sign (i : Label) : ℝ := if negBit i then -1 else 1

lemma tau_square : τ^2 = 1/2 := by
  have he : (Real.sqrt 2:ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [τ,div_pow,he]
  norm_num

@[simp] lemma tau_real : star τ = τ := by simp [τ]

lemma gate_products :
    X*X = 1 ∧ Y*Y = 1 ∧ Z*Z = -1 ∧ X*Y = Z ∧ Y*X = -Z ∧ Y*Z = -X ∧ Z*Y = X := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,X,Y,Z,Matrix.one_apply]

lemma gate_stars : Xᴴ = X ∧ Yᴴ = Y ∧ Zᴴ = -Z := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.conjTranspose_apply,X,Y,Z]

lemma p_q :
    P*P = 1 ∧ Q*Q = 1 ∧ P*Q = -Z ∧ Q*P = Z := by
  obtain ⟨h₁,h₂,_,h₄,h₅,_,_⟩ := gate_products
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [P,Q,Matrix.smul_mul,Matrix.mul_smul,smul_smul] <;>
    rw [← pow_two,tau_square] <;>
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,h₁,h₂,h₄,h₅] <;>
    module

theorem unitary (i : Label) :
    (pair i).1ᴴ * (pair i).1 = 1 ∧ (pair i).2ᴴ * (pair i).2 = 1 := by
  obtain ⟨h₁,h₂,h₃,_,_,_,_⟩ := gate_products
  obtain ⟨hx,hy,hz⟩ := gate_stars
  have hp : Pᴴ = P := by rw [P,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,hx,hy,tau_real]
  have hq : Qᴴ = Q := by rw [Q,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,hx,hy,tau_real]
  fin_cases i <;> simp [pair,hx,hy,hz,hp,hq,h₁,h₂,h₃,p_q.1,p_q.2.1]

theorem commutation (i : Label) :
    (pair i).2 * (pair i).1 = if negBit i then -((pair i).1 * (pair i).2)
      else (pair i).1 * (pair i).2 := by
  obtain ⟨_,_,_,_,_,h₆,h₇⟩ := gate_products
  fin_cases i <;> norm_num [pair,negBit,p_q.2.2.1,p_q.2.2.2,h₆,h₇]

end QuantumLearning.SwitchParity


end

end Papers.quantum_learning_and_measurement
