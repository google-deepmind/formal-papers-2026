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

public import Papers.quantum_learning_and_measurement.ParityGateDyad

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The signed pair average of the eight labelled gate choices
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- `contrast` is given by `(1/8 : ℂ) • ∑ i : Label, (sign i : ℂ) • chan i`. -/
def contrast : Mat Space := (1/8 : ℂ) • ∑ i : Label, (sign i : ℂ) • chan i
/-- `mixed` is given by `(1/8 : ℂ) • ∑ i : Label, chan i`. -/
def mixed : Mat Space := (1/8 : ℂ) • ∑ i : Label, chan i

/-- `raysP` is given by `ket X X + ket Y Y`. -/
def raysP := ket X X + ket Y Y
/-- `raysM` is given by `ket X Y - ket Y X`. -/
def raysM := ket X Y - ket Y X
/-- `xi` is given by `ket X 1`. -/
def xi := ket X 1
/-- `yz` is given by `ket Y Z`. -/
def yz := ket Y Z
/-- `ix` is given by `ket 1 X`. -/
def ix := ket 1 X
/-- `zy` is given by `ket Z Y`. -/
def zy := ket Z Y

lemma signed_table : contrast = (1/8 : ℂ) •
    (pureChoi (ket X X)+pureChoi (ket Y Y)+pureChoi xi+pureChoi ix-
      (pureChoi (ket P Q)+pureChoi (ket Q P))-pureChoi yz-pureChoi zy) := by
  unfold contrast
  congr 1
  rw [show (Finset.univ : Finset Label) = {0,1,2,3,4,5,6,7} by decide]
  norm_num [sign,negBit,chan,signal,pair,ix,xi,zy,yz]
  abel

theorem signed_dyads :
    contrast = (1/8:ℂ) • ((1/2:ℂ) • pureChoi raysP - (1/2:ℂ) • pureChoi raysM +
      pureChoi xi - pureChoi yz + pureChoi ix - pureChoi zy) := by
  rw [signed_table,pq_dyads,raysP,raysM,add_outer,sub_outer]
  module

/-- `transposePort` is given by `![0,1,3,2,5,4,7,6] i`. -/
def transposePort (i : Label) : Label := ![0,1,3,2,5,4,7,6] i

lemma exchange : Function.Involutive transposePort := by intro i; fin_cases i <;> rfl

lemma oppositeNames : ∀ i, pair (transposePort i) = (pair i).swap ∧
    negBit (transposePort i) = negBit i := by
  intro i
  fin_cases i <;> exact ⟨rfl,rfl⟩

end QuantumLearning.SwitchParity


end

end Papers.quantum_learning_and_measurement
