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

public import Papers.quantum_learning_and_measurement.ParityGateAction
public import Papers.quantum_learning_and_measurement.ParityGateSpare
public import Papers.quantum_learning_and_measurement.ParityGateDistribution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Assignment-specific chronological inputs and normalization at a stopping node
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ}

/-- `box` is given by `pureChoi (wire (if k then (pair i).2 else (pair i).1))`. -/
def box (i : Label) (k : Bool) := pureChoi (wire (if k then (pair i).2 else (pair i).1))

/-- `slots` is given by `fun i k => box (orient (d i) (a i)) k`. -/
def slots (a : Assignment n) (d : Order n) : Slots n :=
  fun i k => box (orient (d i) (a i)) k

lemma pair_choi (i : Label) : box i false ⊗ₖ box i true = chan i := by
  ext u v
  simp only [box,chan,signal,ket,pureChoi,cross_apply,kroneckerMap_apply,
    ite_true,ite_false,Bool.false_eq_true,star_mul]
  ring

lemma slot_inputs (a : Assignment n) (d : Order n) :
    productCalls (slots a d) = selected (fun i k => chan (orient k (a i))) d := by
  funext i
  exact pair_choi _

lemma slot_equal (a : Assignment n) (d : Order n) (s : Stage (n := n)) :
    slotLog (slots a d) s = logbook 1 (selected (fun i k => chan (orient k (a i))) d)
      (selected (fun i k => pureChoi (wire (pair (orient k (a i))).1)) d) s := by
  rw [slotLog,slot_inputs]
  rfl

lemma past_states (a : Assignment n) (d : Order n) (s : Stage (n := n))
    (i : Fin n) (k side : Bool) (hi : s i = beforeCall k) :
    slotLog (slots a (remember d i k side)) s = slotLog (slots a d) s := by
  rw [slot_equal,slot_equal,unchanged_past s d i k side hi]

variable {L M : Type} [Fintype L] [Fintype M]

lemma accounting (a : Assignment n) {s : Stage (n := n)} {d : Order n}
    {W : Matrix L (ListSpace n) ℂ} {E : Panel n} (h : Branch n s d W E) :
    (∑ t : Answer n, (E t * gates a t.1).trace) = (bulk (slots a d) s W).trace := by
  rw [bulk,slot_equal]
  exact branch_mass (Z:=fun i k => chan (orient k (a i)))
    (X:=fun i k => pureChoi (wire (pair (orient k (a i))).1))
    (fun i k => labelled_trace (orient k (a i))) h

omit [Fintype M] in
lemma at_control (K : Matrix M L ℂ) (s : Stage (n := n)) (W : Matrix L (ListSpace n) ℂ)
    (b : Slots n) :
    bulk b s (K*W) = K * bulk b s W * Kᴴ := by
  simp only [bulk,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
