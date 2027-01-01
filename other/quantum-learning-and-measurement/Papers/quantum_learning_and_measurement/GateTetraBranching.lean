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

public import Papers.quantum_learning_and_measurement.GateTetraMass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive effects from finite interleavings with a recorded choice of device
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

/-- `announce` is given by `fun z => if z=g then Wᴴ*W else 0`. -/
def announce (g : Answers n) (W : Matrix L (ListSpace n) ℂ) : Panel n :=
  fun z => if z=g then Wᴴ*W else 0

/-- `accumulated` is given by `fun z => ∑ r, F r z`. -/
def accumulated {R : Type} [Fintype R] (F : R → Panel n) : Panel n :=
  fun z => ∑ r, F r z

/-- A Kraus record can select the next device and all later laboratory operations.
Each natural number of levels can be enlarged with unused levels. -/
inductive Branch (n : ℕ) : {A : Type} → [Fintype A] → Stage (n := n) →
    Matrix A (ListSpace n) ℂ → Panel n → Prop where
  | finish {A : Type} [Fintype A] (g : Answers n) (W : Matrix A (ListSpace n) ℂ) :
      Branch n (fun _ => .both) W (announce g W)
  | operate {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq A]
      {s : Stage (n:=n)} {W : Matrix A (ListSpace n) ℂ}
      (K : R → Matrix B A ℂ) (hk : ∑ r, (K r)ᴴ*K r = 1) (F : R → Panel n)
      (continuations : ∀ r, Branch n s (K r * W) (F r)) :
      Branch n s W (accumulated F)
  | query {A : Type} [Fintype A] {s : Stage (n:=n)}
      {W : Matrix (D × A) (ListSpace n) ℂ} {E : Panel n}
      (i : Fin n) (k : Bool) (hi : s i = beforeCall k)
      (continuation : Branch n (Function.update s i (afterCall k)) (connect i k W) E) :
      Branch n s W E

lemma branch_positive {s : Stage (n := n)} {W : Matrix L (ListSpace n) ℂ}
    {E : Panel n} (h : Branch n s W E) (z : Answers n) : (E z).PosSemidef := by
  induction h with
  | finish g W =>
    unfold announce
    split
    · exact Matrix.posSemidef_conjTranspose_mul_self _
    · exact Matrix.PosSemidef.zero
  | operate _ _ _ _ ih =>
    exact Matrix.posSemidef_sum _ (fun r _ => ih r)
  | query _ _ _ _ ih => exact ih


lemma branch_mass {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding (Z j) (X j)) {s : Stage (n := n)}
    {W : Matrix L (ListSpace n) ℂ} {E : Panel n} (tree : Branch n s W E) :
    ((∑ g, E g) * Stream.tensor Z).trace = mass W (logbook Z X s) := by
  induction tree with
  | finish g W =>
    rw [logbook_full,mass_pair]
    simp [announce]
  | @operate A B R _ _ _ _ s W K hk F _ ih =>
    rw [← mass_split W (logbook Z X s) K hk]
    unfold accumulated
    rw [Finset.sum_comm,Matrix.sum_mul,Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => ih i
  | query i k hi _ ih => exact ih.trans (mass_after h _ i k hi _)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
