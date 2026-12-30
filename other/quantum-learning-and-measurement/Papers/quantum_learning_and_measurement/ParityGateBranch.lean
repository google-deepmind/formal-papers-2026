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

public import Papers.quantum_learning_and_measurement.ParityGateMass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite decision trees with a recorded port order for every pair
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ} {L : Type} [Fintype L]

/-- Abbreviation for `Order n × Bool`. -/
abbrev Answer (n : ℕ) := Order n × Bool

/-- `announce` is given by `fun z => if z=g then Wᴴ*W else 0`. -/
def announce (g : Answer n) (W : Matrix L (ListSpace n) ℂ) : Panel n :=
  fun z => if z=g then Wᴴ*W else 0

/-- `accumulated` is given by `fun z => ∑ r, F r z`. -/
def accumulated {R : Type} [Fintype R] (F : R → Panel n) : Panel n :=
  fun z => ∑ r, F r z

/-- `remember` is given by `if k then d else Function.update d i side`. -/
def remember (d : Order n) (i : Fin n) (k side : Bool) :=
  if k then d else Function.update d i side

/-- The branch may select which pair to advance, how to read its first port
and how to transform every quantum memory retained from other pairs. -/
inductive Branch (n : ℕ) : {A : Type} → [Fintype A] → Stage (n := n) → Order n →
    Matrix A (ListSpace n) ℂ → Panel n → Prop where
  | finish {A : Type} [Fintype A] (d : Order n) (g : Bool) (W : Matrix A (ListSpace n) ℂ) :
      Branch n (fun _ => .both) d W (announce (d,g) W)
  | operate {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq A]
      {s : Stage (n:=n)} {d : Order n} {W : Matrix A (ListSpace n) ℂ}
      (K : R → Matrix B A ℂ) (hk : ∑ r, (K r)ᴴ*K r = 1) (F : R → Panel n)
      (continuations : ∀ r, Branch n s d (K r * W) (F r)) :
      Branch n s d W (accumulated F)
  | query {A : Type} [Fintype A] {s : Stage (n:=n)} {d : Order n}
      {W : Matrix (D × A) (ListSpace n) ℂ} {E : Panel n}
      (i : Fin n) (k side : Bool) (hi : s i = beforeCall k)
      (continuation : Branch n (Function.update s i (afterCall k)) (remember d i k side)
        (connect i k W) E) :
      Branch n s d W E

lemma branch_positive {s : Stage (n := n)} {d : Order n} {W : Matrix L (ListSpace n) ℂ}
    {E : Panel n} (h : Branch n s d W E) (z : Answer n) : (E z).PosSemidef := by
  induction h with
  | finish d g W =>
    unfold announce
    split
    · exact Matrix.posSemidef_conjTranspose_mul_self _
    · exact Matrix.PosSemidef.zero
  | operate _ _ _ _ ih =>
    exact Matrix.posSemidef_sum _ (fun r _ => ih r)
  | query _ _ _ _ _ ih => exact ih

/-- `rootWire` is given by `Matrix.of fun _ j => if j = (fun _ => ((0,0),(0,0))) then 1 else 0`.
-/
def rootWire (n : ℕ) : Matrix Unit (ListSpace n) ℂ :=
  Matrix.of fun _ j => if j = (fun _ => ((0,0),(0,0))) then 1 else 0

/-- `interleaved` is given by `Branch n (fun _ => .fresh) (fun _ => false) (rootWire n) E`. -/
def interleaved (E : Panel n) := Branch n (fun _ => .fresh) (fun _ => false) (rootWire n) E

lemma mass_start (c : ℂ) (Z : Fin n → Mat Space) (X : Fin n → Mat Port) :
    mass (rootWire n) (logbook c Z X (fun _ => .fresh)) = c^n := by
  simp [mass,Matrix.trace,Matrix.mul_apply,rootWire,logbook_empty]

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
