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

public import Papers.quantum_learning_and_measurement.PhaseBranches

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Qubit controlled interaction and the reduced channel

Fix two arms of a purified tester. The output and the inaccessible
environment are discarded together. On the retained qubit the Kraus
matrices are diagonal, with one diagonal entry from each arm. A single
copy then multiplies the lower coherence by the overlap of those vectors.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate


/-- Abbreviation for `Phase.Mat Bool`. -/
abbrev Qub := Phase.Mat Bool

variable {E : Type} [Fintype E]

/-- `overlapEntry` is given by `∑ k, conj (A i k) * A j k`. -/
def overlapEntry (A : Bool → E → ℂ) (i j : Bool) : ℂ :=
  ∑ k, conj (A i k) * A j k

theorem overlapEntry_adj (A : Bool → E → ℂ) (i j : Bool) :
    overlapEntry A j i = conj (overlapEntry A i j) := by
  simp [overlapEntry,mul_comm]

/-- `UnitArms` is given by `∀ i, overlapEntry A i i = 1`. -/
def UnitArms (A : Bool → E → ℂ) : Prop := ∀ i, overlapEntry A i i = 1

/-- `controlled` is given by `diagonal (fun i => A i e)`. -/
def controlled (A : Bool → E → ℂ) (e : E) : Qub :=
  diagonal (fun i => A i e)

variable {A : Bool → E → ℂ}

theorem controlled_isometry (ha : UnitArms A) :
    ∑ e, (controlled A e)ᴴ * controlled A e = (1 : Qub) := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst j
    simpa [controlled, Matrix.mul_apply, diagonal_apply, overlapEntry, Complex.star_def] using ha i
  · simp [controlled, Matrix.mul_apply, diagonal_apply, h]

/-- `applyControl` is given by `∑ e, controlled A e * ρ * (controlled A e)ᴴ`. -/
def applyControl (A : Bool → E → ℂ) (ρ : Qub) : Qub :=
  ∑ e, controlled A e * ρ * (controlled A e)ᴴ

theorem applyControl_entry (A : Bool → E → ℂ) (ρ : Qub) (i j : Bool) :
    applyControl A ρ i j = overlapEntry A j i * ρ i j := by
  rw [applyControl,Matrix.sum_apply,overlapEntry,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp [controlled, Matrix.mul_apply, diagonal_apply]
  ring

/-- A balanced qubit with lower off-diagonal element w/2. -/
def fringe (w : ℂ) : Qub :=
  Matrix.of fun i j => (if i = j then 1 else if i then w else conj w) / 2

theorem control_step (ha : UnitArms A) (w : ℂ) :
    applyControl A (fringe w) = fringe (overlapEntry A false true * w) := by
  ext i j
  rw [applyControl_entry]
  cases i <;> cases j <;>
    simp [fringe,ha _,overlapEntry_adj A false true] <;> ring

/-- `repeatControl` in qubit controlled interaction and the reduced channel. -/
def repeatControl (A : Bool → E → ℂ) : ℕ → Qub
  | 0 => fringe 1
  | m + 1 => applyControl A (repeatControl A m)

theorem repeatControl_eq (ha : UnitArms A) (M : ℕ) :
    repeatControl A M = fringe (overlapEntry A false true ^ M) := by
  induction M with
  | zero => simp [repeatControl]
  | succ m ih => rw [repeatControl,ih,control_step ha,pow_succ']

variable {P : List Port}

/-- Abbreviation for `history P × Twin (history P)`. -/
abbrev Env (P : List Port) := history P × Twin (history P)

/-- `Arm.vector` is given by `a.state c z e.2 e.1`. -/
def Arm.vector (a : Arm P) (c : Circuit P) (z : ℂ) (e : Env P) : ℂ :=
  a.state c z e.2 e.1

/-- `branchPair` in qubit controlled interaction and the reduced channel. -/
def branchPair (a b : Arm P) (c : Circuit P) (z : ℂ) : Bool → Env P → ℂ
  | false => a.vector c z
  | true => b.vector c z

theorem branchOverlap (a b : Arm P) (c : Circuit P) (z : ℂ) :
    overlapEntry (branchPair a b c z) false true = overlap (a.state c z) (b.state c z) := by
  rw [overlapEntry,Fintype.sum_prod_type,overlap_sum]
  rfl

theorem branchUnit (a b : Arm P) {c : Circuit P} {z : ℂ} (hc : c.ValidAt z) :
    UnitArms (branchPair a b c z) := by
  intro i
  rw [overlapEntry,Fintype.sum_prod_type]
  cases i
  · simpa only [overlap_sum,branchPair,Arm.vector,Complex.star_def] using a.unit hc
  · simpa only [overlap_sum,branchPair,Arm.vector,Complex.star_def] using b.unit hc

theorem branchControl {a b : Arm P} {Z : Sq P ℂ}
    (he : a.wiresᴴ * b.wires = (outputDim P : ℂ) • Z)
    {c : Circuit P} {z : ℂ} (hc : c.ValidAt z) (M : ℕ) :
    repeatControl (branchPair a b c z) M = fringe (trace (c.scaled z * Z) ^ M) := by
  rw [repeatControl_eq (branchUnit _ _ hc),branchOverlap,Arm.coherence he]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
