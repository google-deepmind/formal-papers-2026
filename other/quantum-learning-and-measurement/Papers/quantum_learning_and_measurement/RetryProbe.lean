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

public import Papers.quantum_learning_and_measurement.RetryOperators

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Query twice, measure, and call once more only on one outcome

The Boolean records whether the instrument requested the third call.
At zero reserve the program can return any label on that branch. The
lower bound later assigns it zero credit.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

/-- Abbreviation for `Bool × Label`. -/
abbrev Reply := Bool × Label
variable {n : ℕ} {J : Type} [Fintype J]

/-- `announce` is given by `.reply (late,j.getD 0)`. -/
def announce (late : Bool) (j : Option Label) : Circuit n Reply :=
  .reply (late,j.getD 0)

/-- `lateCall` is given by `if allowed then .ask i 2 (.perform endRead end_complete (announce
true)) else .reply (true,0)`. -/
def lateCall (i : Fin n) (allowed : Bool) : Circuit n Reply :=
  if allowed then .ask i 2 (.perform endRead end_complete (announce true))
  else .reply (true,0)

/-- `follow` in the companion construction. -/
def follow (i : Fin n) (allowed : Bool) : Option (Option Label) → Circuit n Reply
  | none => lateCall i allowed
  | some j => announce false j

/-- `splitGate` is given by `.perform (splitRead k) (split_complete hk) (follow i allowed)`. -/
def splitGate {k : ℝ} (hk : w k < x) (i : Fin n) (allowed : Bool) : Circuit n Reply :=
  .perform (splitRead k) (split_complete hk) (follow i allowed)

/-- `pulse` is given by `fun _ => step`. -/
def pulse : Unit → Op := fun _ => step

lemma pulse_ok : valid pulse := by simp only [valid,Fintype.sum_unique,pulse,step_valid]

/-- `probe` is given by `.ask i 0 (.perform pulse pulse_ok (fun _ => .ask i 1 (splitGate hk i
allowed)))`. -/
def probe {k : ℝ} (hk : w k < x) (i : Fin n) (allowed : Bool) : Circuit n Reply :=
  .ask i 0 (.perform pulse pulse_ok (fun _ => .ask i 1 (splitGate hk i allowed)))

/-- `remains` is given by `if a.1 then r-1 else r`. -/
def remains (r : ℕ) (a : Reply) : ℕ := if a.1 then r-1 else r

/-- The held allowance is available to the rest of the list on each branch. -/
lemma probe_budget {k : ℝ} (hk : w k < x) (i : Fin n) (r q : ℕ) :
    Circuit.fits (fun a => q + remains r a) (probe hk i (decide (0 < r))) (2+q+r) := by
  rw [probe,Circuit.fits]
  refine ⟨by omega,?_⟩
  intro u
  rw [Circuit.fits]
  refine ⟨by omega,?_⟩
  intro j
  cases j with
  | none =>
    cases r with
    | zero => simp [follow,lateCall,Circuit.fits,remains]
    | succ r =>
      simp only [follow,lateCall,Nat.zero_lt_succ,decide_true,ite_true,Circuit.fits]
      refine ⟨by omega,fun j => ?_⟩
      simp only [announce,Circuit.fits,remains,ite_true]
      omega
  | some j =>
    simp only [follow,announce,Circuit.fits,remains,Bool.false_eq_true,ite_false]
    omega

lemma probe_fits {k : ℝ} (hk : w k < x) (i : Fin n) :
    Circuit.fits (remains 1) (probe hk i true) 3 := by
  simpa using probe_budget hk i 1 0

namespace Circuit

lemma val_eqOn {A : Type} (F : Substitution n J) (p : ℝ) (z : Answers n)
    (i : Fin n) (v : Ket) (B C : Circuit n A) (f : A → ℝ) (t : Fin 3)
    (h : ∀ u, val F p z B u f = val F p z C u f) :
    val F p z (.ask i t B) v f = val F p z (.ask i t C) v f := by
  simp only [val,h]

end Circuit

variable (F : Substitution n J) (p : ℝ) (z : Answers n)

lemma late_zero (i : Fin n) (v : Ket) {f : Reply → ℝ} (h : ∀ j, f (true, j) = 0) :
    Circuit.val F p z (lateCall i false) v f = Circuit.val F p z (lateCall i true) v f := by
  simp [lateCall,Circuit.val,announce,h]

lemma probe_zero {k : ℝ} (hk : w k < x) (i : Fin n) (v : Ket)
    {f : Reply → ℝ} (h : ∀ j, f (true, j) = 0) :
    Circuit.val F p z (probe hk i false) v f =
    Circuit.val F p z (probe hk i true) v f := by
  rw [probe,probe]
  apply Circuit.val_eqOn
  intro u
  rw [Circuit.val,Circuit.val,Fintype.sum_unique,Fintype.sum_unique]
  apply Circuit.val_eqOn
  intro a
  rw [splitGate,splitGate,Circuit.val,Circuit.val]
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | none => exact late_zero F p z i _ h
  | some _ => rfl

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
