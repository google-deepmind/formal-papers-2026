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

public import Papers.quantum_learning_and_measurement.BudgetInterval

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Which probability changes when the call budget changes?

A list passes exactly when the number of mistakes is at most m.
A class specifies the laws a laboratory can realize at each cost.
The cost is a hard limit. The supremum need not be attained.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Pooled

variable {n : ℕ} {J : Type} [Fintype J]

/-- Abbreviation for `ℕ → Law n → Prop`. -/
abbrev Labs (n : ℕ) := ℕ → Law n → Prop

/-- `passValues` is given by `{a | ∃ q ≤ b, ∃ p, L q p ∧ within p m = a}`. -/
def passValues (L : Labs n) (b m : ℕ) : Set ℝ :=
  {a | ∃ q ≤ b, ∃ p, L q p ∧ within p m = a}

/-- `bestPass` is given by `sSup (passValues L b m)`. -/
def bestPass (L : Labs n) (b m : ℕ) : ℝ := sSup (passValues L b m)

/-- The lower bound needs one program and the ability to stop without calls.
The converse permits every pooled laboratory, including those receiving flags. -/
structure Tests (F : Substitution n J) (L : Labs n) : Prop where
  /-- `Tests.pooled` has type `∀ q p, L q p → Run q p`. -/
  pooled : ∀ q p, L q p → Run q p
  /-- `Tests.free` has type `∃ p, L 0 p ∧ implements F (.reply (fun _ => 0)) p`. -/
  free : ∃ p, L 0 p ∧ implements F (.reply (fun _ => 0)) p
  /-- `Tests.reads` has type `∃ p, L (2*n+10000) p ∧ implements F (readList admissible242 n
  10000) p`. -/
  reads : ∃ p, L (2*n+10000) p ∧ implements F (readList admissible242 n 10000) p

variable {F : Substitution n J} {L : Labs n}

theorem Tests.nonempty (h : Tests F L) (b m : ℕ) :
    (passValues L b m).Nonempty := by
  obtain ⟨p,hp,_⟩ := h.free
  exact ⟨_,0,Nat.zero_le b,p,hp,rfl⟩

theorem Tests.range (h : Tests F L) (b m : ℕ) :
    passValues L b m ⊆ Set.Icc (0:ℝ) 1 := by
  rintro a ⟨q,_,p,hp,rfl⟩
  exact pass_normalized (h.pooled q p hp) m

theorem Tests.le_best (h : Tests F L) (m : ℕ) {q b : ℕ} (hb : q ≤ b)
    {p : Law n} (hp : L q p) : within p m ≤ bestPass L b m := by
  have ub : BddAbove (passValues L b m) :=
    ⟨1,fun _ hx => (h.range b m hx).2⟩
  exact le_csSup ub ⟨q,hb,p,hp,rfl⟩

theorem Tests.best_le (h : Tests F L) {b m : ℕ} {r : ℝ}
    (hu : ∀ q ≤ b, ∀ p, Run (n := n) q p → within p m ≤ r) :
    bestPass L b m ≤ r := by
  apply csSup_le (h.nonempty b m)
  rintro a ⟨q,hq,p,hp,rfl⟩
  exact hu q hq p (h.pooled q p hp)

theorem Tests.monotone (h : Tests F L) (m : ℕ) :
    Monotone (fun b => bestPass L b m) := by
  intro b b' hb
  apply csSup_le (h.nonempty b m)
  rintro a ⟨q,hq,p,hp,rfl⟩
  exact h.le_best m (hq.trans hb) hp

theorem Tests.unit (h : Tests F L) (b m : ℕ) :
    bestPass L b m ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨p,hp,_⟩ := h.free
  exact ⟨(pass_normalized (h.pooled 0 p hp) m).1.trans (h.le_best m (Nat.zero_le b) hp),
    h.best_le fun _ _ _ hp => (pass_normalized hp _).2⟩

/-- `programClass` is given by `fun q p => Run q p ∧ ∃ c, Circuit.fits emptyHold c q ∧ implements
F c p`. -/
def programClass (F : Substitution n J) : Labs n := fun q p =>
  Run q p ∧ ∃ c, Circuit.fits emptyHold c q ∧ implements F c p

theorem program_class_tests (F : Substitution n J) : Tests F (programClass F) := by
  refine ⟨fun _ _ h => h.1,?_,?_⟩
  · let C : Circuit n (Answers n) := .reply (fun _ => 0)
    have h : Circuit.fits emptyHold C 0 := Nat.le_refl _
    obtain ⟨p,hp,he⟩ := implement F C h
    exact ⟨p,⟨hp,C,h,he⟩,he⟩
  · obtain ⟨p,hp,he⟩ := implement F _ (read_fits admissible242 n 10000)
    exact ⟨p,⟨hp,_,read_fits admissible242 n 10000,he⟩,he⟩

theorem pooled_tests (F : Substitution n J) : Tests F Run := by
  have h := program_class_tests F
  obtain ⟨p,hp,hp0⟩ := h.free
  obtain ⟨r,hr,he⟩ := h.reads
  exact ⟨fun _ _ hp => hp,⟨p,hp.1,hp0⟩,⟨r,hr.1,he⟩⟩

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
