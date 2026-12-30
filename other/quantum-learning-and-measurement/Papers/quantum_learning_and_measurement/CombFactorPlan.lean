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

public import Papers.quantum_learning_and_measurement.CombFactorFlags

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compiling every turn of an analytic device

A plan fixes all common isometries, pulse directions and auxiliary
directions. Only the real cutoff changes along its sequence of devices.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder

variable {P : List Port} {G : Register} {κ : ℝ} {c : Circuit P}

/-- Abbreviation for `PulseGate (p.input × history P) (p.output × history (p :: P))`. -/
abbrev TurnProgram (p : Port) (P : List Port) :=
  PulseGate (p.input × history P) (p.output × history (p :: P))

/-- Plan in compiling every turn of an analytic device. -/
inductive Plan (κ : ℝ) : {P : List Port} → Circuit P → Type 1 where
  | start : Plan κ .start
  | add {P : List Port} {p : Port} {pre : Circuit P} {U : Gate p P}
      (old : Plan κ pre) (g : TurnProgram p P) (h : g.Implements κ U)
      (aux : p.output × history (p :: P)) : Plan κ (.add p pre U)

theorem history_nonempty (P : List Port) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    Nonempty (history P) := by
  induction P with
  | nil => exact ⟨()⟩
  | cons p P ih =>
    change Fintype.card p.input * inputDim P ≠ 0 at ha
    change Fintype.card p.output * outputDim P ≠ 0 at ho
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp ha).1)
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp ho).1)
    obtain ⟨r⟩ := ih (mul_ne_zero_iff.mp ha).2 (mul_ne_zero_iff.mp ho).2
    exact ⟨b,a,r⟩

theorem compile (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hc : c.Inner) :
    Nonempty (Plan κ c) := by
  induction c with
  | start => exact ⟨.start⟩
  | @add P p pre U ih =>
    obtain ⟨r⟩ := history_nonempty (p :: P) ha ho
    change Fintype.card p.input * inputDim P ≠ 0 at ha
    change Fintype.card p.output * outputDim P ≠ 0 at ho
    rw [Circuit.Inner] at hc
    obtain ⟨old⟩ := ih (mul_ne_zero_iff.mp ha).2 (mul_ne_zero_iff.mp ho).2 hc.1
    obtain ⟨g, hg⟩ := compile_gate hk hc.2.1 hc.2.2
    exact ⟨Plan.add old g hg (r.1, r)⟩

/-- `PulseGate.cut` is given by `⟨g, b, n, Nat.cast_nonneg _⟩`. -/
def PulseGate.cut {A B : Type} [Fintype A] [Fintype B] (g : PulseGate A B) (b : B)
    (n : ℕ) : LiveGate A B :=
  ⟨g, b, n, Nat.cast_nonneg _⟩

/-- `Plan.build` in compiling every turn of an analytic device. -/
def Plan.build : {P : List Port} → {c : Circuit P} → Plan κ c → ℕ → Apparatus P
  | _, _, .start, _ => .start
  | _, _, .add old g _ b, n => .add _ (old.build n) (g.cut b n)

theorem PulseGate.Implements.rest {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {g : PulseGate A B} {U : ℂ → Matrix B A ℂ}
    (h : g.Implements κ U) (b : B) (n : ℕ) :
    (g.cut b n).branch κ false 1 = U 1 := by
  ext i j
  rw [LiveGate.branch_reference, show (g.cut b n).program = g from rfl,
    h.reference, act_basisKet]
  rfl

theorem Plan.rest_eq (q : Plan κ c) (n : ℕ) :
    ((q.build n).rest κ).amplitude 1 = c.amplitude 1 := by
  induction q with
  | start => rfl
  | add old g h b ih =>
    simp only [build, Apparatus.rest, Circuit.amplitude, ih, h.rest b n]

theorem Plan.tester_reference (q : Plan κ c) (n : ℕ) (t : Tester P G) :
    t.run ((q.build n).rest κ) 1 = t.run c 1 := by
  rw [t.run_eq, t.run_eq, q.rest_eq]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
