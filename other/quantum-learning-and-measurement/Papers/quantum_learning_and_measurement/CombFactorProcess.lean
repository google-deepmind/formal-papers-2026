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

public import Papers.quantum_learning_and_measurement.CombFactorBudget

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Arbitrary finite-memory sequences of physical updates

There is no bond dimension restriction tying device memory to the number
of port histories. All private device systems are retained through the
last turn. Their final labels are the columns of the Choi amplitude.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

/-- Process in arbitrary finite-memory sequences of physical updates. -/
inductive Process : List Port → Register → Type 1 where
  | start : Process [] trivialReg
  | add {P : List Port} {R : Register} (p : Port) (D : Register)
      (pre : Process P R) (u : Update (p.input × R) (p.output × D)) :
      Process (p :: P) D

/-- `Process.Valid` in arbitrary finite-memory sequences of physical updates. -/
def Process.Valid : {P : List Port} → {R : Register} → Process P R → Prop
  | _, _, .start => True
  | _, _, .add _ _ pre u => pre.Valid ∧ u.Valid

/-- `Process.active` in arbitrary finite-memory sequences of physical updates. -/
def Process.active : {P : List Port} → {R : Register} → Process P R →
    ℂ → Matrix (history P) R ℂ
  | _, _, .start => fun _ => 1
  | _, _, .add _ _ pre u => fun z => assemble (pre.active z) (u.active z)

/-- `Process.rest` in arbitrary finite-memory sequences of physical updates. -/
def Process.rest : {P : List Port} → {R : Register} → Process P R → Matrix (history P) R ℂ
  | _, _, .start => 1
  | _, _, .add _ _ pre u => assemble pre.rest u.rest

/-- `Process.output` is given by `if z = 1 then d.rest else d.active (edge (frequency κ z))`. -/
def Process.output (d : Process P R) (κ : ℝ) (z : ℂ) : Matrix (history P) R ℂ :=
  if z = 1 then d.rest else d.active (edge (frequency κ z))

/-- `Process.response` in arbitrary finite-memory sequences of physical updates. -/
def Process.response (κ : ℝ) : {P : List Port} → {R : Register} → Process P R → Response P
  | _, _, .start => .start
  | _, _, .add p D pre u => .add p (pre.response κ) (fun z =>
      (Process.add p D pre u).output κ z * ((Process.add p D pre u).output κ z)ᴴ)

theorem Process.response_top (d : Process P R) (κ : ℝ) (z : ℂ) :
    (d.response κ).top z = d.output κ z * (d.output κ z)ᴴ := by
  cases d with
  | start => simp [response, output, rest, active, Response.top]
  | add => rfl

theorem Process.at_reference (d : Process P R) (κ : ℝ) :
    d.output κ 1 = d.rest := by rw [output, ite_eq_left rfl]

theorem Process.at_edge (d : Process P R) (hk : 0 < κ) (x : ℝ) :
    d.output κ (cayley κ x) = d.active (edge x) := by
  rw [output, ite_eq_right (cayley_ne_one hk x), frequency_cayley hk]

variable {d : Process P R}

theorem Process.Valid.causal (h : d.Valid) (κ : ℝ) : (d.response κ).Causal := by
  induction d with
  | start => trivial
  | add p D pre u ih =>
    rw [Process.Valid] at h
    refine ⟨ih h.1, ?_⟩
    intro z _
    rw [pre.response_top]
    by_cases hz : z = 1
    · simp only [output, hz, rest]
      exact assemble_causal _ _ h.2.reference
    · simp only [output, ite_eq_right hz, active]
      exact assemble_causal _ _ (h.2.isometry _)

/-- `Tester.signal` is given by `t.wires * d.active z`. -/
def Tester.signal (t : Tester P G) (d : Process P R) (z : ℂ) :
    Matrix G R ℂ := t.wires * d.active z

/-- `Tester.standby` is given by `t.wires * d.rest`. -/
def Tester.standby (t : Tester P G) (d : Process P R) :
    Matrix G R ℂ := t.wires * d.rest

/-- Sum of physical reference charges, each on the incoming columns
obtained by contracting the earlier responses and tester isometries. -/
def Tester.spend : {P : List Port} → {G R : Register} →
    Tester P G → Process P R → ℝ
  | _, _, _, .start, .start => 0
  | _, _, _, .add _ _ old T _, .add _ _ pre u =>
      old.spend pre + ∑ i, u.charge (ketColumn (incoming T (old.standby pre)) i)

theorem Tester.potential_bound (t : Tester P G) (h : d.Valid) {y : ℝ} (hy : 0 < y) :
    arrayPotential y (t.signal d y) (t.standby d) ≤ -(y/2) + t.spend d := by
  induction t generalizing R with
  | start =>
    cases d
    simp [signal, standby, spend, Process.active, Process.rest, wires, arrayPotential, overlap,
      trace_one, trivialReg]
  | add p E old T ht ih =>
    cases d with
    | add _ D pre u =>
      rw [Process.Valid] at h
      have hp := interaction_budget h.2 T ht (old.signal pre y) (old.standby pre) hy
      have he := hp.trans (add_le_add_left (ih h.1) _)
      simp only [signal, standby, interact_eq, add_assoc] at he
      simp only [signal, standby, spend, Process.active, Process.rest, wires]
      exact he

theorem Tester.rest_normalized (t : Tester P G) (h : d.Valid) :
    overlap (t.standby d) (t.standby d) = 1 := by
  rw [standby, overlap_test, ← Tester.F, Matrix.mul_assoc, ← Process.at_reference d 1,
    ← Process.response_top]
  exact t.normalized _ (h.causal 1) (by simp)

theorem Tester.signal_normalized (t : Tester P G) (h : d.Valid) (x : ℝ) :
    overlap (t.signal d (edge x)) (t.signal d (edge x)) = 1 := by
  rw [signal, overlap_test, ← Tester.F, Matrix.mul_assoc,
    ← d.at_edge (by norm_num : (0:ℝ) < 1) x, ← Process.response_top]
  exact t.normalized _ (h.causal 1) (cayley_norm (by norm_num) x)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
