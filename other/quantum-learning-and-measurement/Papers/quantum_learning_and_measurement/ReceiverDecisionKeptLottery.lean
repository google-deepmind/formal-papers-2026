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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionKeptSigns
public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Averaging or guarding against the two possible signs under feedback
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kept in averaging or guarding against the two possible signs under feedback. -/
inductive Kept : Sensor E Bool → Prop
  | fixed {R} (h : adaptiveBinary.{0} R) : Kept R
  | choose {R S} {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
      (hr : Kept R) (hs : Kept S) : Kept (lottery hw R S)

theorem kept_centered {R : Sensor E Bool} (h : Kept R) : centered R := by
  induction h with
  | fixed hh => exact centered_of_adaptiveBinary hh
  | @choose R S w hw _ _ a b =>
    intro x y
    have h1 := mul_le_mul_of_nonneg_left (a x y) hw.1
    have h2 := mul_le_mul_of_nonneg_left (b x y) (sub_nonneg.mpr hw.2)
    simp only [signs,lottery,combine] at *
    linarith only [h1,h2]

theorem include_lab {R : Sensor E Bool} (h : Lab R) : Kept R := by
  induction h with
  | fixed hh => exact .fixed (include_fixed hh)
  | choose hw _ _ a b => exact .choose hw a b

theorem kept_upper {R : Sensor E Bool} {e : E} {N : Submodule ℝ E} {p : ℝ}
    (h : Kept R) (hp : ∀ x ∈ N, p ≤ randomSign R e x) :
    p ≤ signOdds e N := by
  have hg (x : E) (hx : x ∈ N) : 2*p-1 ≤ signs R x e := by
    have hh := hp x hx
    rw [random_identity] at hh
    linarith
  unfold signOdds
  linarith only [sign_upper (kept_centered h) hg]


variable {ι : Type*} [Fintype ι]

theorem hidden_sign (e : Tape ι) (N : Submodule ℝ (Tape ι)) (p : ℝ) :
    ((∃ R, Kept R ∧ ∀ x ∈ N, p ≤ randomSign R e x) ↔ p ≤ signOdds e N) ∧
    ((∃ R, Kept R ∧ ∀ x ∈ N, p ≤ eitherSign R e x) ↔ p ≤ signOdds e N) := by
  constructor
  · constructor
    · rintro ⟨R,hr,hp⟩
      exact kept_upper hr hp
    intro hp
    obtain ⟨R,hr,h⟩ := (both_signs e N p).1.mpr hp
    exact ⟨R,.fixed (include_fixed hr),h⟩
  constructor
  · rintro ⟨R,hr,hp⟩
    exact kept_upper hr (fun x hx => (hp x hx).trans (either_le R _ _))
  intro hp
  obtain ⟨R,hr,h⟩ := (both_signs e N p).2.mpr hp
  exact ⟨R,.fixed (include_fixed hr),h⟩

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
