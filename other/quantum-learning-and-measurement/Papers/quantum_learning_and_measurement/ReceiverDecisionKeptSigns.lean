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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionEvenHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The sign bound after intermediate measurements
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {f : E → H} {c : E → E → ℝ}

theorem history_centered (r : LinearHistory E f c) (hc : ∀ x y, c x y ≤ ‖x - y‖)
    (M : Instrument H F Bool) : centered (readHistory (.allow hc (unrestricted r)) M) := by
  intro x h
  let R := readHistory (.allow hc (unrestricted r)) M
  have h1 := cost_nonneg r (x+h) x
  have h2 : c (x+h) x ≤ ‖h‖ := by simpa using hc (x+h) x
  apply le_trans _ (rise_le h1 h2)
  rcases le_total (c (x+h) x) (π/2) with h3|h3
  · rw [rise,clip,min_eq_left h3]
    have hu := (history_bound (unrestricted r)).1
    exact signed_test M (hu _) (hu _) (hu _) h1 h3 (all_pieces r x h h3)
  · rw [rise,clip,min_eq_right h3,Real.sin_pi_div_two,one_pow]
    change signs R x h ≤ 1
    unfold signs
    linarith only [(R.normalized (x+h)).le_one true,(R.normalized (x-h)).le_one true,
      (R.normalized x).1 true]

/-- `adaptiveBinary` in the sign bound after intermediate measurements. -/
def adaptiveBinary (R : Sensor E Bool) :=
  ∃ (H F : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (f : E → H)
    (c : E → E → ℝ) (M : Instrument H F Bool),
    LinearHistory E f c ∧ (∀ x y, c x y ≤ ‖x-y‖) ∧ ∀ x, R.law x = outcome M (f x)

theorem centered_of_adaptiveBinary {R : Sensor E Bool} (h : adaptiveBinary.{u} R) : centered R := by
  obtain ⟨H,F,hH,iH,hF,iF,f,c,M,r,hc,he⟩ := h
  intro x d
  simp only [signs,he]
  exact history_centered r hc M x d

theorem include_fixed {R : Sensor E Bool} (h : apparatus.{u} R) : adaptiveBinary.{u} R := by
  obtain ⟨H,F,hH,iH,hF,iF,f,c,M,r,hc,he⟩ := h
  exact ⟨H,F,hH,iH,hF,iF,f,c,M,retained_affine r,hc,he⟩

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
