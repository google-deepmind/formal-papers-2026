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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignRead

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Opposite displacements about any common input
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {f : E → H} {c : E → E → ℝ}

/-- `signs` is given by `(R.law (x+h) true + R.law (x-h) true)/2 - R.law x true`. -/
def signs (R : Sensor E Bool) (x h : E) :=
  (R.law (x+h) true + R.law (x-h) true)/2 - R.law x true

/-- `rise` is given by `Real.sin (clip a)^2`. -/
def rise (a : ℝ) := Real.sin (clip a)^2

theorem rise_le {a b : ℝ} (hl : 0 ≤ a) (hh : a ≤ b) : rise a ≤ rise b := by
  have hm := min_le_min_left (π/2) hh
  rw [min_comm (π/2) a,min_comm (π/2) b] at hm
  have ha : 0 ≤ min a (π/2) := le_min hl (by positivity)
  have hb : min b (π/2) ≤ π/2 := min_le_right _ _
  exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi ha
    (by linarith only [hm,hb,Real.pi_pos]))
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hm) 2

/-- `centered` is given by `∀ x h, signs R x h ≤ rise ‖h‖`. -/
def centered (R : Sensor E Bool) := ∀ x h, signs R x h ≤ rise ‖h‖

theorem affine_centered (r : AffineRun E H f c) (hc : ∀ x y, c x y ≤ ‖x - y‖)
    (M : Instrument H F Bool) : centered (experiment (.relax hc (affine_run r)) M) := by
  intro x h
  let R := experiment (.relax hc (affine_run r)) M
  have h1 := affine_pos r (x+h) x
  have h2 : c (x+h) x ≤ ‖h‖ := by simpa using hc (x+h) x
  apply le_trans _ (rise_le h1 h2)
  rcases le_total (c (x+h) x) (π/2) with h3|h3
  · rw [rise,clip,min_eq_left h3]
    have hu := (run_bound (affine_run r)).1
    exact signed_test M (hu _) (hu _) (hu _) h1 h3 (second_bound r x h h3)
  · rw [rise,clip,min_eq_right h3,Real.sin_pi_div_two,one_pow]
    change signs R x h ≤ 1
    unfold signs
    linarith only [(R.normalized (x+h)).le_one true,(R.normalized (x-h)).le_one true,
      (R.normalized x).1 true]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
