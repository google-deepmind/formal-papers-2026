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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinContinuity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Complete suppression during a gap and exact signed pulse readout
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- `quiet` is given by `fun _ => 0`. -/
def quiet : ℝ → ℝ := fun _ => 0

theorem quiet_envelope : Envelope quiet :=
  ⟨measurable_const, fun _ => by simp [quiet]⟩

omit [CompleteSpace E] in
theorem value_zero (u : ℕ → Op E) : value u 0 = u 0 := by
  rw [value, tsum_eq_single 0]
  · simp
  intro n hn
  simp [zero_pow hn]

theorem quiet_identity (M : Bath E a) (hl : l ≤ r) :
    channel (focus M 0 quiet) l r = 1 := by
  have hh := focus_evolve M 0 quiet_envelope hl (x := 0) (by simp)
  rw [value_zero, neg_zero, value_zero, terms, iter_zero, diag_one] at hh
  rw [show modulate 0 quiet = quiet by funext t; simp [quiet, modulate]] at hh
  rw [channel, hh]
  apply ContinuousLinearMap.ext
  intro D
  rw [toEffect_apply,star_one,one_mul,mul_one]
  rfl

theorem quiet_discard (M : Bath E a) (hl : l ≤ r) (D : Op E) :
    discard (channel (focus M 0 quiet) l r) D = D := by
  rw [quiet_identity M hl]
  apply ContinuousLinearMap.ext
  intro v
  rw [discard, pull_apply, prepZ_adjoint]
  rfl

theorem signed_focus (M : Bath E a) (j : Fin 3) (hf : Envelope f) (hl : l ≤ r) (hx : |x| ≤ 1)
    (s : Bool) (D : Op E) :
    signed s (channel (focus M j (modulate x f)) l r)
      (channel (focus M j (modulate (-x) f)) l r) D =
      value (selected s (terms (generator M j f) l r)) x D := by
  rw [channel, channel, focus_evolve M j hf hl hx,
    focus_evolve M j hf hl (by rwa [abs_neg] : |-x| ≤ 1), neg_neg]
  exact signed_diag s ((generator_limited M j hf).controlled ContinuousLinearMap.norm_id_le hl)
    hx D


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
