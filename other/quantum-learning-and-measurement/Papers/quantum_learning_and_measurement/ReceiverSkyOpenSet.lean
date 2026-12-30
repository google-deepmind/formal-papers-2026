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

public import Papers.quantum_learning_and_measurement.ReceiverSkyStrict

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A strict length gap changes the contact decision on a set of positive area
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory

/-- `witnessSet` is given by `{x : ℂ | ‖p.transport x‖ < r ∧ r < ‖q.transport x‖}`. -/
def witnessSet (p q : Uniform.Run) (r : ℝ) :=
  {x : ℂ | ‖p.transport x‖ < r ∧ r < ‖q.transport x‖}

theorem witness_open (p q : Uniform.Run) (r : ℝ) : IsOpen (witnessSet p q r) :=
  (isOpen_lt p.transport.continuous_of_finiteDimensional.norm continuous_const).inter
    (isOpen_lt continuous_const q.transport.continuous_of_finiteDimensional.norm)

theorem witness_nonempty {p q : Uniform.Run} {r : ℝ} (hr : 0 < r)
    {z : ℂ} (h : ‖p.endpoint z‖ < ‖q.endpoint z‖) :
    (witnessSet p q r).Nonempty := by
  have hu : 0 < ‖p.endpoint z‖+‖q.endpoint z‖ :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) ((norm_nonneg _).trans_lt h)
  let s := 2*r/(‖p.endpoint z‖+‖q.endpoint z‖)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s • z,?_⟩
  change ‖p.transport _‖ < r ∧ r < ‖q.transport _‖
  rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    p.transport_apply,q.transport_apply]
  unfold s
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hu,lt_div_iff₀ hu]
  constructor <;> linarith only [mul_lt_mul_of_pos_left h hr]

theorem witness_in {p q : Uniform.Run} {r : ℝ} :
    witnessSet p q r ⊆ p.meets r \ q.meets r := by
  intro x hx
  exact ⟨p.meets_member.mpr hx.1.le,fun h => hx.2.not_ge (q.meets_member.mp h)⟩

theorem positive_difference {p q : Uniform.Run} {r : ℝ} (hr : 0 < r)
    {z : ℂ} (h : ‖p.endpoint z‖ < ‖q.endpoint z‖) :
    0 < volume (p.meets r \ q.meets r) :=
  lt_of_lt_of_le ((witness_open p q r).measure_pos volume (witness_nonempty hr h))
    (measure_mono witness_in)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
