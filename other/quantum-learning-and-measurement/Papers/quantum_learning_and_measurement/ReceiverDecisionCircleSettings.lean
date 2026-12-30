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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleReversal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two phase settings for the experiment without an orbital clock
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- `flip` is given by `tideReading (allowed_orientations hu) dark`. -/
def flip {u : ℂ} (hu : ‖u‖ ≤ 1) := tideReading (allowed_orientations hu) dark

theorem flip_dark {u : ℂ} (hu : ‖u‖ ≤ 1) {x : Tape Times} (hx : x ∈ constantSky) :
    (flip hu).law x true = 0 := by
  rw [flip,dark_reading,cancels u hx,Real.sin_zero]
  norm_num

theorem flip_power {u : ℂ} (hu : ‖u‖ ≤ 1) {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    (flip hu).law (x+circular a) true =
      Real.sin (oddMoment * quadrupole u (oscillation a))^2 := by
  rw [flip,dark_reading,paired_phase _ hx]

theorem diagonals : ∃ u : ℂ, ‖u‖ = 1 ∧ u^2 = Complex.I := by
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (show 0 < 2 by decide)
  refine ⟨u,(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_,h⟩
  rw [← norm_pow,h,Complex.norm_I,one_pow]

/-- `power` is given by `Real.sin (oddMoment*r*c)^2`. -/
def power (r c : ℝ) := Real.sin (oddMoment*r*c)^2

theorem major_power {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    (flip (norm_one (α:=ℂ)).le).law (x+circular a) true = power major (Real.sin a) := by
  rw [flip_power _ hx]
  simp only [power,quadrupole,projection_cartesian,oscillation,one_pow,Complex.one_re,
    Complex.one_im,one_mul,zero_mul,neg_zero,add_zero,neg_mul,mul_neg,Real.sin_neg,neg_sq,mul_assoc]

theorem minor_power {u : ℂ} (hu : ‖u‖ ≤ 1) (he : u ^ 2 = Complex.I)
    {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    (flip hu).law (x+circular a) true = power minor (Real.cos a) := by
  rw [flip_power _ hx]
  simp only [power,quadrupole,projection_cartesian,oscillation,he,Complex.I_re,
    Complex.I_im,one_mul,zero_mul,neg_zero,zero_add,neg_mul,mul_neg,Real.sin_neg,neg_sq,mul_assoc]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
