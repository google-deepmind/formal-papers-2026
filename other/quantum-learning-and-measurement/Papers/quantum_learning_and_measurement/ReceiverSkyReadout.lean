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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleHistory
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reading the sign of each of the two existing phase shifts
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- The two output amplitudes use the same real isometry in both settings.
The sign convention is fixed before the unknown angle is chosen. -/
def balanced : Readout Bool where
  a _ := 1/2
  b i := if i then 1/2 else -1/2
  c _ := 1/2
  d i := if i then 1/2 else -1/2
  complete x y := by rw [Fintype.sum_bool]; simp [intensity]; ring

theorem balanced_mass (t : ℝ) :
    prob balanced t true = (1+Real.sin (2*t))/2 ∧
    prob balanced t false = (1-Real.sin (2*t))/2 := by
  constructor <;> simp [prob,intensity,balanced,Real.sin_two_mul] <;>
    linear_combination (Real.sin_sq_add_cos_sq t)/2

/-- `first` is given by `-(oddMoment*major)*Real.sin a`. -/
def first (a : ℝ) := -(oddMoment*major)*Real.sin a
/-- `second` is given by `-(oddMoment*minor)*Real.cos a`. -/
def second (a : ℝ) := -(oddMoment*minor)*Real.cos a

/-- `signedReading` is given by `tideReading (allowed_orientations hu) balanced`. -/
def signedReading {u : ℂ} (hu : ‖u‖ ≤ 1) :=
  tideReading (allowed_orientations hu) balanced

theorem signed_prob {u : ℂ} (hu : ‖u‖ ≤ 1) {x : Tape Times}
    (hx : x ∈ constantSky) (a : ℝ) :
    (signedReading hu).law (x+circular a) =
      prob balanced (oddMoment * quadrupole u (oscillation a)) := by
  funext i
  change outcome (implement balanced) (rotated (phaseSum (orientations u) (x+circular a))) i = _
  rw [implemented,paired_phase u hx]

theorem physical_pair {u : ℂ} (hu : ‖u‖ ≤ 1) (he : u ^ 2 = Complex.I)
    {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    (signedReading (norm_one (α:=ℂ)).le).law (x+circular a) = prob balanced (first a) ∧
    (signedReading hu).law (x+circular a) = prob balanced (second a) := by
  rw [signed_prob _ hx,signed_prob _ hx]
  constructor <;> refine congrArg (prob balanced) ?_ <;>
    simp only [first,second,quadrupole,projection_cartesian,oscillation,he,one_pow,
      Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im] <;> ring

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
