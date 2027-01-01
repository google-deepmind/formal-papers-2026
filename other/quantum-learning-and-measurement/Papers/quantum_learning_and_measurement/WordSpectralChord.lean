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

public import Papers.quantum_learning_and_measurement.WordSpectralPacket

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The endpoint kernel on a short spectral arc
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open Real

/-- `left` is given by `sin ((b+x)/2)`. -/
def left (b x : ℝ) := sin ((b+x)/2)
/-- `right` is given by `sin ((b-x)/2)`. -/
def right (b x : ℝ) := sin ((b-x)/2)

variable {b x y : ℝ}

lemma sin_left (hb : b ≤ π / 2) (hx : |x| ≤ b) : 0 ≤ left b x :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_le.mp hx])
    (by linarith [abs_le.mp hx, pi_pos])

lemma sin_right (hb : b ≤ π / 2) (hx : |x| ≤ b) : 0 ≤ right b x :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_le.mp hx])
    (by linarith [abs_le.mp hx, pi_pos])

lemma chord_ordered (hb : b ≤ π / 2) (hx : |x| ≤ b) (hy : |y| ≤ b) (hxy : x ≤ y) :
    cos ((x+y)/2) - cos (b-|y-x|/2) =
      2 * min (left b x) (left b y) * min (right b x) (right b y) := by
  have hr : right b y ≤ right b x := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [abs_le.mp hy,pi_pos]) (by linarith [abs_le.mp hx]) (by linarith)
  have hl : left b x ≤ left b y := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [abs_le.mp hx,pi_pos]) (by linarith [abs_le.mp hy]) (by linarith)
  rw [min_eq_left hl,min_eq_right hr,abs_of_nonneg (sub_nonneg.mpr hxy),cos_sub_cos,
    show ((x+y)/2+(b-(y-x)/2))/2 = (b+x)/2 by ring,
    show ((x+y)/2-(b-(y-x)/2))/2 = -((b-y)/2) by ring, sin_neg,left,right]
  ring

theorem chord (hb : b ≤ π / 2) (hx : |x| ≤ b) (hy : |y| ≤ b) :
    cos ((x+y)/2) - cos (b-|y-x|/2) =
      2 * min (left b x) (left b y) * min (right b x) (right b y) := by
  rcases le_total x y with h|h
  · exact chord_ordered hb hx hy h
  rw [add_comm x y,abs_sub_comm, min_comm (left b x),min_comm (right b x)]
  exact chord_ordered hb hy hx h

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
