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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetector

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact transform of the directional readout

The exponential moment of the scalar Gram readout is an operator
identity on the data space, simultaneously valid for all density
matrices.  The changing scalar prefactor involves only the measured
number of private columns.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] {s : ℝ} {Q : Mat D} {v : Vec D}

theorem turn_real {a : ℝ} (hq : IsStarProjection Q) : IsSelfAdjoint (turn Q a) := by
  unfold IsSelfAdjoint
  rw [turn_star hq, Complex.star_def, Complex.conj_ofReal]

theorem copies_turn_self {a : ℝ} (hq : IsStarProjection Q) (t : ℕ) :
    IsSelfAdjoint (copies t (turn Q a)) := by
  unfold IsSelfAdjoint
  rw [star_eq_conjTranspose, ← copies_star, ← star_eq_conjTranspose,
    (turn_real hq).star_eq]

theorem copies_turn_square (a : ℝ) (hq : IsStarProjection Q) (t : ℕ) :
    copies t (turn Q a) * copies t (turn Q a) = copies t (turn Q (a ^ 2 : ℝ)) := by
  rw [← copies_mul, turn_mul hq, Complex.ofReal_pow, sq]

theorem filtered_shell (t i : ℕ) (hq : IsStarProjection Q) (a : ℝ) :
    let M := copies t (turn Q a)
    normalize D t i * (M * gramMean D t (i+1) * star M) * star (normalize D t i) =
      shell D t i * copies t (turn Q (a ^ 2 : ℝ)) := by
  let M := copies t (turn Q a)
  have hc : Commute (normalize D t i) M :=
    (shell_comm t i _).mul_left (whiten_comm (gramMean_comm t (i+1) hq _))
  have hm : IsSelfAdjoint M := copies_turn_self hq t
  have hc' := star_comm hm hc
  have he : M * M = copies t (turn Q (a ^ 2 : ℝ)) := copies_turn_square _ hq _
  change normalize D t i * (M * gramMean D t (i+1) * star M) * star (normalize D t i) = _
  rw [hm.star_eq, ← mul_assoc, ← mul_assoc, hc.eq, mul_assoc _ M (star (normalize D t i)), ← hc'.eq,
    ← mul_assoc, mul_assoc M, mul_assoc M, normalized_shell, ← he,
    ← (show Commute (shell D t i) M from shell_comm _ _ _).eq, mul_assoc]

theorem density_moment (t i : ℕ) (hv : ‖v‖ = 1) (hs : s ≤ 1 / 4) :
    ∫ x, Real.exp (s * mass (ray v) (gram x)) • density t i x ∂ginibre D (i+1) =
      ((1 - s)⁻¹ ^ (i+1)) • (shell D t i * copies t (turn (ray v) (Complex.ofReal ((1 - s)⁻¹)))) :=
          by
  let a := Real.sqrt (1 - s)⁻¹
  have hp : 0 < 1 - s := by linarith
  have hq := ray_projection hv
  have ha : a ^ 2 = (1 - s)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hp.le)
  have hd : Complex.normSq (turn (ray v) a).det = (1 - s)⁻¹ := by
    rw [turn_det hv, Complex.normSq_ofReal, ← sq, ha]
  have h := raised_integral t (i+1) (A := turn (ray v) a)
    (tilt_square (s := s) (by linarith) hq) (by rw [hd]; positivity)
  simp_rw [tilted_density]
  rw [integral_sandwich (raised_integrable (l := i+1) t hq.nonneg hq.le_one hs),
    h, hd, mul_smul_comm, smul_mul_assoc, filtered_shell t i hq a, ha]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
