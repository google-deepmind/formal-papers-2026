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

public import Papers.quantum_learning_and_measurement.LearnBridgeCollisionFactorial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equal operational classes after microscopic averaging at a fixed order
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh Probe Volterra
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {M : Bath E a} {r : Cells n m} {x : Times n}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {N : Bath F a}
variable {K : Letters q} {J : Letters p}

omit [CompleteSpace E] [CompleteSpace F] in
theorem lost_integral (ha : 0 < a) (hT : 0 < T) (hm : 0 < m)
    (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :
    lost T M N K J m =
      ∫ x in orderedRepeat T m q p,
        ‖M.amplitude (matrixOrder K J) x - N.amplitude (matrixOrder K J) x‖ := by
  let I := matrixOrder K J
  rw [lost,collision_integral hT hm
    (region_integrable _ (M.amplitude_integrable ha T I) (N.amplitude_integrable ha T I)),
    regionError,restricted,setIntegral_indicator (allowed_measurable _)]
  rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem lost_factorial (ha : 0 < a) (hT : 0 < T) (hm : 0 < m) (hn : 1 ≤ q + p)
    (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :
    lost T M N K J m ≤
      (2*((q+p).choose 2:ℝ)/m) * ((a*T)^(q+p) / ((q.factorial:ℝ)*p.factorial)) := by
  rw [lost_integral ha hT hm]
  let I := matrixOrder K J
  have hi := Integrable.sub (M.amplitude_integrable ha T I) (N.amplitude_integrable ha T I)
  have hb := orderedRepeat_subset hT m q p
  have hfin := measure_ne_top_of_subset hb (cube_finite T _)
  have hh (x) : ‖M.amplitude I x - N.amplitude I x‖ ≤ 2*a^(q+p) :=
    (norm_sub_le _ _).trans ((add_le_add (M.amplitude_bound ha.le I x)
      (N.amplitude_bound ha.le I x)).trans_eq (two_mul _).symm)
  refine (integral_mono (IntegrableOn.mono_set hi.norm hb)
    (integrableOn_const hfin) hh).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (orderedRepeat_volume hn hT hm) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem averaged_gap (ha : 0 < a) (hT : 0 < T) (hm : 0 < m) (hn : 1 ≤ q + p)
    (hd : oneBit T M N = 0) (K : Letters q) (J : Letters p) :
    gap T (M.averaged hT m) (N.averaged hT m) K J ≤
      (2*((q+p).choose 2:ℝ)/m) * ((a*T)^(q+p) / ((q.factorial:ℝ)*p.factorial)) := by
  refine (average_stability ha hT hm M N K J).trans ?_
  rw [finite_moment_zero ha hT hd,zero_add]
  exact lost_factorial ha hT hm hn _ _ _ _


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
