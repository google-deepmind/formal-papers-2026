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

public import Papers.quantum_learning_and_measurement.LearnBridgeAverageLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite-dimensional tables for fixed mesh moments
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {M : X → Device.{u} a} {d : X → X → ℝ}
  {K : Letters q} {J : Letters p}

variable {e : ℕ → X → ℝ} {m : ℕ}

open Mesh

/-- `Device.table` is given by `fun r => boxMean T r (U.bath.amplitude J)`. -/
def Device.table (U : Device a) (T : ℝ) (m : ℕ) (J : Letters n) : Cells n m → ℂ :=
  fun r => boxMean T r (U.bath.amplitude J)

theorem Device.table_bound (U : Device a) (ha : 0 ≤ a) (hT : 0 < T) (hm : 0 < m)
    (J : Letters n) : ‖U.table T m J‖ ≤ a^n := by
  rw [← dist_zero_right,dist_pi_le_iff (pow_nonneg ha _)]
  intro r
  rw [Pi.zero_apply,dist_zero_right,table,← U.bath.averaged_amplitude hT hm J (corner_mem hT hm r)]
  exact Bath.amplitude_bound _ ha _ _

theorem table_partition (ha : 0 ≤ a) (hT : 0 < T) (hm : 0 < m) (M : X → Device a)
    (J : Letters n) :
    Partitioned (fun x y => dist ((M x).table T m J) ((M y).table T m J)) := by
  apply partitioned_of_totallyBounded (f := fun x => (M x).table T m J)
  refine (isCompact_closedBall (0 : Cells n m → ℂ) (a^n)).totallyBounded.subset ?_
  rintro _ ⟨x,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (M x).table_bound ha hT hm J

theorem table_gap (ha : 0 < a) (hT : 0 < T) (hm : 0 < m) (U V : Device a)
    (K : Letters q) (J : Letters p) :
    gap T (U.bath.averaged hT m) (V.bath.averaged hT m) K J ≤
      T^(q+p) * dist (U.table T m (matrixOrder K J)) (V.table T m (matrixOrder K J)) := by
  let I := matrixOrder K J
  let D := dist (U.table T m I) (V.table T m I)
  have hi := Integrable.sub ((U.bath.averaged hT m).amplitude_integrable ha T I)
    ((V.bath.averaged hT m).amplitude_integrable ha T I)
  have he : T^(q+p) * D = ∫ _x in timeCube T (q+p), D := by
    rw [setIntegral_const,cube_real hT,smul_eq_mul]
  rw [gap_overTime,he]
  refine (overTime_le hi _).trans (setIntegral_mono_on hi.norm
    (integrableOn_const (cube_finite _ _)) (cube_measurable T (q+p)) ?_)
  intro x hx
  obtain ⟨r,hr⟩ := box_exists hT hm hx
  change ‖(U.bath.averaged hT m).amplitude I x -
    (V.bath.averaged hT m).amplitude I x‖ ≤ D
  rw [U.bath.averaged_amplitude hT hm I hr,V.bath.averaged_amplitude hT hm I hr,
    ← dist_eq_norm]
  exact (dist_pi_le_iff dist_nonneg).mp
    (le_refl (dist (U.table T m I) (V.table T m I))) r


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
