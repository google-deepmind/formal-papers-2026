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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinIncluded
public import Papers.quantum_learning_and_measurement.LearnBridgeAdaptiveQuantum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operational distances between actual microscopic models
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {U V W : Device.{u} a} {M : X → Device.{u} a}

namespace Device

/-- `fullDist` is given by `dyson T U.bath V.bath`. -/
def fullDist (T : ℝ) (U V : Device.{u} a) := dyson T U.bath V.bath
/-- `bitDist` is given by `oneBit T U.bath V.bath`. -/
def bitDist (T : ℝ) (U V : Device.{u} a) := oneBit T U.bath V.bath

theorem full_symm (T : ℝ) (U V : Device.{u} a) :
    fullDist T U V = fullDist T V U := dyson_symm T _ _

theorem full_triangle (ha : 0 < a) (hT : 0 ≤ T) (U V W : Device.{u} a) :
    fullDist T U W ≤ fullDist T U V + fullDist T V W :=
  dyson_triangle ha hT _ _ _

theorem full_diag (ha : 0 < a) (hT : 0 ≤ T) (U : Device.{u} a) :
    fullDist T U U = 0 :=
  le_antisymm (dyson_le le_rfl (fun _ => by simp)) (dyson_nonneg ha hT _ _)

theorem full_bound (ha : 0 < a) (hT : 0 ≤ T) (U V : Device.{u} a) :
    fullDist T U V ≤ 1 := by
  refine dyson_le zero_le_one fun S => ?_
  unfold Trial.read
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (S.setting.born_nonneg _ _)).trans
    (S.setting.born_le_one U.bath ha hT),
    (sub_le_self _ (S.setting.born_nonneg _ _)).trans (S.setting.born_le_one V.bath ha hT)⟩

theorem bits_le (ha : 0 < a) (hT : 0 ≤ T) (U V : Device.{u} a) :
    bitDist T U V ≤ fullDist T U V := oneBit_le_dyson ha hT _ _

theorem bit_symm (T : ℝ) (U V : Device.{u} a) :
    bitDist T U V = bitDist T V U := by
  unfold bitDist oneBit readings
  simp_rw [abs_sub_comm _ (Bit.read _ V.bath)]

theorem bit_triangle (T : ℝ) (U V W : Device.{u} a) :
    bitDist T U W ≤ bitDist T U V + bitDist T V W :=
  oneBit_le (add_nonneg (oneBit_nonneg _ _ _) (oneBit_nonneg _ _ _))
    fun B => (abs_sub_le _ _ _).trans (add_le_add
      (B.advantage U.bath V.bath) (B.advantage V.bath W.bath))

theorem full_representative {m : ℕ} (ha : 0 < a) (hT : 0 < T) (hm : 0 < m)
    (h : fullDist T U V = 0) :
    fullDist T (U.averaged hT m) (V.averaged hT m) ≤
      (6*a*T)^2 * Real.exp (6*a*T) / (2*m) :=
  dyson_representative ha hT hm ((dyson_eq_zero_iff ha hT _ _).mp h)

end Device


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
