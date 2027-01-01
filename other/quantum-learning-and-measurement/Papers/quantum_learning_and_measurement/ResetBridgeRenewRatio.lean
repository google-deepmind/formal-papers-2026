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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewDeclaredPhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

theorem cost_difference (m R : ℕ) (L : Set (List ℕ)) :
    price m R L - declaredPrice m R L = (F m L - greatest L)/R := by
  unfold price declaredPrice
  ring

theorem gain_mono (hl : Schedules m L) (hr : 0 < R) (hs : R ≤ b) :
    price m b L - declaredPrice m b L ≤ price m R L - declaredPrice m R L := by
  rw [cost_difference,cost_difference]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (greatest_range hl).2)
    (by positivity) (Nat.cast_le.mpr hs)

theorem gain_price (hl : Schedules m L) (hm : 0 < m) (hr : 0 < R) :
    price m R L / declaredPrice m R L =
      1 + (F m L - greatest L)/(m*R + greatest L) := by
  have hd : 0 < declaredPrice m R L := (Nat.cast_pos.mpr hm).trans_le (price_order hl R).1
  have hg : 0 < greatest L := (Nat.cast_pos.mpr hm).trans_le (greatest_range hl).1
  unfold price declaredPrice
  field_simp
  ring

theorem gain_ratio_mono (hl : Schedules m L) (hm : 0 < m) (hr : 0 < R) (hs : R ≤ b) :
    price m b L / declaredPrice m b L ≤ price m R L / declaredPrice m R L := by
  rw [gain_price hl hm (hr.trans_le hs),gain_price hl hm hr]
  have hg : 0 < greatest L := (Nat.cast_pos.mpr hm).trans_le (greatest_range hl).1
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr (greatest_range hl).2)
    (by positivity) (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs)
      (Nat.cast_nonneg _)) le_rfl))

theorem sufficient_memory (hm : 0 < m) (hr : 0 < R) (hs : F m L / m ≤ R) :
    price m R L ≤ 2*m := by
  rw [div_le_iff₀ (by positivity),mul_comm] at hs
  rw [price,two_mul]
  exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr hs)

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
