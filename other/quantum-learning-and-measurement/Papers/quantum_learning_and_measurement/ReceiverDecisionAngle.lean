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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionChord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The whole path of a detector bounds the angle between its endpoint laws
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


open InnerProductGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U : E → H}

/-- Fields of `UnitResponse` for the whole path of a detector bounds the angle between its
endpoint laws: `unit`, `chord`. -/
structure UnitResponse (U : E → H) : Prop where
  /-- `UnitResponse.unit` has type `∀ x, ‖U x‖ = 1`. -/
  unit : ∀ x, ‖U x‖ = 1
  /-- `UnitResponse.chord` has type `∀ x y, ‖U x-U y‖ ≤ ‖x-y‖`. -/
  chord : ∀ x y, ‖U x-U y‖ ≤ ‖x-y‖

theorem steps (h : UnitResponse U) (x v : E) (n : ℕ) :
    angle (U x) (U (x + (n:ℝ) • v)) ≤ n*(‖v‖ + π/2 * ‖v‖^2) := by
  induction n with
  | zero =>
    have hu : U x ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; norm_num)
    simp [angle_self hu]
  | succ n ih =>
    let z := x + (n:ℝ) • v
    have he : ‖U z - U (z+v)‖ ≤ ‖v‖ := by
      simpa using h.chord z (z+v)
    have hl : angle (U z) (U (z+v)) ≤ ‖v‖ + π/2 * ‖v‖^2 :=
      (angle_chord (h.unit _) (h.unit _)).trans
        (add_le_add he (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (norm_nonneg _) he 2) (by positivity)))
    rw [Nat.cast_add_one,add_smul,one_smul,← add_assoc,add_mul,one_mul]
    exact (angle_le_angle_add_angle _ (U z) _).trans (add_le_add ih hl)

theorem small_steps (h : UnitResponse U) (x y : E) {n : ℕ} (hn : 0 < n) :
    angle (U x) (U y) ≤ ‖x-y‖ + (π/2 * ‖x-y‖^2)/n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hi := steps h x ((n:ℝ)⁻¹ • (y-x)) n
  rw [smul_inv_smul₀ hp.ne',add_sub_cancel,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),norm_sub_rev] at hi
  apply hi.trans_eq
  field_simp

theorem angle_bound (h : UnitResponse U) (x y : E) :
    angle (U x) (U y) ≤ ‖x-y‖ := by
  by_contra! ha
  have hpos := sub_pos.mpr ha
  obtain ⟨n,hn⟩ := exists_nat_gt ((π/2 * ‖x-y‖^2)/(angle (U x) (U y) - ‖x-y‖))
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hl := small_steps h x y (Nat.cast_pos.mp hp)
  have hk := div_lt_iff₀ hpos |>.mp hn
  have ht : (π/2 * ‖x-y‖^2)/n < angle (U x) (U y) - ‖x-y‖ := by
    rw [div_lt_iff₀ hp,mul_comm _ (n:ℝ)]
    exact hk
  linarith only [hl,ht]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
