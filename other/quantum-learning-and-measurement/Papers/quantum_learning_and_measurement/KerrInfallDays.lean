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

public import Papers.quantum_learning_and_measurement.KerrInfallPrimitive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A certified proper-time interval for the merger and the two fragments
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

theorem start_root : Real.sqrt 3800 ∈ Icc 61.64414 61.644141 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3800 by norm_num)
  constructor <;> nlinarith only [h,Real.sqrt_nonneg 3800]

theorem horizon_root : Real.sqrt (horizon spin) ∈ Icc 1.309 1.310 := by
  have h := Real.sq_sqrt (show 0 ≤ horizon spin by linarith only [exterior_radius.1])
  constructor <;> nlinarith only [h,Real.sqrt_nonneg (horizon spin),exterior_radius.1,
      exterior_radius.2]

theorem lower_flight :
    110581.28 < flight 0.00000124653 0.25 0.26 := by
  have hs : 110582.63 < prim 0.00000124653 0.25 0.26 3800 := by
    calc
      (110582.63:ℝ) < 61.64414 / 1.41421357 * poly 0.00000124653 0.25 0.26 3800 :=
          by norm_num [poly]
      _ ≤ prim 0.00000124653 0.25 0.26 3800 := by
        unfold prim poly
        gcongr
        all_goals first | exact start_root.1 | exact sqrt_two.2
  have he : prim 0.00000124653 0.25 0.26 (horizon spin) < 1.34 := by
    have hp : 0 < horizon spin := by linarith only [exterior_radius.1]
    calc
      prim 0.00000124653 0.25 0.26 (horizon spin) ≤ 1.310 / 1.41421356 * (2/3*1.71415 +
          0.00000124653*1.71415^2/5 +
          (2*0.25*0.00000124653^2/7)*1.71415^3 + 2*0.26/1.71414) := by
        unfold prim poly
        gcongr
        all_goals first | exact horizon_root.2 | exact sqrt_two.1 |
          exact exterior_radius.2 | exact exterior_radius.1
      _ < 1.34 := by norm_num
  unfold flight
  linarith only [hs,he]

theorem upper_flight :
    flight 0.00000124654 0.4 0.18 < 110581.56 := by
  have hs : prim 0.00000124654 0.4 0.18 3800 < 110582.8 := by
    calc
      prim 0.00000124654 0.4 0.18 3800 ≤ 61.644141 / 1.41421356 * poly 0.00000124654 0.4 0.18 3800
          := by
        unfold prim poly
        gcongr
        all_goals first | exact start_root.2 | exact sqrt_two.1
      _ < 110582.8 := by norm_num [poly]
  have he : 1.25 < prim 0.00000124654 0.4 0.18 (horizon spin) := by
    have hp : 0 < horizon spin := by linarith only [exterior_radius.1]
    calc
      (1.25:ℝ) < 1.309 / 1.41421357 * (2/3*1.71414 + 0.00000124654*1.71414^2/5 +
          (2*0.4*0.00000124654^2/7)*1.71414^3 + 2*0.18/1.71415) := by norm_num
      _ ≤ prim 0.00000124654 0.4 0.18 (horizon spin) := by
        unfold prim poly
        gcongr
        all_goals first | exact horizon_root.1 | exact sqrt_two.2 |
          exact exterior_radius.1 | exact exterior_radius.2
  unfold flight
  linarith only [hs,he]

theorem plunge_days {u : Momentum} (p : Example u) :
    |day * proper u atH - 27.1073| < 0.00005 := by
  obtain ⟨hl,hu⟩ := proper_interval p
  have ha := mul_lt_mul_of_pos_left (lower_flight.trans_le hl) day_pos
  have hb := mul_lt_mul_of_pos_left (lt_of_le_of_lt hu upper_flight) day_pos
  refine abs_lt.mpr ⟨?_,?_⟩
  · linarith only [ha,show 27.10725 < day * 110581.28 by norm_num [day]]
  · linarith only [hb,show day * 110581.56 < 27.10735 by norm_num [day]]

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
