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

public import Papers.quantum_learning_and_measurement.KerrExterior
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact outer roots for the two noninteracting trajectories
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- Abbreviation for `7/10`. -/
abbrev spin : ℝ := 7/10
/-- Abbreviation for `3800`. -/
abbrev start : ℝ := 3800
/-- `incoming` is given by `l = 6 ∨ l = -6`. -/
def incoming (l : ℝ) := l = 6 ∨ l = -6
/-- `discr` is given by `l^4 - 16*(l-spin)^2`. -/
def discr (l : ℝ) := l^4 - 16*(l-spin)^2
/-- `inner` is given by `(l^2 - Real.sqrt (discr l))/4`. -/
def inner (l : ℝ) := (l^2 - Real.sqrt (discr l))/4
/-- `turn` is given by `(l^2 + Real.sqrt (discr l))/4`. -/
def turn (l : ℝ) := (l^2 + Real.sqrt (discr l))/4

theorem root_factor {l : ℝ} (h : incoming l) (r : ℝ) :
    radial spin 1 l 0 r = 2*r*(r-turn l)*(r-inner l) := by
  have hp : 0 ≤ discr l := by rcases h with rfl|rfl <;> norm_num [discr,spin]
  have hq := congrArg (fun x : ℝ => x*r) (Real.sq_sqrt hp)
  dsimp [discr] at hq
  unfold radial turn inner discr
  linear_combination hq / 8

theorem exact_turns :
    turn 6 ∈ Ioo 16.27392603 16.27392604 ∧
    turn (-6) ∈ Ioo 15.00915967 15.00915968 := by
  have sq (x y z : ℝ) (hx : 0 < z)
      (hy : 0 < y) (hl : x^2 < z) (hu : z < y^2) :
      x < Real.sqrt z ∧ Real.sqrt z < y := by
    constructor <;> nlinarith [Real.sqrt_pos.mpr hx,Real.sq_sqrt hx.le]
  have hp := sq 29.09570412 29.09570416 (discr 6) (by norm_num [discr,spin])
    (by norm_num) (by norm_num [discr,spin]) (by norm_num [discr,spin])
  have hm := sq 24.03663868 24.03663872 (discr (-6)) (by norm_num [discr,spin])
    (by norm_num) (by norm_num [discr,spin]) (by norm_num [discr,spin])
  unfold turn
  exact ⟨⟨by linarith [hp.1],by linarith [hp.2]⟩,⟨by linarith [hm.1],by linarith [hm.2]⟩⟩

theorem roots_order {l : ℝ} (h : incoming l) :
    inner l < 3 ∧ horizon spin < turn l ∧ 15 < turn l ∧ turn l < start := by
  have hs : turn l + inner l = 18 := by
    rcases h with rfl|rfl <;> unfold turn inner <;> ring
  have hb := (horizon_bounds spin).2
  unfold start
  rcases h with rfl|rfl
  · have h' := exact_turns.1
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [h'.1,h'.2]
  · have h' := exact_turns.2
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [h'.1,h'.2]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
