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

public import Papers.quantum_learning_and_measurement.PaperFigureRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integer mesh error after one compressed segment
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

/-- `decode` is given by `(u : ℝ) / mesh`. -/
def decode (u : ℕ) := (u : ℝ) / mesh

lemma decode_nonneg (u : ℕ) : 0 ≤ decode u := by unfold decode; positivity

lemma step_square (u a : ℕ) :
    stretch (1/4) (decode u) (a+1)^2 = (stepRad u a:ℝ) / (mesh:ℝ)^2 := by
  rw [stretch_sq (by norm_num) (decode_nonneg _) (by positivity)]
  unfold decode stepRad mesh
  push_cast
  ring

theorem step_inside (u a : ℕ) :
    decode (progress u a) ≤ stretch (1/4) (decode u) (a+1) ∧
    stretch (1/4) (decode u) (a+1) ≤ decode (progress u a + 1) := by
  obtain ⟨hl,hu⟩ := progress_bounds u a
  constructor
  · apply (sq_le_sq₀ (decode_nonneg _) (stretch_nonneg _ _ _)).mp
    rw [step_square,decode,div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [sq]
    exact_mod_cast hl
  apply (sq_le_sq₀ (stretch_nonneg _ _ _) (decode_nonneg _)).mp
  rw [step_square,decode,div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [sq]
  exact_mod_cast hu.le

lemma step_lipschitz {u e a : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e) (ha : 0 ≤ a) :
    stretch (1/4) (u+e) a ≤ stretch (1/4) u a + e := by
  have h := stretch_lower (by norm_num : (0:ℝ)≤1/4) (by norm_num) hu ha
  apply (sq_le_sq₀ (stretch_nonneg _ _ _) (add_nonneg (stretch_nonneg _ _ _) he)).mp
  rw [stretch_sq (by norm_num) (by positivity) ha,add_sq (stretch _ _ _),
    stretch_sq (by norm_num) hu ha]
  linarith only [mul_le_mul_of_nonneg_right h he]

lemma decode_add (a b : ℕ) : decode (a+b) = decode a + decode b := by
  rw [decode,decode,decode,Nat.cast_add,add_div]

lemma next_segment {u a e : ℕ} {x : ℝ} (hl : decode u ≤ x) (hu : x ≤ decode (u + e)) :
    decode (progress u a) ≤ stretch (1/4) x (a+1) ∧
    stretch (1/4) x (a+1) ≤ decode (progress u a + (e+1)) := by
  obtain ⟨h1,h2⟩ := step_inside u a
  constructor
  · exact h1.trans (stretch_mono (by norm_num) (decode_nonneg _) (by positivity) hl)
  rw [decode_add] at hu
  refine (stretch_mono (by norm_num) ((decode_nonneg _).trans hl) (by positivity) hu).trans ?_
  refine (step_lipschitz (decode_nonneg u) (decode_nonneg e) (by positivity)).trans ?_
  rw [show progress u a + (e+1) = progress u a + 1 + e by omega,
    decode_add (progress u a + 1) e]
  exact add_le_add_left h2 _
end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
