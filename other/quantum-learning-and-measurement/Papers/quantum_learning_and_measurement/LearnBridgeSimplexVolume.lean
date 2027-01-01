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

public import Papers.quantum_learning_and_measurement.LearnBridgeSimplexPieces

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Factorial upper bounds for single and paired branch volumes
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}

/-- `closedCube` is given by `Set.univ.pi fun _ => Set.Icc 0 T`. -/
def closedCube (T : ℝ) (n : ℕ) : Set (Times n) := Set.univ.pi fun _ => Set.Icc 0 T

theorem closed_volume (T : ℝ) (n : ℕ) :
    volume (closedCube T n) = ENNReal.ofReal T ^ n := by
  rw [closedCube, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

theorem simplex_finite (T : ℝ) (n : ℕ) : volume (simplex T n) ≠ ∞ :=
  measure_ne_top_of_subset (show simplex T n ⊆ closedCube T n from Set.inter_subset_left)
    (by rw [closed_volume]; finiteness)

theorem simplex_volume (hT : 0 ≤ T) (n : ℕ) :
    volume.real (simplex T n) ≤ T^n / n.factorial := by
  have h (e : Perm n) : reorder e ⁻¹' simplex T n ⊆ closedCube T n := by
    intro x hx i _
    have he : reorder e x (e.symm i) ∈ Set.Icc 0 T := hx.1 _ (Set.mem_univ _)
    rwa [reorder_eval, Equiv.apply_symm_apply] at he
  have hb : volume (closedCube T n) ≠ ∞ := by rw [closed_volume]; finiteness
  have hh := sorted_volume (s := simplex T n) (fun _ hx => hx.2) (simplex_measurable T n) hb h
  have he : volume.real (closedCube T n) = T^n := by
    rw [Measure.real, closed_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal hT]
  rwa [he] at hh

theorem double_finite (T : ℝ) (q p : ℕ) :
    volume (simplex T q ×ˢ simplex T p) ≠ ∞ := by
  change (volume.prod volume) (simplex T q ×ˢ simplex T p) ≠ ∞
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top (simplex_finite T q) (simplex_finite T p)

theorem double_volume (hT : 0 ≤ T) (q p : ℕ) :
    volume.real (simplex T q ×ˢ simplex T p) ≤
      T^q / q.factorial * (T^p / p.factorial) := by
  change ((volume.prod volume) (simplex T q ×ˢ simplex T p)).toReal ≤ _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  exact mul_le_mul (simplex_volume hT q) (simplex_volume hT p)
    measureReal_nonneg (by positivity)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
