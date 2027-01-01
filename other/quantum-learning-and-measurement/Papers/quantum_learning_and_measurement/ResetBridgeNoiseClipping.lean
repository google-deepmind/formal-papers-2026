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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseUniformAngle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Clipping arbitrary coherence radii from below before averaging angles
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Angle
open Finset Real

variable {ι : Type} [DecidableEq ι] {i j : ι} {a b : ι → ℝ} {S : Finset ι}


/-- `clip` is given by `arccos (max v ‖multiplier v Z‖)`. -/
def clip (v : ℝ) (Z : Mat Wire) := arccos (max v ‖multiplier v Z‖)

lemma clipped (v : ℝ) (Z : Mat Wire) : clip v Z ∈ Set.Icc 0 (arccos v) :=
  ⟨arccos_nonneg _,arccos_le_arccos (le_max_left _ _)⟩

lemma radius (hv : Valid v) {Z : Mat Wire} (hZ : cross channelSpace Z) :
    ‖multiplier v Z‖ ≤ cos (clip v Z) := by
  rw [clip,cos_arccos ((show -1 ≤ v by linarith only [hv.1]).trans (le_max_left _ _))
    (max_le hv.2.le (multiplier_le hv hZ))]
  exact le_max_right _ _

lemma transverse (hv : Valid v) (Z : Mat Wire) :
    min (√(1-v^2)) (√(1-‖multiplier v Z‖^2)) = sin (clip v Z) := by
  rw [clip,sin_arccos]
  rcases le_total v ‖multiplier v Z‖ with h|h
  · rw [max_eq_right h,min_eq_right (sqrt_le_sqrt
      (sub_le_sub_left (pow_le_pow_left₀ hv.1.le h _) _))]
  · rw [max_eq_left h,min_eq_left (sqrt_le_sqrt
      (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) h _) _))]

variable {Ω : Type} [Fintype Ω] {Z : Fin m → Mat Wire} {E : Ω → Mat Q}

theorem clipping (hv : Valid v) (hZ : ∀ i, cross channelSpace (Z i))
    (he : ∀ y, (E y).PosSemidef) (ht : ∑ y, E y = 1) :
    √(protectedInfo (uniform m v) (uniform m 1) Z E) ≤
      v/√(loss v) * gain univ (fun i => clip v (Z i)) := by
  refine (Fringe.each hv hZ he ht).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hv.1.le (sqrt_nonneg _))
  refine sum_le_sum fun i _ => ?_
  rw [← transverse hv]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => radius hv (hZ j)))
    (le_min (sqrt_nonneg _) (sqrt_nonneg _))

theorem smoothed_bound (hv : Valid v) (hm : 0 < m) (hZ : ∀ i, cross channelSpace (Z i))
    (he : ∀ y, (E y).PosSemidef) (ht : ∑ y, E y = 1) :
    protectedInfo (uniform m v) (uniform m 1) Z E ≤ formula m v := by
  have ha : (fun i => clip v (Z i)) ∈ region (Fin m) v := fun _ => clipped _ _
  have h := pow_le_pow_left₀ (sqrt_nonneg _) (clipping hv hZ he ht) 2
  exact (sqrt_le_iff.mp le_rfl).2.trans (h.trans (optimal_angle hv hm ha))

end Angle
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
