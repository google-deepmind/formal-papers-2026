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

public import Papers.quantum_learning_and_measurement.LearnBridgeNorm
public import Papers.quantum_learning_and_measurement.LearnBridgeSupport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite net in the metric of a positive definite matrix

The list of normalized physical directions depends only on the comparison
matrix. Accuracy on that list controls the full quadratic form with
a loss of exactly two.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {G W H : Mat D}
  {v : Vec D} {δ : ℝ}

theorem full_whiten (hg : 0 ≤ G) (hu : IsUnit G) :
    whiten G * G * whiten G = 1 := by
  apply hu.mul_left_cancel
  rw [mul_one, show whiten G * G * whiten G = supp G from rfl, mul_supp hg]

/-- `direction` is given by `‖act W v‖⁻¹ • act W v`. -/
def direction (W : Mat D) (v : Vec D) : Vec D := ‖act W v‖⁻¹ • act W v

theorem direction_unit (hw : W * G * W = 1) (hv : ‖v‖ = 1) :
    ‖direction W v‖ = 1 := by
  have hi : G * W * W = 1 := mul_eq_one_comm.mp (by rw [← mul_assoc]; exact hw)
  have hn : 0 < ‖act W v‖ := by
    apply norm_pos_iff.mpr
    intro h
    have ha : v = 0 := by
      calc
        _ = act (G * W * W) v := by rw [hi, act_one]
        _ = 0 := by rw [act_mul, h, map_zero]
    rw [ha, norm_zero] at hv
    exact zero_ne_one hv
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne']

theorem direction_test (hW : IsSelfAdjoint W) (hw : W * G * W = 1) (hv : ‖v‖ = 1)
    (he : |mass (ray (direction W v)) H| ≤ δ * mass (ray (direction W v)) G) :
    |mass (ray v) (star W * H * W)| ≤ δ := by
  have hn : 0 < ‖act W v‖ := by
    have hp := direction_unit hw hv
    by_contra! h
    have hz := le_antisymm h (norm_nonneg _)
    simp [direction, hz] at hp
  rw [direction, ray_scale, ray_scale, abs_mul, abs_of_nonneg (sq_nonneg _),
    mul_left_comm δ] at he
  have hh := le_of_mul_le_mul_left he (show 0 < ‖act W v‖⁻¹ ^ 2 by positivity)
  have hk : star W * G * W = 1 := by rw [hW.star_eq, hw]
  rwa [ray_sandwich, ray_sandwich _ G, hk, ray_one, hv, one_pow, mul_one] at hh

theorem unwrap (hW : IsSelfAdjoint W) (hw : W * G * W = 1)
    (h : ∀ v : Vec D, ‖v‖ = 1 → |mass (ray v) (star W * H * W)| ≤ δ) (v : Vec D) :
    |mass (ray v) H| ≤ δ * mass (ray v) G := by
  have he : ∀ x : Vec D, ‖x‖ = 1 →
      |mass (ray x) (star W * H * W)| ≤ δ * mass (ray x) (star W * G * W) := by
    intro x hx
    have hh : star W * G * W = 1 := by rw [hW.star_eq, hw]
    rw [hh, ray_one, hx, one_pow, mul_one]
    exact h x hx
  have hc := rescale_ray he (act (G * W) v)
  rwa [← ray_sandwich, ← ray_sandwich _ G, ← act_mul, ← mul_assoc, hw, act_one] at hc

theorem relative_net (hg : 0 ≤ G) (hu : IsUnit G) :
    ∃ S : Finset (Vec D), S.card ≤ 9 ^ (2 * Fintype.card D) ∧
      (∀ x ∈ S, ‖x‖ = 1) ∧
      ∀ H : Mat D, IsSelfAdjoint H → ∀ δ : ℝ, 0 ≤ δ →
      (∀ x ∈ S, |mass (ray x) H| ≤ δ * mass (ray x) G) →
      ∀ v : Vec D, |mass (ray v) H| ≤ (2 * δ) * mass (ray v) G := by
  classical
  obtain ⟨U, hu', hv, hn⟩ := unit_net D
  let W := whiten G
  have hW : IsSelfAdjoint W := whiten_self _
  have hw : W * G * W = 1 := full_whiten hg hu
  refine ⟨U.image (direction W), card_image_le.trans hu', ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact direction_unit hw (hv x hx)
  intro H hh δ hd he
  apply unwrap hW hw
  intro v h
  have ha : IsSelfAdjoint (star W * H * W) := by
    unfold IsSelfAdjoint
    rw [star_mul, star_mul, star_star, hh.star_eq, mul_assoc]
  refine (ray_norm _ h).trans (norm_from_net hv hn ha hd ?_)
  intro x hx
  exact direction_test hW hw (hv x hx) (he _ (mem_image_of_mem _ hx))


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
