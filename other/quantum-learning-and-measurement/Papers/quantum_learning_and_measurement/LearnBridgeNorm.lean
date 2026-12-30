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

public import Papers.quantum_learning_and_measurement.LearnBridgeForms
public import Papers.quantum_learning_and_measurement.LearnBridgeNet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovering a simultaneous Hermitian bound from a short list

At distance one quarter on the sphere the variation of a quadratic
form costs at most half the operator norm. The conclusion bounds
all directions, including those selected after reading the data.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {X : Mat D}
  {v w : Vec D} {δ : ℝ}

theorem interval_norm (hx : IsSelfAdjoint X) (hd : 0 ≤ δ)
    (h : -(δ • (1 : Mat D)) ≤ X ∧ X ≤ δ • (1 : Mat D)) : ‖X‖ ≤ δ := by
  let A := δ • (1 : Mat D)
  have ha : Commute A X := (Commute.one_left _).smul_left _
  have h₁ : 0 ≤ A + X := neg_le_iff_add_nonneg'.mp h.1
  have h₂ : 0 ≤ A - X := sub_nonneg.mpr h.2
  have hc : Commute (A + X) (A - X) :=
    ((Commute.refl A).sub_right ha).add_left (ha.symm.sub_right (Commute.refl X))
  have hm := hc.mul_nonneg h₁ h₂
  rw [← ha.mul_self_sub_mul_self_eq, sub_nonneg] at hm
  rw [← sq_le_sq₀ (norm_nonneg X) hd, ← hx.norm_mul_self,
    CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) hx.mul_self_nonneg]
  apply hm.trans_eq
  rw [Algebra.algebraMap_eq_smul_one, sq, show A = _ from rfl, smul_mul_assoc,
    mul_smul_comm, one_mul, smul_smul]

theorem ray_variation (X : Mat D) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |mass (ray v) X - mass (ray w) X| ≤ 2 * ‖X‖ * dist v w := by
  have hh : inner ℂ v (act X v) - inner ℂ w (act X w) =
      inner ℂ (v-w) (act X v) + inner ℂ w (act X (v-w)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [ray_eval, ray_eval, ← Complex.sub_re, hh, dist_eq_norm]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (act_norm _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (act_norm _ _) (norm_nonneg _))).trans
  rw [hv, hw]
  exact le_of_eq (by ring)

theorem ray_norm (X : Mat D) (hv : ‖v‖ = 1) : |mass (ray v) X| ≤ ‖X‖ := by
  rw [ray_eval]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (act_norm _ _) (norm_nonneg _)).trans
  rw [hv, mul_one, one_mul]

theorem norm_from_net {S : Finset (Vec D)} (hS : ∀ w ∈ S, ‖w‖ = 1)
    (hn : ∀ v : Vec D, ‖v‖ = 1 → ∃ w ∈ S, dist v w ≤ 1/4)
    (hx : IsSelfAdjoint X) (hd : 0 ≤ δ) (he : ∀ w ∈ S, |mass (ray w) X| ≤ δ) :
    ‖X‖ ≤ 2 * δ := by
  have hh : ‖X‖ ≤ δ + ‖X‖ / 2 := by
    apply interval_norm hx (by positivity)
    apply interval_rays hx (IsSelfAdjoint.one _)
    intro v hv
    obtain ⟨w, hw, hdist⟩ := hn v hv
    have h := (ray_variation X hv (hS w hw)).trans
      (mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 * ‖X‖ by positivity))
    rw [ray_one, hv, one_pow, mul_one]
    have h₁ := abs_sub_abs_le_abs_sub (mass (ray v) X) (mass (ray w) X)
    linarith only [h, he w hw, h₁]
  linarith only [hh]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
