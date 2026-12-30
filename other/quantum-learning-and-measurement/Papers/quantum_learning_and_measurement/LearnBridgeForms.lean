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

public import Papers.quantum_learning_and_measurement.LearnBridgeScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quadratic tests and matrix order

The real trace pairing against a rank-one effect evaluates the Hermitian
form. A simultaneous bound on all unit vectors hence gives the two
matrix order inequalities, including singular input states.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open scoped InnerProductSpace
variable {D : Type*} [Fintype D] [DecidableEq D] {X H G : Mat D} {v : Vec D}

/-- `act` is given by `Matrix.toLpLin 2 2 X`. -/
def act (X : Mat D) := Matrix.toLpLin 2 2 X

theorem act_norm (X : Mat D) (v : Vec D) : ‖act X v‖ ≤ ‖X‖ * ‖v‖ :=
  X.l2_opNorm_mulVec v.ofLp

theorem act_mul (X Y : Mat D) (v : Vec D) : act (X * Y) v = act X (act Y v) := by
  simp only [act, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

theorem act_one (v : Vec D) : act 1 v = v := by
  simp [act]

omit [DecidableEq D] in
theorem ray_trace_mul (v : Vec D) (X : Mat D) :
    Matrix.trace (ray v * X) = star v.ofLp ⬝ᵥ (X *ᵥ v.ofLp) := by
  rw [ray, trace_mul_cycle, trace_mul_comm, conjTranspose_replicateCol,
    ← replicateCol_mulVec]
  simp [Matrix.trace]

theorem ray_eval (v : Vec D) (X : Mat D) :
    mass (ray v) X = (inner ℂ v (act X v)).re := by
  rw [mass, ray_trace_mul, EuclideanSpace.inner_eq_star_dotProduct, act, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, dotProduct_comm]

omit [DecidableEq D] in
theorem ray_scale (v : Vec D) (X : Mat D) (c : ℝ) :
    mass (ray (c • v)) X = c ^ 2 * mass (ray v) X := by
  classical
  rw [ray_eval, ray_eval, ← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul, sq, mul_assoc]

theorem ray_action (v : Vec D) (Y : Mat D) :
    ray (act Y v) = Y * ray v * star Y := by
  rw [ray, ray, act, Matrix.toLpLin_apply, WithLp.ofLp_toLp, replicateCol_mulVec,
    conjTranspose_mul, star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem ray_sandwich (v : Vec D) (X Y : Mat D) :
    mass (ray (act Y v)) X = mass (ray v) (star Y * X * Y) := by
  rw [ray_action, mass, mass, mul_assoc _ (star Y), trace_mul_comm, ← mul_assoc,
    ← mul_assoc, trace_mul_cycle]
theorem ray_one (v : Vec D) : mass (ray v) 1 = ‖v‖ ^ 2 := by
  rw [mass, mul_one, ray_trace, ← Complex.ofReal_pow, Complex.ofReal_re]

omit [DecidableEq D] in
theorem order_of_rays (hx : IsSelfAdjoint X)
    (h : ∀ v : Vec D, 0 ≤ mass (ray v) X) : 0 ≤ X := by
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hx.isHermitian, ?_⟩
  intro w
  let v : Vec D := WithLp.toLp 2 w
  have he := real_trace (ray_nonneg v).isSelfAdjoint hx
  rw [ray_trace_mul] at he
  change 0 ≤ star v.ofLp ⬝ᵥ (X *ᵥ v.ofLp)
  rw [← he]
  exact_mod_cast h v

omit [DecidableEq D] in
theorem rescale_ray {δ : ℝ}
    (he : ∀ v : Vec D, ‖v‖ = 1 → |mass (ray v) H| ≤ δ * mass (ray v) G)
    (v : Vec D) : |mass (ray v) H| ≤ δ * mass (ray v) G := by
  classical
  by_cases h : v = 0
  · simp [h, ray_eval]
  have hv := norm_pos_iff.mpr h
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  have hh := he _ hn
  rw [ray_scale, ray_scale, abs_mul, abs_of_nonneg (sq_nonneg _),
    mul_left_comm δ] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

omit [DecidableEq D] in
theorem interval_rays {δ : ℝ} (hh : IsSelfAdjoint H) (hg : IsSelfAdjoint G)
    (he : ∀ v : Vec D, ‖v‖ = 1 → |mass (ray v) H| ≤ δ * mass (ray v) G) :
    -(δ • G) ≤ H ∧ H ≤ δ • G := by
  classical
  have hd := IsSelfAdjoint.smul (IsSelfAdjoint.all δ) hg
  constructor
  · rw [← sub_nonneg]
    apply order_of_rays (hh.sub hd.neg)
    intro v
    rw [mass_comm, mass_sub, mass_comm H]
    have he' : mass (-(δ • G)) (ray v) = -(δ * mass (ray v) G) := by
      rw [← neg_smul, mass_smul, mass_comm G, neg_mul]
    rw [he', sub_nonneg]
    exact (abs_le.mp (rescale_ray he v)).1
  · rw [← sub_nonneg]
    apply order_of_rays (hd.sub hh)
    intro v
    rw [mass_comm, mass_sub, mass_smul, mass_comm G, mass_comm H, sub_nonneg]
    exact (abs_le.mp (rescale_ray he v)).2


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
