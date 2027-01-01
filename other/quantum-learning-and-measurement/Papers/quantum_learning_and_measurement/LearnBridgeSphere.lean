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

public import Papers.quantum_learning_and_measurement.LearnBridgeAngularMean
public import Papers.quantum_learning_and_measurement.LearnBridgeTransform
public import Papers.quantum_learning_and_measurement.LearnBridgeScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The normalized directional readout

Each outcome consists of an integer i (one less than the row dimension)
and a rectangular matrix U of Frobenius norm one. The reporting rule
depends only on this direction and i.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory Metric

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {i t : ℕ}
  {s : ℝ} {Q : Mat D} {v : Vec D}

/-- `directionDensity` is given by `coefficient (area D i) t • density t i u.val`. -/
def directionDensity (t i : ℕ) (u : CircleGrid D i) :=
  coefficient (area D i) t • density t i u.val

theorem directionDensity_nonneg (t i : ℕ) (u : CircleGrid D i) :
    0 ≤ directionDensity t i u :=
  smul_nonneg (coefficient_pos (area_pos D i) t).le (density_nonneg _ _ _)

omit [Nonempty D] [DecidableEq D] in
theorem unit_gram (u : CircleGrid D i) : Mixed (gram u.val) := by
  refine ⟨gram_nonneg _, ?_⟩
  rw [gram_trace, norm_eq_of_mem_sphere, Complex.ofReal_one, one_pow]

omit [Fintype D] [Nonempty D] [DecidableEq D] in
theorem scale_gram (x : Grid D (i + 1)) (r : ℝ) : gram (r • x) = r^2 • gram x := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, Complex.ofReal_pow]
  have h : rect ((r:ℂ) • x) = (r:ℂ) • rect x := by
    ext a b
    rfl
  rw [gram, gram, h, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

omit [Fintype D] [Nonempty D] [DecidableEq D] in
theorem copies_scale (X : Mat D) (r : ℝ) :
    copies t (r • X) = r^t • copies t X := by
  ext v w
  rw [copies_apply, Matrix.smul_apply, copies_apply]
  simp only [Matrix.smul_apply, Complex.real_smul, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, Complex.ofReal_pow]

omit [Nonempty D] in
theorem density_scale (t i : ℕ) (x : Grid D (i + 1)) (r : ℝ) :
    density t i (r • x) = r^(2*t) • density t i x := by
  rw [density, density, raw, raw, scale_gram, copies_scale, mul_smul_comm,
    smul_mul_assoc, pow_mul]

omit [Nonempty D] in
omit [DecidableEq D] in
theorem positive_shift (hq : IsStarProjection Q) (hs : s ≤ 1 / 4) (u : CircleGrid D i) :
    0 < 1 - s * mass Q (gram u.val) := by
  classical
  obtain ⟨h, h'⟩ := event_bounds hq (unit_gram u)
  linarith [mul_le_mul hs h' h (show (0:ℝ) ≤ 1/4 by norm_num)]

omit [Nonempty D] in
theorem scaled_tilt (t i : ℕ) (Q : Mat D) (s : ℝ) (u : CircleGrid D i) (r : ℝ) :
    Real.exp (-r^2) • (Real.exp (s * mass Q (gram (r • u.val))) • density t i (r • u.val)) =
    (r^(2*t) * Real.exp (-(1 - s * mass Q (gram u.val)) * r^2)) • density t i u.val := by
  rw [scale_gram, mass_comm, mass_smul, mass_comm (gram _), density_scale,
    smul_smul, ← Real.exp_add, smul_smul, mul_comm]
  congr 3
  ring

theorem directions_transform (t i : ℕ) (hq : IsStarProjection Q) (hs : s ≤ 1 / 4) :
    ∫ u, (1 - s * mass Q (gram u.val))⁻¹ ^ (area D i+t) •
      directionDensity t i u ∂surface D i =
    ∫ x, Real.exp (s * mass Q (gram x)) • density t i x ∂ginibre D (i+1) := by
  have he := integrate_directions (g := fun u => density t i u.val)
    (t := t) (density_moment_int t i hq hs) (positive_shift hq hs)
    (fun u r _ => scaled_tilt _ _ Q s u r)
  rw [he, ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun u => smul_comm _ _ _)

theorem directions_total (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D] (t i : ℕ) :
    ∫ u, directionDensity t i u ∂surface D i = shell D t i := by
  have h := directions_transform t i (Q := (1:Mat D)) (s := 0) (by simp) (by norm_num)
  simpa only [zero_mul, sub_zero, inv_one, one_pow, one_smul, Real.exp_zero, density_total] using h

theorem directional_law (t i : ℕ) (hv : ‖v‖ = 1) (hs : s ≤ 1 / 4) :
    ∫ u, (1 - s * mass (ray v) (gram u.val))⁻¹ ^ (area D i+t) •
      directionDensity t i u ∂surface D i =
      ((1 - s)⁻¹ ^ (i+1)) • (shell D t i * copies t (turn (ray v) (Complex.ofReal ((1 - s)⁻¹)))) :=
  (directions_transform t i (ray_projection hv) hs).trans (density_moment t i hv hs)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
