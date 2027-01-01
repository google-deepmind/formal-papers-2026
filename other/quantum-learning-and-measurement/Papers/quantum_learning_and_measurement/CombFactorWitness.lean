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

public import Papers.quantum_learning_and_measurement.CombFactorDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Admissible near-saturating dual tests

For the outer polynomial factor V, the exact inverse test would decay
only to first order. We multiply by t/(t + i x) for t > 0 and construct
the rational disk representation including the removable point at one.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Polynomial Filter
open scoped Matrix Topology

variable {κ t : ℝ} {I : Type}

/-- The regularizer as a function of real frequency. -/
def damping (t x : ℝ) : ℂ := (t : ℂ) / (t + Complex.I * x)

theorem damping_denom (ht : 0 < t) (x : ℝ) : (t : ℂ) + Complex.I * x ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  exact ht.ne' (by simpa using hr)

theorem damping_le (ht : 0 < t) (x : ℝ) : ‖1 - damping t x‖ ≤ 1 := by
  rw [damping, one_sub_div (damping_denom ht x), add_sub_cancel_left, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (damping_denom ht x)), one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith only [sq_nonneg t]

theorem damping_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => damping (n + 1) x) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ((h.const_mul (Complex.I * x)).const_add 1).inv₀ (by simp)
  simp only [mul_zero, add_zero, inv_one] at ht
  apply ht.congr
  intro n
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  rw [damping, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    ← mul_div_assoc, mul_one, one_add_div hn, inv_div]

/-- Polynomial denominator in the disk coordinate. -/
def regulator (κ t : ℝ) : ℂ[X] := C (t : ℂ) * (1 - X) + C (κ : ℂ) * (1 + X)

theorem regulator_eval (κ t : ℝ) (z : ℂ) :
    (regulator κ t).eval z = t * (1 - z) + κ * (1 + z) := by
  simp [regulator]

theorem regulator_nonzero (hk : 0 < κ) (ht : 0 < t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (regulator κ t).eval z ≠ 0 := by
  have h := (Complex.abs_re_le_norm z).trans hz
  obtain ⟨hl, hu⟩ := abs_le.mp h
  intro he
  have hr := congrArg Complex.re he
  rw [regulator_eval] at hr
  replace hr : t * (1 - z.re) + κ * (1 + z.re) = 0 := by simpa using hr
  rcases hu.eq_or_lt with hu | hu
  · rw [hu] at hr
    linarith
  · linarith only [hr, mul_pos ht (sub_pos.mpr hu),
      mul_nonneg hk.le (by linarith : 0 ≤ 1 + z.re)]

theorem regulator_at_cayley (hk : 0 < κ) (t x : ℝ) :
    (regulator κ t).eval (cayley κ x) =
      (1 - cayley κ x) * (t + Complex.I * x) := by
  have hi := (div_eq_iff (sub_ne_zero.mpr (cayley_ne_one hk x))).mp (inverse_cayley hk x)
  have h' : κ * (1 + cayley κ x) = (1 - cayley κ x) * (Complex.I * x) := by
    calc
      _ = -(Complex.I^2) * κ * (cayley κ x + 1) := by rw [Complex.I_sq]; ring
      _ = -(Complex.I * (κ * Complex.I * (cayley κ x + 1))) := by ring
      _ = _ := by rw [hi]; ring
  rw [regulator_eval, h']
  ring

/-- The divided difference is itself polynomial. -/
def divided (P : Matrix I I ℂ[X]) : Matrix I I ℂ[X] :=
  P.map (fun p => (p - C (p.eval 1)) /ₘ (X - C 1))

theorem divided_eq (P : Matrix I I ℂ[X]) (z : ℂ) :
    (z - 1) • value (divided P) z = value P z - value P 1 := by
  ext i j
  let p := P i j - C ((P i j).eval 1)
  have hroot : p.IsRoot 1 := by
    change p.eval 1 = 0
    simp [p]
  have h := congrArg (eval z) (mul_divByMonic_eq_iff_isRoot.mpr hroot)
  rw [eval_mul, eval_sub, eval_X, eval_C] at h
  unfold p at h
  rw [eval_sub, eval_C] at h
  exact h

variable [Fintype I] [DecidableEq I]

/-- The trial on the real line is the pullback of this matrix. -/
def certificate (κ t : ℝ) (P : Matrix I I ℂ[X]) (z : ℂ) : Matrix I I ℂ :=
  (-(t : ℂ) / (regulator κ t).eval z) • (value (divided P) z * (value P z)⁻¹)

theorem certificate_rational (hk : 0 < κ) (ht : 0 < t)
    {P : Matrix I I ℂ[X]} (hp : Outer P) : RationalMatrix (certificate κ t P) := by
  intro i j
  refine ⟨C (-(t : ℂ)) * (divided P * P.adjugate) i j, regulator κ t * P.det, ?_, ?_⟩
  · intro z hz
    rw [eval_mul]
    exact mul_ne_zero (regulator_nonzero hk ht hz) (hp z hz)
  · intro z
    have hv : value (divided P * P.adjugate) z =
        value (divided P) z * value P.adjugate z := (evalRingHom z).mapMatrix.map_mul _ _
    dsimp only
    rw [certificate, Matrix.inv_def, Ring.inverse_eq_inv, det_value, adjugate_value,
      Matrix.mul_smul, ← hv, Matrix.smul_apply, Matrix.smul_apply, value_apply,
      smul_eq_mul, smul_eq_mul, eval_mul, eval_C, eval_mul, div_eq_mul_inv, div_eq_mul_inv,
      _root_.mul_inv_rev]
    ring

theorem certificate_eq (hk : 0 < κ) (t x : ℝ) (P : Matrix I I ℂ[X]) :
    pullback κ (certificate κ t P) x = damping t x •
      ((value P (cayley κ x) - value P 1) * (value P (cayley κ x))⁻¹) := by
  rw [pullback, certificate, regulator_at_cayley hk, ← divided_eq,
    Matrix.smul_mul, smul_smul, smul_smul, damping]
  congr 1
  have h := sub_ne_zero.mpr (cayley_ne_one hk x)
  rw [show 1 - cayley κ x = -(cayley κ x - 1) by ring, div_eq_mul_inv,
    _root_.mul_inv_rev, inv_neg, div_eq_mul_inv]
  field_simp

theorem certificate_residual (hk : 0 < κ) (t x : ℝ) (F : Matrix I I ℂ)
    {P : Matrix I I ℂ[X]} (hp : Outer P) :
    residual κ F (value P) (value P 1) (pullback κ (certificate κ t P)) x =
      ‖1 - damping t x‖^2 * weight F (value P (cayley κ x) - value P 1) := by
  rw [residual, certificate_eq hk, Matrix.smul_mul, Matrix.mul_assoc,
    nonsing_inv_mul _ (hp.unit (cayley_norm hk x).le), Matrix.mul_one,
    ← weight_smul, sub_smul, one_smul]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
