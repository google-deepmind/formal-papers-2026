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

public import Papers.quantum_learning_and_measurement.EchoObstructQubit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The even part of a one-slot observable and the separating functional

A single linear functional on unscaled Choi matrices is fixed across
the three inputs.  Its value at the center is left free.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexConjugate

/-- `echoSlope` is given by `z.re - 4*r^2*z.im`. -/
def echoSlope (r : ℝ) (z : ℂ) : ℝ := z.re - 4*r^2*z.im

theorem echoZ_pencil (x : ℝ) :
    echoZ x = (Real.cos x : ℂ) • (1 : Mat (Fin 2)) +
      ((Real.sin x : ℂ) * Complex.I) • echoPauliZ := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [echoZ, echoPauliZ, sub_eq_add_neg]

theorem echoChoi_even (x : ℝ) :
    echoChoi (echoZ x) + echoChoi (echoZ (-x)) =
      (2 * ↑(Real.cos x)^2 : ℂ) • echoChoi 1 +
      (2 * ↑(Real.sin x)^2 : ℂ) • echoChoi echoPauliZ := by
  rw [echoZ_pencil, echoZ_pencil, Real.cos_neg, Real.sin_neg]
  ext i j : 1
  apply Complex.ext <;>
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoChoi, choiOp, choiKet,
      vecMulVec, pow_two] <;> ring

variable (f : Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ)

theorem echoDisk (m : ℕ) (t : ℝ) :
    (f (echoChoi (echoZ t ^ m)) + f (echoChoi (echoZ (-t) ^ m))) / 2 =
      (Real.cos ((m : ℝ)*t) : ℂ)^2 * f (echoChoi (echoZ 0 ^ m)) +
      (Real.sin ((m : ℝ)*t) : ℂ)^2 * f (echoChoi echoPauliZ) := by
  rw [echoZ_pow, echoZ_pow, mul_neg, echoZ_zero, one_pow,
    ← map_add, echoChoi_even, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem echoSlope_disk (m : ℕ) (t r : ℝ) :
    (echoSlope r (f (echoChoi (echoZ t ^ m))) +
     echoSlope r (f (echoChoi (echoZ (-t) ^ m)))) / 2 =
      Real.cos ((m : ℝ)*t)^2 * echoSlope r (f (echoChoi (echoZ 0 ^ m))) +
      Real.sin ((m : ℝ)*t)^2 * echoSlope r (f (echoChoi echoPauliZ)) := by
  have h := congrArg (echoSlope r) (echoDisk f m t)
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, echoSlope, pow_two] at h
  unfold echoSlope
  linarith only [h]

theorem echoSlope_bound (r : ℝ) (z : ℂ) :
    echoSlope r z ≤ Real.sqrt (1 + 16*r^4) * ‖z‖ := by
  let a : ℂ := ⟨1, 4*r^2⟩
  have hn : ‖a‖ = Real.sqrt (1 + 16*r^4) := by
    rw [← Real.sqrt_sq (norm_nonneg a), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    dsimp [a]
    ring
  rw [show echoSlope r z = (a*z).re by simp [echoSlope, a]]
  exact (Complex.re_le_norm (a*z)).trans_eq (by rw [norm_mul, hn])

theorem echoSlope_max (r : ℝ) :
    IsGreatest (echoSlope r '' {z : ℂ | ‖z‖ ≤ 1}) (Real.sqrt (1 + 16*r^4)) := by
  let v := 1 + 16*r^4
  have hv : 0 < v := by unfold v; positivity
  have hs := Real.sqrt_pos.mpr hv
  have he := Real.sq_sqrt hv.le
  let z : ℂ := ⟨1 / Real.sqrt v, -4*r^2 / Real.sqrt v⟩
  refine ⟨⟨z, ?_, ?_⟩, ?_⟩
  · change ‖z‖ ≤ 1
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    field_simp
    unfold v at he ⊢
    linarith
  · change 1 / Real.sqrt v - 4*r^2*(-4*r^2 / Real.sqrt v) = Real.sqrt v
    field_simp
    unfold v at he ⊢
    linarith
  · rintro _ ⟨w, hw, rfl⟩
    exact (echoSlope_bound r w).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hw)

theorem echoSlope_coeff (r : ℝ) :
    Real.sqrt (1 + 16*r^4) ≤ 1 + 8*r^4 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [sq_nonneg (8*r^4)]⟩

theorem echoSlope_error {r e : ℝ} (hr : r ^ 2 ≤ 1 / 16) {z w : ℂ} (h : ‖z - w‖ ≤ e) :
    echoSlope r z ≤ echoSlope r w + 2*e := by
  have hc : Real.sqrt (1 + 16*r^4) ≤ 2 := by
    apply (echoSlope_coeff r).trans
    nlinarith [sq_nonneg (r^2)]
  have hh := (echoSlope_bound r (z-w)).trans (mul_le_mul hc h (norm_nonneg _) (by norm_num))
  simp only [echoSlope, Complex.sub_re, Complex.sub_im] at hh ⊢
  linarith


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
