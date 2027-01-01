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

public import Papers.quantum_learning_and_measurement.VectorProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One adaptive branch

Work with subnormalized amplitudes. Removing a branch phase preserves the
probability slope and minimizes derivative energy. For a null amplitude the
convention here keeps its derivative energy as an upper bound. This avoids
dividing any conditional state by a vanishing probability.
-/

noncomputable section
namespace Phase.VectorMemory
open scoped InnerProductSpace ComplexConjugate
open Module

variable {p d : ℕ} {E W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- `phaseRate` is given by `(⟪x,y⟫_ℂ).im / ‖x‖ ^ 2`. -/
def phaseRate (x y : E) : ℝ := (⟪x,y⟫_ℂ).im / ‖x‖ ^ 2

/-- `phaseTangent` is given by `y - ((phaseRate x y : ℂ) * Complex.I) • x`. -/
def phaseTangent (x y : E) : E := y - ((phaseRate x y : ℂ) * Complex.I) • x

/-- `slope` is given by `2 * (⟪x,y⟫_ℂ).re`. -/
def slope (x y : E) : ℝ := 2 * (⟪x,y⟫_ℂ).re

/-- `budget` is given by `∑ i, ‖phaseTangent x (y i)‖ ^ 2`. -/
def budget (x : E) (y : Fin p → E) : ℝ := ∑ i, ‖phaseTangent x (y i)‖ ^ 2

lemma budget_nonneg (x : E) (y : Fin p → E) : 0 ≤ budget x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] lemma budget_zero (x : E) : budget x (fun _ : Fin p => 0) = 0 := by
  simp [budget, phaseTangent, phaseRate]

lemma tangent_inner (x y : E) : ⟪x, phaseTangent x y⟫_ℂ = ((⟪x,y⟫_ℂ).re : ℂ) := by
  by_cases hx : x = 0
  · simp [hx]
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  rw [phaseTangent, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, mul_right_comm,
    ← Complex.ofReal_mul, phaseRate, div_mul_cancel₀ _ hnorm]
  exact Complex.ext (by simp) (by simp)

lemma tangent_im (x y : E) : (⟪x, phaseTangent x y⟫_ℂ).im = 0 := by
  rw [tangent_inner, Complex.ofReal_im]

/-- Independent phase minimization, valid even at zero mass. -/
theorem tangent_min (x y : E) (r : ℝ) :
    ‖phaseTangent x y‖ ^ 2 ≤ ‖y - ((r : ℂ) * Complex.I) • x‖ ^ 2 := by
  let a := phaseRate x y - r
  have hid : y - ((r : ℂ) * Complex.I) • x =
      phaseTangent x y + ((a : ℂ) * Complex.I) • x := by
    simp only [a, Complex.ofReal_sub, sub_mul, sub_smul, phaseTangent]
    abel
  have hz : (⟪phaseTangent x y, ((a : ℂ) * Complex.I) • x⟫_ℂ).re = 0 := by
    rw [inner_smul_right, ← inner_conj_symm (phaseTangent x y) x, tangent_inner,
      Complex.conj_ofReal, mul_right_comm, ← Complex.ofReal_mul, Complex.mul_I_re]
    simp
  rw [hid, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, hz, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The single-outcome contribution to ordinary classical Fisher information.
Division by zero evaluates to zero. The slope also vanishes there. -/
theorem slope_energy (x y : E) : slope x y ^ 2 / ‖x‖ ^ 2 ≤ 4 * ‖phaseTangent x y‖ ^ 2 := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), div_zero]
    positivity
  have hl : |(⟪x,y⟫_ℂ).re| ≤ ‖x‖ * ‖phaseTangent x y‖ := by
    simpa only [tangent_inner, Complex.norm_real, Real.norm_eq_abs] using
      (norm_inner_le_norm (𝕜 := ℂ) x (phaseTangent x y))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hh
  rw [slope, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)]
  nlinarith only [hh]

/-- Raw derivative after preparation by V and the new call at the origin. -/
def callTangent (V : E →ₗᵢ[ℂ] Probe p W) (x : E) (y : Fin p → E) (i : Fin p) :
    Probe p W := V (y i) + kick i (V x)

lemma afterCall_cost (V : E →ₗᵢ[ℂ] Probe p W) (x : E) (y : Fin p → E) :
    budget (V x) (callTangent V x y) ≤
      ∑ i, ‖V (phaseTangent x (y i)) + kick i (V x)‖ ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  refine (tangent_min _ _ (phaseRate x (y i))).trans_eq ?_
  rw [callTangent, phaseTangent, map_sub, map_smul, sub_add_eq_add_sub]

/-- One-branch storage inequality for a complex memory of dimension at most d,
an arbitrary isometric preparation and a fresh workspace of any size. -/
theorem branch_growth [FiniteDimensional ℂ E] (hd : finrank ℂ E ≤ d)
    (V : E →ₗᵢ[ℂ] Probe p W) (x : E) (y : Fin p → E) :
    budget (V x) (callTangent V x y) ≤ budget x y + p * ‖x‖ ^ 2 +
      2 * Real.sqrt (((min p (d-1) : ℕ) : ℝ) * ‖x‖ ^ 2 * budget x y) := by
  have hi := interference V.toLinearMap.range (V x) (fun i => V (phaseTangent x (y i)))
    (fun i => kick i (V x)) (V.toLinearMap.mem_range_self x)
    (V.toLinearMap.finrank_range_le.trans hd) (fun i => V.toLinearMap.mem_range_self _)
    (fun i => by rw [V.inner_map_map]; exact tangent_im _ _)
    (fun i => kick_skew i (V x)) (fun z => kick_row z (V x)) (kick_energy (V x))
  have he := kick_energy (V x)
  simp only [V.norm_map] at hi he
  refine (afterCall_cost V x y).trans ?_
  simp_rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, V.norm_map, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  unfold budget
  linarith only [hi, he]

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
