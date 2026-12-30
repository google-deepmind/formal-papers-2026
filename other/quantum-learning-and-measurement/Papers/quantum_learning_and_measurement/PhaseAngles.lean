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

public import Papers.quantum_learning_and_measurement.PhaseScaled
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rounding the phase and selecting among 32 exact SDP solutions

Use the nearest multiple of π/16, reduce the index modulo 32, and compare
the directed objective with the absolute score.
-/

open Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase

/-- Equally spaced phases, including phase zero. -/
def root32 (j : Fin 32) : ℂ := Complex.exp (((j.val : ℝ) * π / 16 : ℝ) * Complex.I)

lemma norm_root32 (j : Fin 32) : ‖root32 j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem cos_grid : 63 / 64 < Real.cos (π / 32) := by
  apply lt_of_lt_of_le _ Real.one_sub_sq_div_two_le_cos
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  linarith

theorem angle_grid (x : ℝ) :
    ∃ j : Fin 32, Real.cos (π / 32) ≤ Real.cos (x + j.val * π / 16) := by
  let t := -x * 16 / π
  let k := round t
  let q := k / 32
  have hn : 0 ≤ k % 32 := Int.emod_nonneg k (by norm_num)
  have hj : (k % 32).toNat < 32 := (Int.toNat_lt hn).mpr (Int.emod_lt_of_pos _ (by norm_num))
  let j : Fin 32 := ⟨_,hj⟩
  have he : (j.val : ℝ) + 32 * q = k := by
    have h : (j.val : ℤ) + 32 * q = k := by
      change ((k % 32).toNat : ℤ) + 32 * q = k
      rw [Int.toNat_of_nonneg hn]
      exact Int.emod_add_mul_ediv k 32
    exact_mod_cast h
  have ha : |x + k * π / 16| ≤ π / 32 := by
    have h : x + k * π / 16 = -(t - k) * (π/16) := by
      unfold t
      have hp := Real.pi_pos.ne'
      field_simp
      ring
    rw [h, abs_mul, abs_neg, abs_of_pos (show 0 < π / 16 by positivity)]
    apply (mul_le_mul_of_nonneg_right (abs_sub_round t)
      (show 0 ≤ π / 16 by positivity)).trans
    linarith
  refine ⟨j, ?_⟩
  have he' : x + j.val * π / 16 = x + k * π / 16 - q * (2 * π) := by
    rw [← he]
    ring
  rw [he', Real.cos_sub_int_mul_two_pi, ← Real.cos_abs (x + k * π / 16)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ha

lemma re_rotate (z : ℂ) (a : ℝ) :
    (Complex.exp (a * Complex.I) * z).re = Real.cos (z.arg + a) * ‖z‖ := by
  have h : Complex.exp (a * Complex.I) * z =
      Complex.exp (((z.arg + a : ℝ) : ℂ) * Complex.I) * (‖z‖ : ℂ) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    calc
      _ = Complex.exp (a * Complex.I) * ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by ring
  rw [h, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem phase_rounding (z : ℂ) :
    ∃ j : Fin 32, Real.cos (π / 32) * ‖z‖ ≤ (root32 j * z).re := by
  obtain ⟨j,hj⟩ := angle_grid z.arg
  refine ⟨j, ?_⟩
  rw [root32, re_rotate]
  exact mul_le_mul_of_nonneg_right hj (norm_nonneg _)

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {V : Submodule ℝ (Mat n)} {M : ℕ} {X₀ X₁ Z : Mat n}

lemma directed_le_score (M : ℕ) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hz : cross V Z) (j : Fin 32) : directed M X₀ X₁ (root32 j) Z ≤ score M X₀ X₁ Z := by
  apply div_le_div_of_nonneg_right _ (charge_pos M h₀ h₁ hz).le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_root32, one_mul])

lemma exists_directed (M : ℕ) (h₀ : proc V X₀) (h₁ : proc V X₁) (hz : cross V Z) :
    ∃ j : Fin 32, Real.cos (π / 32) * score M X₀ X₁ Z ≤ directed M X₀ X₁ (root32 j) Z := by
  obtain ⟨j,hj⟩ := phase_rounding ((X₁ * Z).trace - (X₀ * Z).trace)
  refine ⟨j, ?_⟩
  rw [score, directed, objective, ← mul_div_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _))
    (charge_pos M h₀ h₁ hz).le

/-- Each of the 32 returned blocks is an exact maximizer of its scaled SDP. -/
def gridSolutions (V : Submodule ℝ (Mat n)) (M : ℕ) (X₀ X₁ : Mat n)
    (u : Fin 32 → ℝ) (W : Fin 32 → Mat n) : Prop :=
  ∀ j, scaled V M X₀ X₁ (u j) (W j) ∧
    ∀ r Y, scaled V M X₀ X₁ r Y →
      objective M X₀ X₁ (root32 j) Y ≤ objective M X₀ X₁ (root32 j) (W j)

theorem gridSolutions_exist [Nonempty n] (M : ℕ) (hv : traceless V)
    (h₀ : proc V X₀) (h₁ : proc V X₁) : ∃ u W, gridSolutions V M X₀ X₁ u W := by
  choose u W h using fun j => scaled_attained M hv h₀ h₁ (root32 j)
  exact ⟨u,W,h⟩

variable [Nonempty n] {u : Fin 32 → ℝ} {W : Fin 32 → Mat n}

/-- Select the block with greatest actual score among the recovered blocks. -/
theorem gridSolutions.best (h : gridSolutions V M X₀ X₁ u W) (hv : traceless V)
    (h₀ : proc V X₀) (h₁ : proc V X₁) :
    ∃ j : Fin 32, cross V ((u j)⁻¹ • W j) ∧
      (∀ i, score M X₀ X₁ ((u i)⁻¹ • W i) ≤ score M X₀ X₁ ((u j)⁻¹ • W j)) ∧
      Real.cos (π / 32) * kappa V M X₀ X₁ ≤ score M X₀ X₁ ((u j)⁻¹ • W j) := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image
    (fun i => score M X₀ X₁ ((u i)⁻¹ • W i)) Finset.univ_nonempty
  refine ⟨j,(h j).1.recover.1,fun i => hj i (Finset.mem_univ i),?_⟩
  obtain ⟨Z,hz,hk⟩ := kappa_attained M hv h₀ h₁
  obtain ⟨i,hi⟩ := exists_directed M h₀ h₁ hz
  rw [hk] at hi
  apply le_trans _ (hj i (Finset.mem_univ i))
  apply le_trans _ (directed_le_score M h₀ h₁ (h i).1.recover.1 i)
  have hmax := (h i).2 _ _ (hz.scale M h₀ h₁)
  rw [objective_rescaled] at hmax
  apply (hi.trans hmax).trans_eq
  obtain ⟨Y,_,hu,hw⟩ := (scaled.parameterization h₀ h₁).mp (h i).1
  rw [hw, inv_smul_smul₀ (h i).1.positive.ne', hu, objective_rescaled]

theorem gridSolutions.guarantee (h : gridSolutions V M X₀ X₁ u W) (hv : traceless V)
    (h₀ : proc V X₀) (h₁ : proc V X₁) :
    ∃ j : Fin 32, cross V ((u j)⁻¹ • W j) ∧
      63/64 * kappa V M X₀ X₁ ≤ score M X₀ X₁ ((u j)⁻¹ • W j) := by
  obtain ⟨j,hz,_,hs⟩ := h.best hv h₀ h₁
  exact ⟨j,hz,(mul_le_mul_of_nonneg_right cos_grid.le (kappa_nonneg M hv h₀ h₁)).trans hs⟩


end Phase
end

end Papers.quantum_learning_and_measurement
