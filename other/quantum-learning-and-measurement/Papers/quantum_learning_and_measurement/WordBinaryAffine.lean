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

public import Papers.quantum_learning_and_measurement.WordBinarySeries

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact two-point interpolation and its normalization

Both input multipliers are in the closed unit disk. The negative
quadratic term in the tangent bound cancels the entire Taylor error.
-/

noncomputable section
namespace QuantumLearning.WordBinary

variable {u : ℝ} {c d : ℂ}

/-- Fields of `Pair` for exact two-point interpolation and its normalization: `plus`, `minus`. -/
structure Pair (c d : ℂ) : Prop where
  /-- `Pair.plus` has type `‖c + d‖ ≤ 1`. -/
  plus : ‖c + d‖ ≤ 1
  /-- `Pair.minus` has type `‖c - d‖ ≤ 1`. -/
  minus : ‖c - d‖ ≤ 1

theorem Pair.energy (h : Pair c d) : ‖c‖ ^ 2 + ‖d‖ ^ 2 ≤ 1 := by
  have hp := pow_le_pow_left₀ (norm_nonneg _) h.plus 2
  have hm := pow_le_pow_left₀ (norm_nonneg _) h.minus 2
  rw [Complex.sq_norm, Complex.normSq_add] at hp
  rw [Complex.sq_norm, Complex.normSq_sub] at hm
  rw [Complex.sq_norm, Complex.sq_norm]
  linarith only [hp, hm]

theorem Pair.center (h : Pair c d) : ‖c‖ ≤ 1 := by
  nlinarith only [h.energy, sq_nonneg ‖d‖]

theorem Pair.half (h : Pair c d) : ‖d‖ ≤ 1 := by
  nlinarith only [h.energy, sq_nonneg ‖c‖]

theorem Pair.loss (h : Pair c d) : 0 ≤ 1 - c.re :=
  sub_nonneg.mpr ((Complex.re_le_norm c).trans h.center)

/-- `A` is given by `Complex.cosh (u * d) - c * B u d`. -/
def A (u : ℝ) (c d : ℂ) := Complex.cosh (u * d) - c * B u d

/-- `N` is given by `‖A u c d‖ + ‖B u d‖`. -/
def N (u : ℝ) (c d : ℂ) := ‖A u c d‖ + ‖B u d‖

/-- `affine` is given by `(A u c d + B u d * z) / (N u c d : ℂ)`. -/
def affine (u : ℝ) (c d z : ℂ) := (A u c d + B u d * z) / (N u c d : ℂ)

theorem interpolate_plus (u : ℝ) (c d : ℂ) :
    A u c d + B u d * (c + d) = Complex.exp (u * d) := by
  rw [A, mul_add, B_mul, ← Complex.cosh_add_sinh]
  ring

theorem interpolate_minus (u : ℝ) (c d : ℂ) :
    A u c d + B u d * (c - d) = Complex.exp (-(u * d)) := by
  rw [A, mul_sub, B_mul, ← Complex.cosh_sub_sinh]
  ring

theorem affine_pair (u : ℝ) (c d : ℂ) :
    affine u c d (c + d) = Complex.exp (u * d) / N u c d ∧
    affine u c d (c - d) = Complex.exp (-(u * d)) / N u c d := by
  simp only [affine, interpolate_plus, interpolate_minus, and_self]

theorem Pair.one_le (h : Pair c d) (u : ℝ) : 1 ≤ N u c d := by
  have he (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖A u c d + B u d * z‖ ≤ N u c d := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) hz) _
  have hp := he _ h.plus
  have hm := he _ h.minus
  rw [interpolate_plus, Complex.norm_exp] at hp
  rw [interpolate_minus, Complex.norm_exp, Complex.neg_re] at hm
  linarith only [hp, hm, Real.add_one_le_exp ((u : ℂ) * d).re,
    Real.add_one_le_exp (-((u : ℂ) * d).re)]

theorem Pair.tangent (h : Pair c d) (hu : u < 1) :
    ‖1 - (u : ℂ) * c‖ ≤
      1 - u + (2 * u * (1 - c.re) - u ^ 2 * ‖d‖ ^ 2) / (2 * (1 - u)) := by
  have he : ‖1 - (u : ℂ) * c‖ ^ 2 =
      1 + u ^ 2 * ‖c‖ ^ 2 - 2 * u * c.re := by
    simp [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul]
    ring
  have hp := mul_le_mul_of_nonneg_left h.energy (sq_nonneg u)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 2 * (1 - u))]
  linarith only [he, hp, sq_nonneg (‖1 - (u : ℂ) * c‖ - (1 - u))]

theorem Pair.triangle (h : Pair c d) (hu : 0 ≤ u) :
    N u c d ≤ ‖1 - (u : ℂ) * c‖ + u +
      (‖Complex.cosh (u * d) - 1‖ + 2 * ‖B u d - u‖) := by
  have ha : A u c d = (1 - (u : ℂ) * c) +
      ((Complex.cosh (u * d) - 1) - c * (B u d - u)) := by unfold A; ring
  have hb : ‖B u d‖ ≤ ‖B u d - u‖ + u := by
    simpa only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu] using
      norm_add_le (B u d - u) (u : ℂ)
  have hc : ‖c * (B u d - u)‖ ≤ ‖B u d - u‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h.center
  rw [N, ha]
  linarith only [norm_add_le (1 - (u : ℂ) * c)
    ((Complex.cosh (u * d) - 1) - c * (B u d - u)),
    norm_sub_le (Complex.cosh (u * d) - 1) (c * (B u d - u)), hb, hc]

theorem Pair.upper (h : Pair c d) (hu : 0 ≤ u) (hu' : u < 1) :
    N u c d ≤ 1 + u * (1 - c.re) / (1 - u) := by
  have hd : 0 < 1 - u := sub_pos.mpr hu'
  refine (h.triangle hu).trans ?_
  refine (add_le_add (add_le_add_left (h.tangent hu') u) (series_error h.half hu hu')).trans_eq ?_
  field_simp
  ring

theorem normalized_pair (h : Pair c d) (hu : 0 ≤ u) (hu' : u < 1) :
    1 ≤ N u c d ∧ N u c d ≤ 1 + u * (1 - c.re) / (1 - u) ∧
    affine u c d (c + d) = Complex.exp (u * d) / N u c d ∧
    affine u c d (c - d) = Complex.exp (-(u * d)) / N u c d :=
  ⟨h.one_le u, h.upper hu hu', affine_pair u c d⟩


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
