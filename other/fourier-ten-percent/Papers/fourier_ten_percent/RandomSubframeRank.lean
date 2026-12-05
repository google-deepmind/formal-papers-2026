/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Finite complex-matrix support estimates for the thinning proof of random subframe rank. -/

namespace Papers.fourier_ten_percent

public section

namespace RandomSubframeRank
open Finset Matrix
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem row_energy (A : Matrix I I ℂ) (i : I) :
    ((A * Aᴴ) i i).re = ∑ j, Complex.normSq (A i j) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum]

/-- Off-diagonal Frobenius energy bounds the multiplicity of a compressed
eigenspace. The selected eigenvectors occupy columns of a full unitary basis. -/
theorem support_energy (A U : Matrix I I ℂ) (E : Finset I) (b μ : ℝ)
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (hdiag : ∀ i, A i i = 0)
    (hentry : ∀ i l, i ≠ l → Complex.normSq (A i l) ≤ μ ^ 2)
    (heig : ∀ i, ∀ j ∈ E, (A * U) i j = (b : ℂ) * U i j) :
    (E.card : ℝ) * b ^ 2 ≤
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * μ ^ 2 := by
  classical
  have hrow (i : I) : (∑ l, Complex.normSq (A i l)) ≤ ((Fintype.card I : ℝ) - 1) * μ ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag]
    simp only [map_zero, add_zero]
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase i, μ ^ 2 :=
        Finset.sum_le_sum (fun l hl => hentry i l (Finset.ne_of_mem_erase hl).symm)
      _ = _ := by
        have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
        simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ Fintype.card I)]
  have hunit (j : I) : ∑ i, Complex.normSq (U i j) = 1 := by
    have h := row_energy Uᴴ j
    simpa [Matrix.conjTranspose_apply, Complex.star_def, hU'] using h.symm
  have hmul : (A * U) * (A * U)ᴴ = A * Aᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]
  have hselected (i : I) : (∑ j ∈ E, Complex.normSq ((A * U) i j)) ≤
      ∑ j, Complex.normSq (A i j) := by
    calc
      _ ≤ ∑ j, Complex.normSq ((A * U) i j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun j _ _ => Complex.normSq_nonneg _)
      _ = _ := by rw [← row_energy, ← row_energy, hmul]
  calc
    _ = ∑ j ∈ E, ∑ i, Complex.normSq ((A * U) i j) := by
      symm
      calc
        _ = ∑ j ∈ E, ∑ i, b ^ 2 * Complex.normSq (U i j) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp_rw [heig _ j hj, Complex.normSq_mul, Complex.normSq_ofReal, sq]
        _ = _ := by simp_rw [← Finset.mul_sum, hunit]; simp [mul_comm]
    _ = ∑ i, ∑ j ∈ E, Complex.normSq ((A * U) i j) := Finset.sum_comm
    _ ≤ ∑ i, ∑ j, Complex.normSq (A i j) := Finset.sum_le_sum fun i _ => hselected i
    _ ≤ ∑ _ : I, ((Fintype.card I : ℝ) - 1) * μ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp [mul_assoc]


/-- An interior coordinate occurring once forces the whole Bernoulli product moment to zero.
The sum is the exact finite product probability space with arbitrary common mean δ. -/
theorem singleton_moment {I : Type*} [Fintype I] [DecidableEq I] (δ : ℝ)
    (e : I → ℕ) (i : I) (h : e i = 1) :
    (∑ s : I → Bool, ∏ j,
      ((if s j then δ else 1 - δ) * ((if s j then 1 else 0) - δ) ^ (e j))) = 0 := by
  classical
  let w (j : I) (b : Bool) : ℝ :=
    (if b then δ else 1 - δ) * ((if b then 1 else 0) - δ) ^ (e j)
  change (∑ s : I → Bool, ∏ j, w j (s j)) = 0
  have factor : (∑ s : I → Bool, ∏ j, w j (s j)) = ∏ j, ∑ b : Bool, w j b := by
    exact (Fintype.prod_sum w).symm
  rw [factor]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [w, h]
  ring

/-- The two roots at a common direction are separated exactly below the dimension threshold. -/
theorem plane_characteristic (a δ x s : ℝ) (hs : s ^ 2 = x * (1 - x)) :
    let d₁ := (x - a) * (1 - δ)
    let d₂ := (1 - x - a) * (-δ)
    d₁ + d₂ = x - a - δ + 2 * a * δ ∧
    d₁ * d₂ - (s * (-δ)) * (s * (1 - δ)) = a * (1 - a) * δ * (1 - δ) := by
  dsimp
  constructor
  · ring
  · linear_combination (1 - δ) * δ * hs

theorem common_root_gap (a δ : ℝ) (h : a + δ < 1) :
    a * δ < (1 - a) * (1 - δ) := by nlinarith

/-- The algebraic contradiction after random deletion captures a fixed amount
of every unit vector in the small-eigenvalue space. -/
theorem captured_energy {θ error projected captured : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (small : error ≤ θ / 8)
    (project : 1 - error ≤ projected) (hit : θ / 2 * projected ≤ captured)
    (vanish : captured ≤ error) : False := by
  have h : θ / 2 * (1 - θ / 8) ≤ error :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : 1 - θ / 8 ≤ projected) (by linarith))
      (hit.trans vanish)
  nlinarith [mul_nonneg (sub_nonneg.mpr hθ') hθ.le]


end RandomSubframeRank

end

end Papers.fourier_ten_percent
