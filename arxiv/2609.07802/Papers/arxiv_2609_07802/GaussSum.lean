/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Gauss's sum `F(1) = ₂F₁(−1/2, −1/2; 1; 1) = 4/π`

With `a_m := (−1/2)_m / m!` the partial sums satisfy the closed form
`Σ_{m<N} a_m² = 4N²(4N−3) a_N²`, and `a_N = −c_N/(2N−1)` with `c_N = (1/2)_N/N!`, where
`c_N² (2N+1) = 1 / W_N` for Wallis' product `W_N → π/2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology

/-- `a_m = (−1/2)_m / m!`. -/
def gaussCoeff (m : ℕ) : ℝ := (ascPochhammer ℝ m).eval (-1 / 2) / (m.factorial : ℝ)

theorem gaussCoeff_def (m : ℕ) :
    gaussCoeff m = (ascPochhammer ℝ m).eval (-1 / 2) / (m.factorial : ℝ) := (rfl)

theorem gaussCoeff_zero : gaussCoeff 0 = 1 := by simp [gaussCoeff_def]

theorem gaussCoeff_succ (m : ℕ) :
    gaussCoeff (m + 1) = gaussCoeff m * (((m : ℝ) - 1 / 2) / ((m : ℝ) + 1)) := by
  rw [gaussCoeff_def, gaussCoeff_def, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `c_m := Π_{i<m} (2i+1)/(2i+2) = (1/2)_m/m!`. -/
def halfCoeff (m : ℕ) : ℝ := ∏ i ∈ range m, (2 * (i : ℝ) + 1) / (2 * i + 2)

theorem gaussCoeff_mul (m : ℕ) :
    gaussCoeff m * (2 * (m : ℝ) - 1) = -halfCoeff m := by
  induction m with
  | zero => simp [gaussCoeff_zero, halfCoeff]
  | succ m ih =>
    have hc : halfCoeff m = -(gaussCoeff m * (2 * (m : ℝ) - 1)) := by rw [ih]; ring
    rw [gaussCoeff_succ, halfCoeff, prod_range_succ, ← halfCoeff, hc]
    push_cast
    field_simp
    ring

theorem W_mul_halfCoeff (m : ℕ) :
    Real.Wallis.W m * (halfCoeff m ^ 2 * (2 * (m : ℝ) + 1)) = 1 := by
  induction m with
  | zero => simp [Real.Wallis.W, halfCoeff]
  | succ m ih =>
    have hr : Real.Wallis.W (m + 1) * (halfCoeff (m + 1) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) =
        Real.Wallis.W m * (halfCoeff m ^ 2 * (2 * (m : ℝ) + 1)) := by
      rw [Real.Wallis.W_succ, halfCoeff, prod_range_succ, ← halfCoeff]
      push_cast
      field_simp
      ring
    rw [hr, ih]

/-- The closed form of the partial sums. -/
theorem sum_gaussCoeff_sq (N : ℕ) :
    ∑ m ∈ range N, gaussCoeff m ^ 2 = 4 * (N : ℝ) ^ 2 * (4 * N - 3) * gaussCoeff N ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, gaussCoeff_succ]
    push_cast
    field_simp
    ring

private theorem tendsto_ratio :
    Tendsto (fun N : ℕ ↦ 4 * (N : ℝ) ^ 2 * (4 * N - 3) / ((2 * (N : ℝ) - 1) ^ 2 * (2 * N + 1)))
      atTop (𝓝 2) := by
  have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun N : ℕ ↦ 4 * (4 - 3 * (1 / (N : ℝ))) /
      ((2 - 1 / (N : ℝ)) ^ 2 * (2 + 1 / (N : ℝ)))) atTop (𝓝 (4 * (4 - 3 * 0) /
        ((2 - 0) ^ 2 * (2 + 0)))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul h0))
    · exact ((tendsto_const_nhds.sub h0).pow 2).mul (tendsto_const_nhds.add h0)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (2 * (N : ℝ) - 1) ≠ 0 := by linarith
  field_simp

/-- **Gauss's sum** (2.1) at `a = b = −1/2`, `c = 1`: `Σ ((−1/2)_m/m!)² = 4/π`. -/
theorem hasSum_gaussCoeff_sq : HasSum (fun m ↦ gaussCoeff m ^ 2) (4 / π) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ sq_nonneg _)]
  simp_rw [sum_gaussCoeff_sq]
  have hW := Real.Wallis.tendsto_W_nhds_pi_div_two
  have hinv : Tendsto (fun N ↦ (Real.Wallis.W N)⁻¹) atTop (𝓝 (π / 2)⁻¹) :=
    hW.inv₀ (by positivity)
  have := tendsto_ratio.mul hinv
  rw [show (2 : ℝ) * (π / 2)⁻¹ = 4 / π by field_simp; ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (2 * (N : ℝ) - 1) ≠ 0 := by linarith
  have hWN := W_mul_halfCoeff N
  have hWpos := Real.Wallis.W_pos N
  have ha : gaussCoeff N = -halfCoeff N / (2 * (N : ℝ) - 1) := by
    rw [← gaussCoeff_mul]; field_simp
  have hinvW : (Real.Wallis.W N)⁻¹ = halfCoeff N ^ 2 * (2 * (N : ℝ) + 1) :=
    (eq_inv_of_mul_eq_one_right hWN).symm
  rw [hinvW, ha]
  field_simp

theorem halfCoeff_zero : halfCoeff 0 = 1 := by simp [halfCoeff]

theorem halfCoeff_succ (m : ℕ) :
    halfCoeff (m + 1) = halfCoeff m * ((2 * (m : ℝ) + 1) / (2 * m + 2)) := by
  rw [halfCoeff, prod_range_succ, ← halfCoeff]

theorem halfCoeff_pos (m : ℕ) : 0 < halfCoeff m :=
  prod_pos fun i _ ↦ by positivity

/-- `π m c_m² < 1` for `m ≥ 1` (from the lower Wallis bound). -/
theorem pi_mul_halfCoeff_sq_lt (m : ℕ) (hm : 1 ≤ m) : π * m * halfCoeff m ^ 2 < 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hle := Real.Wallis.le_W m
  have hWN := W_mul_halfCoeff m
  have hc := halfCoeff_pos m
  have hW : Real.Wallis.W m = 1 / (halfCoeff m ^ 2 * (2 * m + 1)) := by
    field_simp; linarith
  rw [hW, le_div_iff₀ (by positivity)] at hle
  have h1 : π * halfCoeff m ^ 2 * (2 * m + 1) ^ 2 ≤ 2 * (2 * m + 2) := by
    have := hle; field_simp at this; nlinarith [Real.pi_pos]
  have h2 : (0 : ℝ) < (2 * m + 1) ^ 2 := by positivity
  nlinarith [Real.pi_pos, sq_nonneg (halfCoeff m)]

theorem gaussCoeff_ne_zero (m : ℕ) : gaussCoeff m ≠ 0 := by
  have h := gaussCoeff_mul m
  have : halfCoeff m ≠ 0 := (halfCoeff_pos m).ne'
  intro h0; rw [h0, zero_mul] at h; exact this (by linarith)

theorem gaussCoeff_sq_pos (m : ℕ) : 0 < gaussCoeff m ^ 2 := by
  have := gaussCoeff_ne_zero m; positivity

/-- Strict partial-sum bound: `Σ_{m≤n} a_m² < 4/π`. -/
theorem sum_gaussCoeff_sq_lt (n : ℕ) : ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 < 4 / π := by
  have hle := sum_le_hasSum (range (n + 2)) (fun i _ ↦ (sq_nonneg (gaussCoeff i)))
    hasSum_gaussCoeff_sq
  rw [sum_range_succ] at hle
  linarith [gaussCoeff_sq_pos (n + 1)]

end Papers.arxiv_2609_07802
