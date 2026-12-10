/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Convolution
import Papers.arxiv_2609_07802.HalfCoeffAsymp
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# An exact decomposition of `S_n`

With `a_m = (−1/2)_m/m!`, `c_m = (1/2)_m/m!`, `h_j = (3/2)_j/j!`, `e_j = (5/2)_j/j!` and
`S_n = Σ_{m≤n} a_m² e_{n−m}`, two summations by parts (in the power-series ring) give
`S_n = (4/π) e_n − (1/π) h_n + Σ_{m≤n} U_m c_{n−m}` with the closed form
`U_m = (2m+1)² c_m² − (4m+3)/π`. This is the coefficient form of
`F(z) = 4/π − (1−z)/π + (1−z)² R(z)`. We also prove the convolution identity
`Σ_{m=1}^{n} c_{n−m}/m = c_n Σ_{k<n} 1/(k+1/2)`, i.e. `[zⁿ](1−z)^{−1/2}(−log(1−z))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset PowerSeries

/-- Discrete convolution `(f ⋆ g)_n = Σ_{m≤n} f_m g_{n−m}`. -/
def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ m ∈ range (n + 1), f m * g (n - m)

theorem conv_def (f g : ℕ → ℝ) (n : ℕ) :
    conv f g n = ∑ m ∈ range (n + 1), f m * g (n - m) := (rfl)

/-- Partial sums `Σ_{j≤n} f_j`. -/
def psum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n + 1), f j

theorem psum_def (f : ℕ → ℝ) (n : ℕ) : psum f n = ∑ j ∈ range (n + 1), f j := (rfl)

theorem conv_eq_coeff (f g : ℕ → ℝ) (n : ℕ) :
    conv f g n = coeff n (mk f * mk g) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i (mk f) *
    coeff j (mk g)), conv_def]
  simp only [coeff_mk]

theorem mk_psum (f : ℕ → ℝ) : mk (psum f) = mk f * mk (fun _ ↦ (1 : ℝ)) := by
  ext n
  rw [coeff_mk, ← conv_eq_coeff, conv_def, psum_def]
  simp

/-- Summation by parts: `f ⋆ (Σ g) = (Σ f) ⋆ g`. -/
theorem conv_psum (f g : ℕ → ℝ) (n : ℕ) : conv f (psum g) n = conv (psum f) g n := by
  rw [conv_eq_coeff, conv_eq_coeff, mk_psum, mk_psum]
  ring_nf

theorem conv_one (g : ℕ → ℝ) (n : ℕ) : conv 1 g n = psum g n := by
  rw [conv_def, psum_def, ← sum_range_reflect]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm
  simp only [Pi.one_apply, one_mul]
  congr 1
  omega

theorem conv_sub_left (f f' g : ℕ → ℝ) (n : ℕ) :
    conv (fun m ↦ f m - f' m) g n = conv f g n - conv f' g n := by
  simp only [conv_def, sub_mul, sum_sub_distrib]

theorem conv_const_mul_left (r : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    conv (fun m ↦ r * f m) g n = r * conv f g n := by
  simp only [conv_def, mul_sum, mul_assoc]

/-! ### Closed forms -/

theorem gaussCoeff_succ_eq (k : ℕ) :
    gaussCoeff (k + 1) = -halfCoeff k / (2 * ((k : ℝ) + 1)) := by
  have h := gaussCoeff_mul k
  rw [gaussCoeff_succ]
  field_simp
  linear_combination h

/-- `Σ_{j≤k} a_j² = (4k+1) c_k²`. -/
theorem psum_gaussCoeff_sq (k : ℕ) :
    psum (fun j ↦ gaussCoeff j ^ 2) k = (4 * (k : ℝ) + 1) * halfCoeff k ^ 2 := by
  rw [psum_def, sum_gaussCoeff_sq, gaussCoeff_succ_eq]
  push_cast
  field_simp
  ring

/-- `T_k := Σ_{j>k} a_j² = 4/π − (4k+1) c_k²`. -/
def tailT (k : ℕ) : ℝ := 4 / π - (4 * (k : ℝ) + 1) * halfCoeff k ^ 2

/-- `U_m := Σ_{k>m} T_k = (2m+1)² c_m² − (4m+3)/π`. -/
def tailU (m : ℕ) : ℝ := (2 * (m : ℝ) + 1) ^ 2 * halfCoeff m ^ 2 - (4 * (m : ℝ) + 3) / π

theorem tailT_def (k : ℕ) : tailT k = 4 / π - (4 * (k : ℝ) + 1) * halfCoeff k ^ 2 := (rfl)

theorem tailU_def (m : ℕ) :
    tailU m = (2 * (m : ℝ) + 1) ^ 2 * halfCoeff m ^ 2 - (4 * (m : ℝ) + 3) / π := (rfl)

theorem psum_tailT (m : ℕ) : psum tailT m = 1 / π - tailU m := by
  induction m with
  | zero =>
    simp only [psum_def, zero_add, range_one, tailT_def, sum_sub_distrib, sum_const,
      card_singleton, one_smul, sum_singleton, CharP.cast_eq_zero, mul_zero, halfCoeff_zero,
      one_pow, mul_one, one_div, tailU_def]
    ring
  | succ m ih =>
    rw [psum_def, sum_range_succ, ← psum_def, ih, tailT_def, tailU_def, tailU_def,
      halfCoeff_succ]
    push_cast
    field_simp
    ring

theorem psum_halfCoeff (n : ℕ) : psum halfCoeff n = hCoeff n := by
  induction n with
  | zero => simp [psum_def, halfCoeff_zero, hCoeff_zero]
  | succ n ih =>
    rw [psum_def, sum_range_succ, ← psum_def, ih, hCoeff_eq_halfCoeff, hCoeff_eq_halfCoeff,
      halfCoeff_succ (n + 1)]
    push_cast
    field_simp

theorem psum_hCoeff (n : ℕ) : psum hCoeff n = eCoeff n := by
  induction n with
  | zero => simp [psum_def, hCoeff_zero, eCoeff_zero]
  | succ n ih =>
    rw [psum_def, sum_range_succ, ← psum_def, ih]
    linarith [eCoeff_succ_sub n]

/-- **The decomposition** `S_n = (4/π) e_n − (1/π) h_n + Σ_{m≤n} U_m c_{n−m}`. -/
theorem convS_eq_decomp (n : ℕ) :
    convS n = 4 / π * eCoeff n - 1 / π * hCoeff n + conv tailU halfCoeff n := by
  have h1 : convS n = conv (fun m ↦ gaussCoeff m ^ 2) eCoeff n := by
    rw [convS_def, conv_def]
  have hE : eCoeff = psum hCoeff := funext fun n ↦ (psum_hCoeff n).symm
  have hH : hCoeff = psum halfCoeff := funext fun n ↦ (psum_halfCoeff n).symm
  have hPa : psum (fun j ↦ gaussCoeff j ^ 2) = fun m ↦ 4 / π * (1 : ℕ → ℝ) m - tailT m := by
    funext m
    rw [psum_gaussCoeff_sq, tailT_def]
    simp
  have hPT : psum tailT = fun m ↦ 1 / π * (1 : ℕ → ℝ) m - tailU m := by
    funext m
    rw [psum_tailT]
    simp
  have h2 : conv tailT hCoeff n = 1 / π * hCoeff n - conv tailU halfCoeff n := by
    rw [hH, conv_psum, hPT, conv_sub_left, conv_const_mul_left, conv_one]
  rw [h1, hE, conv_psum, hPa, conv_sub_left, conv_const_mul_left, conv_one, ← hE, h2]
  ring

/-! ### `[zⁿ] (1−z)^{−1/2} (−log(1−z)) = c_n Σ_{k<n} 1/(k+1/2)` -/

/-- `t_0 = 0`, `t_m = 1/m`: the coefficients of `−log(1−z)`. -/
def logCoeff (m : ℕ) : ℝ := if m = 0 then 0 else 1 / (m : ℝ)

theorem logCoeff_def (m : ℕ) : logCoeff m = if m = 0 then 0 else 1 / (m : ℝ) := (rfl)

private theorem conv_logCoeff_eq (k : ℕ) : conv logCoeff halfCoeff k =
    ∑ m ∈ range k, ((m : ℝ) + 1)⁻¹ * halfCoeff (k - (m + 1)) := by
  rw [conv_def, sum_range_succ']
  simp [logCoeff_def]

private theorem conv_logCoeff_succ (n : ℕ) :
    ((n : ℝ) + 1) * conv logCoeff halfCoeff (n + 1) =
      ((n : ℝ) + 1 / 2) * conv logCoeff halfCoeff n + halfCoeff n := by
  rw [conv_logCoeff_eq, conv_logCoeff_eq, mul_sum, mul_sum]
  have hL : ∀ m ∈ range (n + 1), ((n : ℝ) + 1) * (((m : ℝ) + 1)⁻¹ *
      halfCoeff (n + 1 - (m + 1))) =
        halfCoeff (n - m) + ((n : ℝ) - m) * ((m : ℝ) + 1)⁻¹ * halfCoeff (n - m) := by
    intro m _
    rw [show n + 1 - (m + 1) = n - m by omega]
    field_simp
    ring
  rw [sum_congr rfl hL, sum_add_distrib,
    sum_range_succ (fun m ↦ ((n : ℝ) - m) * ((m : ℝ) + 1)⁻¹ * halfCoeff (n - m)),
    sum_range_succ' (fun m ↦ halfCoeff (n - m))]
  simp only [sub_self, zero_mul, add_zero, Nat.sub_zero]
  have hR : ∀ m ∈ range n, halfCoeff (n - (m + 1)) +
      ((n : ℝ) - m) * ((m : ℝ) + 1)⁻¹ * halfCoeff (n - m) =
        ((n : ℝ) + 1 / 2) * (((m : ℝ) + 1)⁻¹ * halfCoeff (n - (m + 1))) := by
    intro m hm
    rw [mem_range] at hm
    obtain ⟨j, hj⟩ : ∃ j, n - (m + 1) = j := ⟨_, rfl⟩
    rw [show n - m = j + 1 by omega, hj, halfCoeff_succ]
    have hjm : (n : ℝ) = j + m + 1 := by exact_mod_cast (by omega : n = j + m + 1)
    rw [hjm]
    field_simp
    ring
  have hsum := sum_congr rfl hR
  rw [sum_add_distrib] at hsum
  linarith

/-- `Σ_{m=1}^{n} c_{n−m}/m = c_n Σ_{k<n} 1/(k+1/2)`. -/
theorem conv_logCoeff (n : ℕ) :
    conv logCoeff halfCoeff n = halfCoeff n * ∑ k ∈ range n, 1 / ((k : ℝ) + 1 / 2) := by
  induction n with
  | zero => simp [conv_def, logCoeff_def]
  | succ n ih =>
    have h := conv_logCoeff_succ n
    rw [ih] at h
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [sum_range_succ, halfCoeff_succ]
    field_simp
    rw [mul_comm] at h
    field_simp at h
    nlinarith [h]

end Papers.arxiv_2609_07802
