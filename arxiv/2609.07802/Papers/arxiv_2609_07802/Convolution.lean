/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# The convolution `S_n = Σ_{m≤n} a_m² e_{n−m}` and its three-term recurrence

Here `a_m = (−1/2)_m/m!` and `e_j = (5/2)_j/j!`. By (2.3) and (2.10), `Y_{n+1} = (√π/2) S_n`;
the recurrence `S` satisfies is Proposition 3. We prove it by telescoping (a Zeilberger
certificate): with `G_m := −3m² a_m² e_{n+2−m}/(2(n+2−m)+3)`, each summand of the
second-order difference equals `G_{m+1} − G_m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset

/-- `e_j = (5/2)_j / j!`. -/
def eCoeff (j : ℕ) : ℝ := (ascPochhammer ℝ j).eval (5 / 2) / (j.factorial : ℝ)

theorem eCoeff_def (j : ℕ) :
    eCoeff j = (ascPochhammer ℝ j).eval (5 / 2) / (j.factorial : ℝ) := (rfl)

theorem eCoeff_zero : eCoeff 0 = 1 := by simp [eCoeff_def]

theorem eCoeff_succ (j : ℕ) :
    eCoeff (j + 1) = eCoeff j * (((j : ℝ) + 5 / 2) / ((j : ℝ) + 1)) := by
  rw [eCoeff_def, eCoeff_def, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem eCoeff_one : eCoeff 1 = 5 / 2 := by
  rw [eCoeff_succ, eCoeff_zero]; norm_num

/-- `S_n = Σ_{m≤n} a_m² e_{n−m}`. -/
def convS (n : ℕ) : ℝ := ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * eCoeff (n - m)

theorem convS_def (n : ℕ) :
    convS n = ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * eCoeff (n - m) := (rfl)

theorem convS_zero : convS 0 = 1 := by simp [convS_def, gaussCoeff_zero, eCoeff_zero]

theorem convS_one : convS 1 = 11 / 4 := by
  simp only [convS_def, Nat.reduceAdd, sum_range_succ, range_one, sum_singleton,
    gaussCoeff_zero, one_pow, tsub_zero, eCoeff_one, one_mul, gaussCoeff_succ, CharP.cast_eq_zero,
    one_div, zero_sub, zero_add, div_one, mul_neg, even_two, Even.neg_pow, inv_pow, tsub_self,
    eCoeff_zero, mul_one]
  norm_num

/-- The certificate `G_m`. -/
private def cert (n m : ℕ) : ℝ :=
  -3 * (m : ℝ) ^ 2 * gaussCoeff m ^ 2 * eCoeff (n + 2 - m) / (2 * ((n + 2 - m : ℕ) : ℝ) + 3)

private theorem cert_step (n m : ℕ) (hm : m < n + 1) :
    gaussCoeff m ^ 2 * (((n : ℝ) + 2) ^ 2 * eCoeff (n + 2 - m) -
        (2 * ((n : ℝ) + 2) ^ 2 + 3 / 4) * eCoeff (n + 1 - m) +
        ((n : ℝ) + 2) ^ 2 * eCoeff (n - m)) =
      cert n (m + 1) - cert n m := by
  obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
  have h1 : m + j + 2 - m = j + 2 := by omega
  have h2 : m + j + 1 - m = j + 1 := by omega
  have h3 : m + j - m = j := by omega
  have h4 : m + j + 2 - (m + 1) = j + 1 := by omega
  simp only [cert, h1, h2, h3, h4, gaussCoeff_succ, eCoeff_succ]
  push_cast
  field_simp
  ring

/-- The three-term recurrence: `(n+2)² S_{n+2} − (2(n+2)² + 3/4) S_{n+1} + (n+2)² S_n = 0`. -/
theorem convS_recurrence (n : ℕ) :
    ((n : ℝ) + 2) ^ 2 * convS (n + 2) - (2 * ((n : ℝ) + 2) ^ 2 + 3 / 4) * convS (n + 1) +
      ((n : ℝ) + 2) ^ 2 * convS n = 0 := by
  have hS2 : convS (n + 2) = ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * eCoeff (n + 2 - m) +
      gaussCoeff (n + 1) ^ 2 * eCoeff 1 + gaussCoeff (n + 2) ^ 2 * eCoeff 0 := by
    rw [convS_def, sum_range_succ, sum_range_succ, show n + 2 - (n + 1) = 1 by omega,
      Nat.sub_self]
  have hS1 : convS (n + 1) = ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * eCoeff (n + 1 - m) +
      gaussCoeff (n + 1) ^ 2 * eCoeff 0 := by
    rw [convS_def, sum_range_succ, Nat.sub_self]
  have htel : ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * (((n : ℝ) + 2) ^ 2 * eCoeff (n + 2 - m) -
        (2 * ((n : ℝ) + 2) ^ 2 + 3 / 4) * eCoeff (n + 1 - m) +
        ((n : ℝ) + 2) ^ 2 * eCoeff (n - m)) = cert n (n + 1) - cert n 0 := by
    rw [← sum_range_sub (cert n)]
    exact sum_congr rfl fun m hm ↦ cert_step n m (mem_range.mp hm)
  have hc0 : cert n 0 = 0 := by simp [cert]
  have hc1 : cert n (n + 1) = -3 * ((n : ℝ) + 1) ^ 2 * gaussCoeff (n + 1) ^ 2 * (5 / 2) / 5 := by
    simp only [cert, show n + 2 - (n + 1) = 1 by omega, eCoeff_one]
    push_cast; ring
  have hsplit : ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * (((n : ℝ) + 2) ^ 2 *
        eCoeff (n + 2 - m) - (2 * ((n : ℝ) + 2) ^ 2 + 3 / 4) * eCoeff (n + 1 - m) +
        ((n : ℝ) + 2) ^ 2 * eCoeff (n - m)) =
      ((n : ℝ) + 2) ^ 2 * ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * eCoeff (n + 2 - m) -
        (2 * ((n : ℝ) + 2) ^ 2 + 3 / 4) *
          ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * eCoeff (n + 1 - m) +
        ((n : ℝ) + 2) ^ 2 * convS n := by
    rw [convS_def, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    ring
  have hf : ((n : ℝ) + 2) ^ 2 * gaussCoeff (n + 2) ^ 2 =
      ((n : ℝ) + 1 / 2) ^ 2 * gaussCoeff (n + 1) ^ 2 := by
    rw [gaussCoeff_succ]; push_cast; field_simp; ring
  rw [hS2, hS1, eCoeff_zero, eCoeff_one]
  rw [htel, hc0, hc1] at hsplit
  linear_combination -hsplit + hf

/-! ### Connection with `u_n` -/

/-- `h_j = (3/2)_j / j!`. -/
def hCoeff (j : ℕ) : ℝ := (ascPochhammer ℝ j).eval (3 / 2) / (j.factorial : ℝ)

theorem hCoeff_def (j : ℕ) :
    hCoeff j = (ascPochhammer ℝ j).eval (3 / 2) / (j.factorial : ℝ) := (rfl)

theorem hCoeff_zero : hCoeff 0 = 1 := by simp [hCoeff_def]

theorem hCoeff_succ (j : ℕ) :
    hCoeff (j + 1) = hCoeff j * (((j : ℝ) + 3 / 2) / ((j : ℝ) + 1)) := by
  rw [hCoeff_def, hCoeff_def, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `e_j = h_j (2j+3)/3`. -/
theorem eCoeff_eq_hCoeff (j : ℕ) : eCoeff j = hCoeff j * (2 * (j : ℝ) + 3) / 3 := by
  induction j with
  | zero => simp [eCoeff_zero, hCoeff_zero]
  | succ j ih =>
    rw [eCoeff_succ, hCoeff_succ, ih]
    push_cast
    field_simp
    ring

/-- `e_{j+1} − e_j = h_{j+1}`. -/
theorem eCoeff_succ_sub (j : ℕ) : eCoeff (j + 1) - eCoeff j = hCoeff (j + 1) := by
  rw [eCoeff_eq_hCoeff, eCoeff_eq_hCoeff, hCoeff_succ]
  push_cast
  field_simp
  ring

/-- `Γ(k + 3/2) = (√π/2) (3/2)_k`. -/
theorem Gamma_add_three_halves (k : ℕ) :
    Real.Gamma ((k : ℝ) + 3 / 2) = Real.sqrt π / 2 * (ascPochhammer ℝ k).eval (3 / 2) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, ascPochhammer_zero, Polynomial.eval_one, mul_one]
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  | succ k ih =>
    rw [ascPochhammer_succ_eval, show ((k + 1 : ℕ) : ℝ) + 3 / 2 = ((k : ℝ) + 3 / 2) + 1 by
      push_cast; ring, Real.Gamma_add_one (by positivity), ih]
    ring

/-- The `(2.10)` coefficients: `Γ(k+3/2)/(√π k!) = h_k / 2`. -/
theorem Gamma_div_eq_hCoeff (k : ℕ) :
    Real.Gamma ((k : ℝ) + 3 / 2) / (Real.sqrt π * (k.factorial : ℝ)) = hCoeff k / 2 := by
  rw [Gamma_add_three_halves, hCoeff_def]
  have : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- `u_n`-type convolution: `w_n := ½ Σ_{m≤n} a_m² h_{n−m}`. -/
def convU (n : ℕ) : ℝ := (1 / 2) * ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * hCoeff (n - m)

theorem convU_def (n : ℕ) :
    convU n = (1 / 2) * ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * hCoeff (n - m) := (rfl)

/-- `S_{n+1} − S_n = 2 w_{n+1}`. -/
theorem convS_succ_sub (n : ℕ) : convS (n + 1) - convS n = 2 * convU (n + 1) := by
  rw [convS_def, convS_def, convU_def, sum_range_succ _ (n + 1), sum_range_succ _ (n + 1),
    Nat.sub_self, eCoeff_zero, hCoeff_zero]
  have : ∀ m ∈ range (n + 1), gaussCoeff m ^ 2 * eCoeff (n + 1 - m) -
      gaussCoeff m ^ 2 * eCoeff (n - m) = gaussCoeff m ^ 2 * hCoeff (n + 1 - m) := by
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [show n + 1 - m = (n - m) + 1 by omega, ← mul_sub, eCoeff_succ_sub]
  rw [← sum_congr rfl this, sum_sub_distrib]
  ring

/-- `Σ_{n<d} w_n = ½ S_{d−1}` for `d ≥ 1`. -/
theorem sum_convU (n : ℕ) : ∑ k ∈ range (n + 1), convU k = convS n / 2 := by
  induction n with
  | zero => simp [convU_def, convS_zero, gaussCoeff_zero, hCoeff_zero]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have := convS_succ_sub n
    linarith

/-! ### Bounds used in Lemma 5 -/

theorem hCoeff_pos (j : ℕ) : 0 < hCoeff j := by
  induction j with
  | zero => rw [hCoeff_zero]; norm_num
  | succ j ih => rw [hCoeff_succ]; positivity

theorem eCoeff_pos (j : ℕ) : 0 < eCoeff j := by
  rw [eCoeff_eq_hCoeff]; have := hCoeff_pos j; positivity

theorem eCoeff_mono : Monotone eCoeff := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  have := eCoeff_succ_sub j; have := hCoeff_pos (j + 1); linarith

/-- `S_n < (4/π) e_n`. -/
theorem convS_lt (n : ℕ) : convS n < 4 / π * eCoeff n := by
  calc convS n ≤ ∑ m ∈ range (n + 1), gaussCoeff m ^ 2 * eCoeff n := by
        refine sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (eCoeff_mono (by omega))
          (sq_nonneg _)
    _ = (∑ m ∈ range (n + 1), gaussCoeff m ^ 2) * eCoeff n := by rw [sum_mul]
    _ < 4 / π * eCoeff n := mul_lt_mul_of_pos_right (sum_gaussCoeff_sq_lt n) (eCoeff_pos n)

/-- `h_n = 2 (n+1) c_{n+1}`. -/
theorem hCoeff_eq_halfCoeff (n : ℕ) : hCoeff n = 2 * ((n : ℝ) + 1) * halfCoeff (n + 1) := by
  induction n with
  | zero => rw [hCoeff_zero, halfCoeff_succ, halfCoeff_zero]; norm_num
  | succ n ih =>
    rw [hCoeff_succ, ih, halfCoeff_succ (n + 1)]
    push_cast
    field_simp
    ring

end Papers.arxiv_2609_07802
