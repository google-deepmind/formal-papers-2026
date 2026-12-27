/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.ConvDecomp
public import Papers.arxiv_2609_07802.Defs
import Papers.arxiv_2609_07802.Recurrence
public import Papers.arxiv_2609_07802.HalfCoeffAsymp
import Papers.arxiv_2609_07802.Landau
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2609_07802.Common

/-!
# Second-order asymptotics of `α_ℂ(d)`

We prove `16π d² (α_ℂ(d) − 8/(3π)) − log d → γ + 6 log 2 − 17/6`.

Write `d = n + 1`. By `Y_succ_eq` and `convS_eq_decomp`,
`α_ℂ(d) = (8/(3π)) √(q_d) (1 + 1/(8d)) + (√π/2) V_n / d^{3/2}` with `V_n = Σ_{m≤n} U_m c_{n−m}`.
Splitting `U_m = t_m/(8π) + ρ_m` (`t_m = 1/m`), `conv_logCoeff` gives
`V_n = c_n (Σ_{k<n} 1/(k+1/2))/(8π) + Σ_m ρ_m c_{n−m}`. The tail `ρ_m = O(1/m²)` is summed by
Tannery's theorem (`c_{n−m}/c_n ≤ 3√(m+1)`), and `Σ ρ = (8 log 2 − 5)/(16π)` follows from a
closed form for the partial sums of `U` and Landau's constant `hasSum_landau`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology

/-! ### A squeeze helper -/

theorem tendsto_of_abs_sub_le_div {f : ℕ → ℝ} {L C : ℝ} (N0 : ℕ)
    (h : ∀ n ≥ N0, |f n - L| ≤ C / n) : Tendsto f atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ge_atTop N0] with n hn
  rw [Real.norm_eq_abs]
  exact h n hn

/-! ### Elementary bounds on `c_m` -/

theorem halfCoeff_sq_le_two_div (j : ℕ) : halfCoeff j ^ 2 ≤ 2 / ((j : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [halfCoeff_zero]
  have h := pi_mul_halfCoeff_sq_lt j hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpi := Real.pi_gt_three
  have hjc : 0 ≤ (j : ℝ) * halfCoeff j ^ 2 := by positivity
  have h3 : 3 * ((j : ℝ) * halfCoeff j ^ 2) < 1 := by nlinarith
  have h4 : halfCoeff j ^ 2 ≤ (j : ℝ) * halfCoeff j ^ 2 := by nlinarith [sq_nonneg (halfCoeff j)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem halfCoeff_ratio_sq_le {m n : ℕ} (hmn : m ≤ n) :
    (halfCoeff (n - m) / halfCoeff n) ^ 2 ≤ 8 * ((m : ℝ) + 1) := by
  have h1 := halfCoeff_sq_le_two_div (n - m)
  have h2 := halfCoeff_sq_ge n
  have hc := halfCoeff_pos n
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  obtain ⟨k, rfl⟩ : ∃ k, n = k + m := ⟨n - m, by omega⟩
  rw [show k + m - m = k by omega] at h1 ⊢
  push_cast at h1 h2 ⊢
  rw [div_pow, div_le_iff₀ (pow_pos hc 2)]
  have h3 : 1 ≤ π * ((k : ℝ) + m + 1 / 2) * halfCoeff (k + m) ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hk : (0 : ℝ) ≤ k := by positivity
  have hm : (0 : ℝ) ≤ m := by positivity
  calc halfCoeff k ^ 2 ≤ 2 / ((k : ℝ) + 1) * (π * ((k : ℝ) + m + 1 / 2) * halfCoeff (k + m) ^ 2) :=
        h1.trans (le_mul_of_one_le_right (by positivity) h3)
    _ ≤ 8 * ((m : ℝ) + 1) * halfCoeff (k + m) ^ 2 := by
        rw [← mul_assoc, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hk hm]

theorem halfCoeff_ratio_le {m n : ℕ} (hmn : m ≤ n) :
    halfCoeff (n - m) / halfCoeff n ≤ 3 * Real.sqrt ((m : ℝ) + 1) := by
  have h := halfCoeff_ratio_sq_le hmn
  have h0 : 0 ≤ halfCoeff (n - m) / halfCoeff n :=
    (div_pos (halfCoeff_pos _) (halfCoeff_pos _)).le
  rw [show (3 : ℝ) * Real.sqrt ((m : ℝ) + 1) = Real.sqrt (9 * ((m : ℝ) + 1)) by
    rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem tendsto_halfCoeff_div_succ :
    Tendsto (fun j : ℕ ↦ halfCoeff j / halfCoeff (j + 1)) atTop (𝓝 1) := by
  have hlow : ∀ j : ℕ, (1 : ℝ) ≤ halfCoeff j / halfCoeff (j + 1) := by
    intro j
    rw [le_div_iff₀ (halfCoeff_pos _), one_mul, halfCoeff_succ]
    have := halfCoeff_pos j
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hup : ∀ j : ℕ, halfCoeff j / halfCoeff (j + 1) ≤ 1 + 1 / ((j : ℝ) + 1) := by
    intro j
    have := halfCoeff_pos j
    rw [halfCoeff_succ, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have h1 : Tendsto (fun j : ℕ ↦ 1 + 1 / ((j : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 hlow hup

theorem tendsto_halfCoeff_ratio (m : ℕ) :
    Tendsto (fun n : ℕ ↦ halfCoeff (n - m) / halfCoeff n) atTop (𝓝 1) := by
  induction m with
  | zero =>
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [Nat.sub_zero, div_self (halfCoeff_pos n).ne']
  | succ m ih =>
    have h := (tendsto_halfCoeff_div_succ.comp (tendsto_sub_atTop_nat (m + 1))).mul ih
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    simp only [Function.comp_apply]
    rw [show n - (m + 1) + 1 = n - m by omega]
    field_simp [(halfCoeff_pos (n - m)).ne']

/-! ### The tail `ρ_m = U_m − t_m/(8π)` -/

/-- `ρ_m := U_m − t_m/(8π)`. -/
def rhoC (m : ℕ) : ℝ := tailU m - 1 / (8 * π) * logCoeff m

theorem rhoC_def (m : ℕ) : rhoC m = tailU m - 1 / (8 * π) * logCoeff m := (rfl)

theorem halfCoeff_one : halfCoeff 1 = 1 / 2 := by
  have h := halfCoeff_succ 0; norm_num [halfCoeff_zero] at h; linarith

/-- The bound `|ρ_m| ≤ 200/(m+1)²` in the two initial cases `m = 0, 1`. -/
private lemma abs_rhoC_le_of_lt_two {m : ℕ} (hm : m < 2) :
    |rhoC m| ≤ 200 / ((m : ℝ) + 1) ^ 2 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  interval_cases m
  · have h0 : rhoC 0 = 1 - 3 / π := by
      simp [rhoC_def, tailU_def, logCoeff_def, halfCoeff_zero]
    rw [h0, abs_le]
    constructor
    · have : 3 / π ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    · have : 0 ≤ 3 / π := by positivity
      linarith
  · simp only [rhoC_def, tailU_def, logCoeff_def, halfCoeff_one]
    norm_num
    have h1 : 7 / π ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : π⁻¹ * (1 / 8) ≤ 1 := by
      have : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [inv_pos.mpr Real.pi_pos]
    have h3 : 0 ≤ 7 / π := by positivity
    have h4 : 0 ≤ π⁻¹ * (1 / 8) := by positivity
    rw [abs_le]; constructor <;> nlinarith

/-- For `m ≥ 2`, `π |ρ_m| ≤ 1/(8m²) + 1/(32m³) + ((2m+1)²/m) · 3/m³`, from the expansion
`π ρ_m = −1/(8m²) + 1/(32m³) + ((2m+1)²/m) E_m` and the bound `|E_m| ≤ 3/m³` on the error of
`q_m`. -/
private lemma pi_mul_abs_rhoC_le {m : ℕ} (hm : 2 ≤ m) :
    π * |rhoC m| ≤ 1 / (8 * (m : ℝ) ^ 2) + 1 / (32 * (m : ℝ) ^ 3) +
      (2 * (m : ℝ) + 1) ^ 2 / m * (3 / (m : ℝ) ^ 3) := by
  have hq := abs_qC_sub_le hm
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set E := qC m - (1 - 1 / (4 * (m : ℝ)) + 1 / (32 * (m : ℝ) ^ 2)) with hE
  have hc : halfCoeff m ^ 2 = qC m / (π * m) := by
    rw [qC_def]; field_simp
  have key : π * rhoC m = -1 / (8 * (m : ℝ) ^ 2) + 1 / (32 * (m : ℝ) ^ 3) +
      (2 * (m : ℝ) + 1) ^ 2 / m * E := by
    rw [rhoC_def, tailU_def, logCoeff_def,
      ite_eq_right (by exact_mod_cast (by omega : m ≠ 0)), hc, hE]
    field_simp
    ring
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, key]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) ?_)
  · rw [abs_div, abs_div, abs_neg, abs_one, abs_of_pos (by positivity),
      abs_of_pos (by positivity)]
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2 / m)]
    exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- The elementary inequality
`1/(8m²) + 1/(32m³) + ((2m+1)²/m) · 3/m³ ≤ 600/(m+1)²` for real `m ≥ 2`. -/
private lemma rhoC_majorant_le {m : ℝ} (hm1 : 2 ≤ m) :
    1 / (8 * m ^ 2) + 1 / (32 * m ^ 3) + (2 * m + 1) ^ 2 / m * (3 / m ^ 3) ≤
      600 / (m + 1) ^ 2 := by
  have hm0 : 0 < m := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_mul_div_comm,
    div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
  have h2 : (0 : ℝ) ≤ m - 2 := by linarith
  nlinarith [pow_pos hm0 7, pow_pos hm0 8, pow_pos hm0 9, pow_pos hm0 10,
    mul_nonneg h2 (pow_pos hm0 9).le, mul_nonneg h2 (pow_pos hm0 8).le,
    mul_nonneg h2 (pow_pos hm0 7).le, mul_nonneg h2 (pow_pos hm0 6).le]

theorem abs_rhoC_le (m : ℕ) : |rhoC m| ≤ 200 / ((m : ℝ) + 1) ^ 2 := by
  rcases lt_or_ge m 2 with hm | hm
  · exact abs_rhoC_le_of_lt_two hm
  have hpi := Real.pi_gt_three
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have := (pi_mul_abs_rhoC_le hm).trans (rhoC_majorant_le hm1)
  rw [le_div_iff₀ (by positivity)] at this ⊢
  nlinarith [abs_nonneg (rhoC m)]


/-! ### Tannery: `Σ_m ρ_m c_{n−m}/c_n → Σ ρ` -/

theorem sqrt_div_sq_eq_rpow {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / x ^ 2 = x ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hx]
  norm_num

theorem summable_rpow_three_halves :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2 : ℝ)) < -1)
  have h1 := (summable_nat_add_iff 1).mpr h
  refine h1.congr fun m ↦ ?_
  push_cast
  rfl

theorem summable_rhoC : Summable rhoC := by
  refine Summable.of_norm_bounded (summable_rpow_three_halves.mul_left 600) fun m ↦ ?_
  have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, ← sqrt_div_sq_eq_rpow hx]
  refine (abs_rhoC_le m).trans ?_
  have hs : 1 ≤ Real.sqrt ((m : ℝ) + 1) := by
    rw [Real.one_le_sqrt]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The terms of the Tannery sum. -/
def tanneryTerm (n m : ℕ) : ℝ :=
  if m ≤ n then rhoC m * (halfCoeff (n - m) / halfCoeff n) else 0

theorem conv_rhoC_div_eq (n : ℕ) :
    conv rhoC halfCoeff n / halfCoeff n = ∑' m, tanneryTerm n m := by
  rw [tsum_eq_sum (s := range (n + 1)) ?_, conv_def, sum_div]
  · refine sum_congr rfl fun m hm ↦ ?_
    rw [mem_range] at hm
    simp [tanneryTerm, show m ≤ n by omega, mul_div_assoc]
  · intro m hm
    rw [mem_range] at hm
    simp [tanneryTerm, show ¬ m ≤ n by omega]

theorem tendsto_conv_rhoC_div :
    Tendsto (fun n ↦ conv rhoC halfCoeff n / halfCoeff n) atTop (𝓝 (∑' m, rhoC m)) := by
  rw [show (fun n ↦ conv rhoC halfCoeff n / halfCoeff n) = fun n ↦ ∑' m, tanneryTerm n m from
    funext conv_rhoC_div_eq]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun m ↦ 600 * ((m : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
    (summable_rpow_three_halves.mul_left 600) (fun m ↦ ?_) (Eventually.of_forall fun n m ↦ ?_)
  · have h := (tendsto_halfCoeff_ratio m).const_mul (rhoC m)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    simp [tanneryTerm, hn]
  · unfold tanneryTerm
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (halfCoeff_pos _) (halfCoeff_pos _))]
      have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [← sqrt_div_sq_eq_rpow hx]
      calc |rhoC m| * (halfCoeff (n - m) / halfCoeff n) ≤
            200 / ((m : ℝ) + 1) ^ 2 * (3 * Real.sqrt ((m : ℝ) + 1)) :=
            mul_le_mul (abs_rhoC_le m) (halfCoeff_ratio_le h)
              (div_pos (halfCoeff_pos _) (halfCoeff_pos _)).le (by positivity)
        _ = 600 * (Real.sqrt ((m : ℝ) + 1) / ((m : ℝ) + 1) ^ 2) := by ring
    · rw [norm_zero]; positivity

/-! ### The value `Σ ρ = (8 log 2 − 5)/(16π)` -/

theorem sum_tailU (N : ℕ) : ∑ m ∈ range (N + 1), tailU m =
    (4 * (N : ℝ) + 7) * ((N : ℝ) + 1) ^ 2 * halfCoeff (N + 1) ^ 2 / 2 +
      1 / 8 * ∑ m ∈ range (N + 1), halfCoeff m ^ 2 - ((N : ℝ) + 1) * (2 * N + 3) / π := by
  induction N with
  | zero =>
    rw [sum_range_one, sum_range_one, tailU_def, halfCoeff_one, halfCoeff_zero]
    push_cast
    ring
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun m ↦ halfCoeff m ^ 2) (N + 1), tailU_def,
      halfCoeff_succ (N + 1)]
    push_cast
    field_simp
    ring

theorem sum_logCoeff (N : ℕ) : ∑ m ∈ range (N + 1), logCoeff m =
    ∑ j ∈ range (N + 1), 1 / ((j : ℝ) + 1) - 1 / ((N : ℝ) + 1) := by
  rw [sum_range_succ', sum_range_succ]
  simp [logCoeff_def]

/-- `A_N := (4N+7)(N+1)² c_{N+1}²/2 − (N+1)(2N+3)/π`. -/
def partA (N : ℕ) : ℝ :=
  (4 * (N : ℝ) + 7) * ((N : ℝ) + 1) ^ 2 * halfCoeff (N + 1) ^ 2 / 2 -
    ((N : ℝ) + 1) * (2 * N + 3) / π

theorem sum_rhoC (N : ℕ) : ∑ m ∈ range (N + 1), rhoC m =
    partA N + 1 / 8 * ∑ j ∈ range (N + 1), (halfCoeff j ^ 2 - 1 / (π * ((j : ℝ) + 1))) +
      1 / (8 * π) * (1 / ((N : ℝ) + 1)) := by
  have hπ : ∑ j ∈ range (N + 1), 1 / (π * ((j : ℝ) + 1)) =
      1 / π * ∑ j ∈ range (N + 1), 1 / ((j : ℝ) + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    field_simp
  simp only [rhoC_def, sum_sub_distrib, ← mul_sum, sum_tailU, sum_logCoeff, hπ, partA]
  ring

theorem tendsto_partA : Tendsto partA atTop (𝓝 (-5 / (16 * π))) := by
  refine tendsto_of_abs_sub_le_div (C := 4) 1 fun N hN ↦ ?_
  have hpi := Real.pi_gt_three
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq := abs_qC_sub_le (m := N + 1) (by omega)
  set M : ℝ := ((N + 1 : ℕ) : ℝ) with hMdef
  have hM : M = (N : ℝ) + 1 := by rw [hMdef]; push_cast; ring
  have hM2 : (2 : ℝ) ≤ M := by rw [hM]; linarith
  set E := qC (N + 1) - (1 - 1 / (4 * M) + 1 / (32 * M ^ 2)) with hE
  have hc : halfCoeff (N + 1) ^ 2 = qC (N + 1) / (π * M) := by
    rw [qC_def, ← hMdef]; field_simp
  have key : partA N - -5 / (16 * π) = 1 / (2 * π) * (3 / (32 * M) + M * (4 * M + 3) * E) := by
    rw [partA, hc, hE, show (N : ℝ) = M - 1 by rw [hM]; ring]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (by positivity)]
  have h1 : |3 / (32 * M) + M * (4 * M + 3) * E| ≤
      3 / (32 * M) + M * (4 * M + 3) * (3 / M ^ 3) := by
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_pos (by positivity))) ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M * (4 * M + 3))]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have h2 : 3 / (32 * M) + M * (4 * M + 3) * (3 / M ^ 3) ≤ 24 / M := by
    rw [show M * (4 * M + 3) * (3 / M ^ 3) = (12 * M + 9) / M ^ 2 by field_simp; ring,
      div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < M) 3, pow_pos (by linarith : (0 : ℝ) < M) 2]
  have h3 : 1 / (2 * π) * (24 / M) ≤ 4 / (N : ℝ) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc 1 / (2 * π) * |3 / (32 * M) + M * (4 * M + 3) * E| ≤ 1 / (2 * π) * (24 / M) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ ≤ 4 / (N : ℝ) := h3

theorem hasSum_rhoC : HasSum rhoC ((8 * Real.log 2 - 5) / (16 * π)) := by
  rw [summable_rhoC.hasSum_iff_tendsto_nat]
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have hL := hasSum_landau.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (8 * π))
  have h := (tendsto_partA.add (hL.const_mul (1 / 8))).add h0
  convert h using 1
  · funext N
    exact sum_rhoC N
  · congr 1
    field_simp
    ring

/-! ### `Σ_{k<n} 1/(k+1/2) − log(n+1) → γ + 2 log 2` -/

/-- `σ_n := Σ_{k<n} 1/(k+1/2)`. -/
def sigmaH (n : ℕ) : ℝ := ∑ k ∈ range n, 1 / ((k : ℝ) + 1 / 2)

theorem sigmaH_eq (n : ℕ) : sigmaH n = 2 * (harmonic (2 * n) : ℝ) - harmonic n := by
  induction n with
  | zero => simp [sigmaH]
  | succ n ih =>
    rw [sigmaH, sum_range_succ, ← sigmaH, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    field_simp
    ring

theorem tendsto_sigmaH_sub_log :
    Tendsto (fun n : ℕ ↦ sigmaH n - Real.log ((n : ℝ) + 1)) atTop
      (𝓝 (eulerMascheroniConstant + 2 * Real.log 2)) := by
  have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by rw [id]; omega) tendsto_id
  have hA := tendsto_harmonic_sub_log_add_one.comp h2n
  have hB := tendsto_harmonic_sub_log_add_one
  have hC : Tendsto (fun n : ℕ ↦ Real.log ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1))) atTop
      (𝓝 (Real.log 2)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 2
    rw [sub_zero] at h
    refine ((Real.continuousAt_log (by norm_num)).tendsto.comp h).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    field_simp
    ring
  have h := ((hA.const_mul 2).sub hB).add (hC.const_mul 2)
  convert h using 1
  · funext n
    simp only [Function.comp_apply, sigmaH_eq]
    push_cast
    rw [Real.log_div (by positivity) (by positivity)]
    ring_nf
  · ring_nf


/-! ### The weights `w_n = √(π(n+1)) c_n` -/

/-- `w_n := √π √(n+1) c_n`. -/
def wC (n : ℕ) : ℝ := Real.sqrt π * Real.sqrt ((n : ℝ) + 1) * halfCoeff n

theorem wC_sq (n : ℕ) : wC n ^ 2 = π * ((n : ℝ) + 1) * halfCoeff n ^ 2 := by
  rw [wC, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity)]

theorem wC_nonneg (n : ℕ) : 0 ≤ wC n := by
  have := halfCoeff_pos n
  rw [wC]; positivity

theorem one_le_wC (n : ℕ) : 1 ≤ wC n := by
  have h := halfCoeff_sq_ge n
  have hpi := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : 1 ≤ wC n ^ 2 := by rw [wC_sq]; nlinarith [sq_nonneg (halfCoeff n)]
  nlinarith [wC_nonneg n]

theorem wC_sub_one_le {n : ℕ} (hn : 1 ≤ n) : wC n - 1 ≤ 1 / (n : ℝ) := by
  have h := pi_mul_halfCoeff_sq_lt n hn
  have h1 := one_le_wC n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : wC n - 1 ≤ wC n ^ 2 - 1 := by nlinarith
  have h3 : wC n ^ 2 - 1 < π * halfCoeff n ^ 2 := by rw [wC_sq]; nlinarith
  have h4 : 0 ≤ π * halfCoeff n ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem tendsto_wC : Tendsto wC atTop (𝓝 1) :=
  tendsto_of_abs_sub_le_div (C := 1) 1 fun n hn ↦ by
    rw [abs_of_nonneg (by linarith [one_le_wC n])]
    exact wC_sub_one_le hn

theorem sigmaH_nonneg (n : ℕ) : 0 ≤ sigmaH n :=
  sum_nonneg fun k _ ↦ by positivity

theorem sigmaH_le {n : ℕ} (hn : 1 ≤ n) :
    sigmaH n ≤ 2 + 2 * Real.log 2 + 2 * Real.log n := by
  have hH : (0 : ℝ) ≤ harmonic n := by exact_mod_cast (harmonic_pos (by omega)).le
  have h2 := harmonic_le_one_add_log (2 * n)
  push_cast at h2
  rw [Real.log_mul (by norm_num) (by positivity)] at h2
  rw [sigmaH_eq]
  linarith

theorem tendsto_wC_sub_one_mul_sigmaH :
    Tendsto (fun n ↦ (wC n - 1) * sigmaH n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    refine this.congr fun n ↦ ?_
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  have hg := (tendsto_const_div_atTop_nhds_zero_nat (2 + 2 * Real.log 2)).add
    (hlog.const_mul 2)
  rw [zero_add, mul_zero] at hg
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    mul_nonneg (sub_nonneg.mpr (one_le_wC n)) (sigmaH_nonneg n)) ?_ hg
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc (wC n - 1) * sigmaH n ≤ 1 / (n : ℝ) * sigmaH n :=
        mul_le_mul_of_nonneg_right (wC_sub_one_le hn) (sigmaH_nonneg n)
    _ ≤ 1 / (n : ℝ) * (2 + 2 * Real.log 2 + 2 * Real.log n) :=
        mul_le_mul_of_nonneg_left (sigmaH_le hn) (by positivity)
    _ = (2 + 2 * Real.log 2) / n + 2 * (Real.log n / n) := by ring

/-! ### The leading part `t_n = √(q_d) (1 + 1/(8d))`, `d = n + 1` -/

/-- `t_n := √π √d c_d (1 + 1/(8d))` with `d = n + 1`. -/
def tC (n : ℕ) : ℝ :=
  Real.sqrt π * Real.sqrt ((n : ℝ) + 1) * halfCoeff (n + 1) * (1 + 1 / (8 * ((n : ℝ) + 1)))

theorem tC_sq (n : ℕ) : tC n ^ 2 = qC (n + 1) * (1 + 1 / (8 * ((n : ℝ) + 1))) ^ 2 := by
  rw [tC, mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity),
    qC_def]
  push_cast
  ring

theorem tC_nonneg (n : ℕ) : 0 ≤ tC n := by
  have := halfCoeff_pos (n + 1)
  rw [tC]; positivity

theorem abs_tC_sq_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |((n : ℝ) + 1) ^ 2 * (tC n ^ 2 - 1) - (-1 / 64)| ≤ 4 / (n : ℝ) := by
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := abs_qC_sub_le (m := n + 1) (by omega)
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hMdef
  have hM : M = (n : ℝ) + 1 := by rw [hMdef]; push_cast; ring
  have hM2 : (2 : ℝ) ≤ M := by rw [hM]; linarith
  set E := qC (n + 1) - (1 - 1 / (4 * M) + 1 / (32 * M ^ 2)) with hE
  have key : ((n : ℝ) + 1) ^ 2 * (tC n ^ 2 - 1) - (-1 / 64) =
      1 / (256 * M) + 1 / (2048 * M ^ 2) + M ^ 2 * E * (1 + 1 / (8 * M)) ^ 2 := by
    rw [tC_sq, ← hM, show qC (n + 1) = E + (1 - 1 / (4 * M) + 1 / (32 * M ^ 2)) by rw [hE]; ring]
    field_simp
    ring
  rw [key]
  have h1 : |1 / (256 * M) + 1 / (2048 * M ^ 2) + M ^ 2 * E * (1 + 1 / (8 * M)) ^ 2| ≤
      1 / (256 * M) + 1 / (2048 * M ^ 2) + M ^ 2 * (3 / M ^ 3) * (1 + 1 / (8 * M)) ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_pos (by positivity))) ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M ^ 2),
      abs_of_pos (by positivity : (0 : ℝ) < (1 + 1 / (8 * M)) ^ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity))
      (by positivity)
  have h2 : 1 / (256 * M) + 1 / (2048 * M ^ 2) + M ^ 2 * (3 / M ^ 3) * (1 + 1 / (8 * M)) ^ 2 ≤
      4 / M := by
    rw [show M ^ 2 * (3 / M ^ 3) * (1 + 1 / (8 * M)) ^ 2 = 3 * (8 * M + 1) ^ 2 / (64 * M ^ 3) by
      field_simp; ring, div_add_div _ _ (by positivity) (by positivity),
      div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < M) 3, pow_pos (by linarith : (0 : ℝ) < M) 4,
      pow_pos (by linarith : (0 : ℝ) < M) 5, pow_pos (by linarith : (0 : ℝ) < M) 6]
  have h3 : 4 / M ≤ 4 / (n : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by rw [hM]; linarith)
  exact h1.trans (h2.trans h3)

theorem tendsto_tC_sq_sub :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * (tC n ^ 2 - 1)) atTop (𝓝 (-1 / 64)) :=
  tendsto_of_abs_sub_le_div 1 fun _ hn ↦ abs_tC_sq_sub_le hn

theorem tendsto_tC : Tendsto tC atTop (𝓝 1) := by
  have hsq : Tendsto (fun n ↦ tC n ^ 2) atTop (𝓝 1) := by
    have h := (tendsto_tC_sq_sub.mul
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)).const_add 1
    convert h using 2
    · field_simp
      ring
    · norm_num
  have h := (Real.continuous_sqrt.tendsto 1).comp hsq
  rw [Real.sqrt_one] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (tC_nonneg n)

theorem tendsto_part1 :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * (tC n - 1)) atTop (𝓝 (-1 / 128)) := by
  have h := tendsto_tC_sq_sub.div (tendsto_tC.add_const 1) (by norm_num)
  convert h using 2 with n
  · have : 0 < tC n + 1 := by linarith [tC_nonneg n]
    simp only [Pi.div_apply]
    rw [eq_div_iff this.ne']
    ring
  · norm_num

/-! ### Assembly -/

theorem main_identity (n : ℕ) :
    16 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * (alphaC (n + 1) - 8 / (3 * π)) -
        Real.log ((n + 1 : ℕ) : ℝ) =
      128 / 3 * (((n : ℝ) + 1) ^ 2 * (tC n - 1)) + (sigmaH n - Real.log ((n : ℝ) + 1)) +
        (wC n - 1) * sigmaH n + 8 * π * wC n * (conv rhoC halfCoeff n / halfCoeff n) := by
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hY := Y_succ_eq n
  rw [Y_def] at hY
  push_cast at hY
  rw [rpow_three_halves hd.le] at hY
  have hV : conv tailU halfCoeff n =
      1 / (8 * π) * (halfCoeff n * sigmaH n) + conv rhoC halfCoeff n := by
    have hr : rhoC = fun m ↦ tailU m - 1 / (8 * π) * logCoeff m := funext rhoC_def
    rw [hr, conv_sub_left, conv_const_mul_left, conv_logCoeff, sigmaH]
    ring
  have hS := convS_eq_decomp n
  rw [hV, eCoeff_eq_hCoeff, hCoeff_eq_halfCoeff] at hS
  have hα : alphaC (n + 1) =
      Real.sqrt π / 2 * convS n / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
    rw [eq_div_iff (by positivity), ← hY]
    ring
  rw [hα, hS]
  clear hα hS hV hY
  push_cast
  simp only [tC, wC]
  have ha : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hb : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hd.le
  have ha0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hb0 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hd
  have hc0 := halfCoeff_pos n
  have hc1 := halfCoeff_pos (n + 1)
  generalize Real.sqrt π = a at *
  generalize Real.sqrt ((n : ℝ) + 1) = b at *
  generalize halfCoeff n = c0 at *
  generalize halfCoeff (n + 1) = c1 at *
  generalize sigmaH n = s at *
  generalize conv rhoC halfCoeff n = K at *
  generalize Real.log ((n : ℝ) + 1) = L at *
  generalize (n : ℝ) = x at *
  obtain rfl : x = b ^ 2 - 1 := by linarith
  rw [← ha]
  field_simp
  ring

/-- **Second-order asymptotics**: `16π d² (α_ℂ(d) − 8/(3π)) − log d → γ + 6 log 2 − 17/6`. -/
theorem alpha_second_order_aux :
    Tendsto (fun d : ℕ ↦ 16 * π * (d : ℝ) ^ 2 * (alphaC d - 8 / (3 * π)) - Real.log d) atTop
      (𝓝 (Real.eulerMascheroniConstant + 6 * Real.log 2 - 17 / 6)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := (((tendsto_part1.const_mul (128 / 3)).add tendsto_sigmaH_sub_log).add
    tendsto_wC_sub_one_mul_sigmaH).add ((tendsto_wC.const_mul (8 * π)).mul tendsto_conv_rhoC_div)
  rw [hasSum_rhoC.tsum_eq] at h
  convert h using 2
  · exact main_identity _
  · field_simp
    ring

end Papers.arxiv_2609_07802
