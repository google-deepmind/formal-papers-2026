/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15678.NashMoserStep

/-!
# Nash--Moser Parameter Selection, Exponents, and Finite Scale Sums (`Section 6`)

This module implements the elementary parameter choices and superexponential growth/decay
summation bounds for Step 1–4 of Theorem 6.1 (`GGKTZ_revised.tex:2100-2550`):
- Closed-form exponent parameters `nmExpA`, `nmSigma`, `nmExpP`, `nmExpChi`, `nmEta`, `nmOmega`
  depending solely on `μ ∈ [0, 1)`;
- The exact scaling identity `nmSigma μ - nmExpP μ * μ = (1 - μ) / 2` and the five Step 3
  exponent inequalities `nm_exp1_le`–`nm_exp5_le`;
- Elementary finite-sum bounds `nm_superexp_tail_sum`, `nm_high_sum_le`, `nm_weighted_sum_le`,
  `nm_geom_le_scale_rpow`, and `recurrence_unroll` using only Bernoulli/quadratic lower bounds and
  finite geometric sums.
-/

namespace Papers.arxiv_2611_15678

open Filter Finset
open scoped Topology

public section

noncomputable section

/-! ### Closed-Form Section 6 Parameters -/

/-- Residual decay exponent `a = 3 / 2`. -/
@[expose] def nmExpA : ℝ := 3 / 2

/-- Spatial Hölder exponent `σ(μ) = 1 / (2 - μ) ∈ [1 / 2, 1)`. -/
@[expose] def nmSigma (μ : ℝ) : ℝ := 1 / (2 - μ)

/-- Viscosity loss exponent `p(μ) = (1 + σ(μ)) / 2`. -/
@[expose] def nmExpP (μ : ℝ) : ℝ := (1 + nmSigma μ) / 2

/-- Superexponential scale base `χ(μ) = 1 + (1 - μ) / 12 ∈ (1, 4 / 3)`. -/
@[expose] def nmExpChi (μ : ℝ) : ℝ := 1 + (1 - μ) / 12

/-- Initial-residual growth margin `η(μ) = (1 - μ) / 4 > 0`. -/
@[expose] def nmEta (μ : ℝ) : ℝ := (1 - μ) / 4

/-- Residual induction safety margin `ω(μ) = (1 - μ) / 8 > 0`. -/
@[expose] def nmOmega (μ : ℝ) : ℝ := (1 - μ) / 8

/-- Superexponential smoothing parameter sequence `θ_k = θ₀ ^ (χ ^ k)`. -/
@[expose] def nmScale (θ₀ χ : ℝ) (k : ℕ) : ℝ := θ₀ ^ (χ ^ k)

theorem nmExpA_gt_one : 1 < nmExpA := by rw [nmExpA]; norm_num

theorem nmExpA_lt_two : nmExpA < 2 := by rw [nmExpA]; norm_num

theorem nmSigma_pos {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : 0 < nmSigma μ := by
  rw [nmSigma]; exact div_pos zero_lt_one (by linarith)

theorem nmSigma_lt_one {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : nmSigma μ < 1 := by
  rw [nmSigma, div_lt_one (by linarith)]; linarith

theorem nmSigma_ge_half {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : 1 / 2 ≤ nmSigma μ := by
  rw [nmSigma, one_div, one_div]
  exact (inv_le_inv₀ zero_lt_two (by linarith)).mpr (by linarith)

theorem nmExpP_pos {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : 0 < nmExpP μ := by
  rw [nmExpP]; linarith [nmSigma_pos hμ0 hμ1]

theorem nmExpP_lt_one {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : nmExpP μ < 1 := by
  rw [nmExpP]; linarith [nmSigma_lt_one hμ0 hμ1]

theorem nmExpChi_gt_one {μ : ℝ} (hμ1 : μ < 1) : 1 < nmExpChi μ := by
  rw [nmExpChi]; linarith

theorem nmExpChi_lt_four_thirds {μ : ℝ} (hμ0 : 0 ≤ μ) : nmExpChi μ < 4 / 3 := by
  rw [nmExpChi]; linarith

theorem nmEta_pos {μ : ℝ} (hμ1 : μ < 1) : 0 < nmEta μ := by
  rw [nmEta]; linarith

theorem nmOmega_pos {μ : ℝ} (hμ1 : μ < 1) : 0 < nmOmega μ := by
  rw [nmOmega]; linarith

/-- Exact viscosity cancellation identity `σ - p * μ = (1 - μ) / 2`. -/
theorem nmSigma_sub_p_mul_mu {μ : ℝ} (hμ1 : μ < 1) :
    nmSigma μ - nmExpP μ * μ = (1 - μ) / 2 := by
  rw [nmExpP, nmSigma]
  have h2 : (2 : ℝ) - μ ≠ 0 := by linarith
  field_simp
  ring

/-! ### Step 3 Exponent Inequalities (`GGKTZ_revised.tex:2436-2495`) -/

/-- Step 3 exponent bound for Term 1: `-3 - σ + η ≤ -a * χ - ω`. -/
theorem nm_exp1_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    -3 - nmSigma μ + nmEta μ ≤ -nmExpA * nmExpChi μ - nmOmega μ := by
  have hσ := nmSigma_ge_half hμ0 hμ1
  rw [nmExpA, nmExpChi, nmEta, nmOmega]
  linarith

/-- Step 3 exponent bound for Term 2:
`-3 - σ + p * μ + (4 - a - min a m) / χ ≤ -a * χ - ω`. -/
theorem nm_exp2_le {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {m : ℕ} (hm : 1 ≤ m) :
    -3 - nmSigma μ + nmExpP μ * μ + (4 - nmExpA - min nmExpA (m : ℝ)) / nmExpChi μ ≤
      -nmExpA * nmExpChi μ - nmOmega μ := by
  have hχ : 0 < nmExpChi μ := by linarith [nmExpChi_gt_one hμ1]
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hmin : (1 : ℝ) ≤ min nmExpA (m : ℝ) := le_min (by rw [nmExpA]; norm_num) hm_real
  have hnum_le : 4 - nmExpA - min nmExpA (m : ℝ) ≤ 3 / 2 := by
    rw [nmExpA] at hmin ⊢
    linarith
  have hdiv_le : (4 - nmExpA - min nmExpA (m : ℝ)) / nmExpChi μ ≤ (3 / 2) / nmExpChi μ :=
    div_le_div_of_nonneg_right hnum_le hχ.le
  have hcancel := nmSigma_sub_p_mul_mu hμ1
  have hsub_le : -3 - nmSigma μ + nmExpP μ * μ + (3 / 2) / nmExpChi μ ≤
      -nmExpA * nmExpChi μ - nmOmega μ := by
    have hkey : (3 / 2 : ℝ) ≤ nmExpChi μ * (3 + nmSigma μ - nmExpP μ * μ - nmExpA * nmExpChi μ -
        nmOmega μ) := by
      rw [add_sub_assoc, hcancel, nmExpA, nmExpChi, nmOmega]
      have hδ0 : 0 < 1 - μ := by linarith
      nlinarith
    have hkey' : (3 / 2 : ℝ) / nmExpChi μ ≤
        3 + nmSigma μ - nmExpP μ * μ - nmExpA * nmExpChi μ - nmOmega μ :=
      (div_le_iff₀ hχ).mpr (by linarith)
    linarith
  linarith

/-- Step 3 exponent bound for Term 3: `-2 - σ - a ≤ -a * χ - ω`. -/
theorem nm_exp3_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    -2 - nmSigma μ - nmExpA ≤ -nmExpA * nmExpChi μ - nmOmega μ := by
  have hσ := nmSigma_ge_half hμ0 hμ1
  rw [nmExpA, nmExpChi, nmOmega]
  linarith

/-- Step 3 exponent bound for Term 4:
`-2 - σ - a + p * μ + (3 - a) / χ ≤ -a * χ - ω`. -/
theorem nm_exp4_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    -2 - nmSigma μ - nmExpA + nmExpP μ * μ + (3 - nmExpA) / nmExpChi μ ≤
      -nmExpA * nmExpChi μ - nmOmega μ := by
  have h2 := nm_exp2_le hμ0 hμ1 (m := 1) le_rfl
  have hmin : min nmExpA ((1 : ℕ) : ℝ) = 1 := by
    rw [nmExpA]; norm_num
  rw [hmin] at h2
  have hnum_eq : 3 - nmExpA = 4 - nmExpA - 1 := by ring
  have ha1 : 1 ≤ nmExpA := by rw [nmExpA]; norm_num
  rw [hnum_eq]
  linarith

/-- Step 3 exponent bound for Term 5: `1 - 2 * a ≤ -a * χ - ω`. -/
theorem nm_exp5_le {μ : ℝ} (hμ0 : 0 ≤ μ) (_hμ1 : μ < 1) :
    1 - 2 * nmExpA ≤ -nmExpA * nmExpChi μ - nmOmega μ := by
  rw [nmExpA, nmExpChi, nmOmega]
  linarith

/-! ### Basic Properties of `nmScale` and Elementary Growth Bounds -/

@[simp]
theorem nmScale_zero (θ₀ χ : ℝ) : nmScale θ₀ χ 0 = θ₀ := by
  simp [nmScale]

theorem nmScale_succ {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀) (χ : ℝ) (k : ℕ) :
    nmScale θ₀ χ (k + 1) = (nmScale θ₀ χ k) ^ χ := by
  unfold nmScale
  rw [pow_succ, Real.rpow_mul hθ0]

theorem nmScale_ge_theta0 {θ₀ χ : ℝ} (hθ : 1 ≤ θ₀) (hχ : 1 ≤ χ) (k : ℕ) :
    θ₀ ≤ nmScale θ₀ χ k := by
  unfold nmScale
  conv_lhs => rw [← Real.rpow_one θ₀]
  exact Real.rpow_le_rpow_of_exponent_le hθ (one_le_pow₀ hχ)

theorem nmScale_ge_two {θ₀ χ : ℝ} (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (k : ℕ) :
    2 ≤ nmScale θ₀ χ k :=
  hθ.trans (nmScale_ge_theta0 (by linarith) hχ.le k)

theorem nmScale_pos {θ₀ χ : ℝ} (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (k : ℕ) :
    0 < nmScale θ₀ χ k := by
  linarith [nmScale_ge_two hθ hχ k]

theorem nmScale_mono {θ₀ χ : ℝ} (hθ : 2 ≤ θ₀) (hχ : 1 < χ) {j k : ℕ} (hjk : j ≤ k) :
    nmScale θ₀ χ j ≤ nmScale θ₀ χ k := by
  unfold nmScale
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (pow_le_pow_right₀ hχ.le hjk)

/-- Bernoulli linear lower bound `1 + j * (χ - 1) ≤ χ ^ j` for `1 < χ`. -/
theorem chi_pow_ge_linear {χ : ℝ} (hχ : 1 < χ) (j : ℕ) :
    1 + (j : ℝ) * (χ - 1) ≤ χ ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow_ge : (1 : ℝ) ≤ χ ^ j := one_le_pow₀ hχ.le
    rw [Nat.cast_succ, pow_succ]
    nlinarith [sub_nonneg.mpr hχ.le]

/-- Quadratic lower bound `j * (j - 1) * ((χ - 1)^2 / 2) ≤ χ ^ j - 1` for `1 < χ`. -/
theorem chi_pow_sub_one_ge_sq {χ : ℝ} (hχ : 1 < χ) (j : ℕ) :
    (j : ℝ) * ((j : ℝ) - 1) * ((χ - 1) ^ 2 / 2) ≤ χ ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hbern := chi_pow_ge_linear hχ j
    have hpow_ge : (1 : ℝ) ≤ χ ^ j := one_le_pow₀ hχ.le
    rw [Nat.cast_succ, pow_succ χ j]
    have hstep : χ ^ j * χ - 1 = (χ ^ j - 1) + χ ^ j * (χ - 1) := by ring
    rw [hstep]
    nlinarith [sub_nonneg.mpr hχ.le]

/-- Closed-form finite geometric sum identity `(1 - q ^ N) / (1 - q)`. -/
private lemma geom_finset_sum_eq {q : ℝ} (hq1 : q ≠ 1) (N : ℕ) :
    ∑ r ∈ Finset.range N, q ^ r = (1 - q ^ N) / (1 - q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    field_simp
    ring

/-- Finite geometric sum upper bound `∑_{r < N} q ^ r ≤ (1 - q)⁻¹` for `0 ≤ q < 1`. -/
theorem geom_finset_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ r ∈ Finset.range N, q ^ r ≤ (1 - q)⁻¹ := by
  rw [geom_finset_sum_eq hq1.ne N, div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (sub_le_self 1 (pow_nonneg hq0 N)) (inv_nonneg.mpr (by linarith [hq1]))

private lemma sum_range_reverse_eq {f : ℕ → ℝ} (N : ℕ) :
    ∑ i ∈ Finset.range N, f (N - 1 - i) = ∑ j ∈ Finset.range N, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_zero]
    have hcongr : ∑ x ∈ Finset.range N, f (N + 1 - 1 - (x + 1)) =
        ∑ x ∈ Finset.range N, f (N - 1 - x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < N := Finset.mem_range.mp hx
      congr 1
      omega
    rw [hcongr, ih, Nat.add_sub_cancel, add_comm]

/-! ### Elementary Finite Scale Sums and Decay Lemmas -/

/-- **Sum 1 (Superexponential tail)**: for `1 < a` and `1 < χ`, there exists `C > 0`
(depending only on `a, χ`) such that for every `θ₀ ≥ 2` and `k, j : ℕ`,
`∑_{r < j} θ_{k + r} ^ (1 - a) ≤ C * θ_k ^ (1 - a)`. -/
theorem nm_superexp_tail_sum {a χ : ℝ} (ha : 1 < a) (hχ : 1 < χ) :
    ∃ C > 0, ∀ {θ₀ : ℝ}, 2 ≤ θ₀ → ∀ k j : ℕ,
      ∑ r ∈ Finset.range j, (nmScale θ₀ χ (k + r)) ^ (1 - a) ≤
        C * (nmScale θ₀ χ k) ^ (1 - a) := by
  let d : ℝ := (1 - a) * (χ - 1)
  have hd_neg : d < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  let q : ℝ := (2 : ℝ) ^ d
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) d
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hd_neg
  refine ⟨(1 - q)⁻¹, inv_pos.mpr (by linarith), fun {θ₀} hθ k j ↦ ?_⟩
  have hθ1 : 1 ≤ θ₀ := by linarith
  have hterm : ∀ r : ℕ, (nmScale θ₀ χ (k + r)) ^ (1 - a) ≤
      (nmScale θ₀ χ k) ^ (1 - a) * q ^ r := fun r ↦ by
    unfold nmScale
    rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
    have hpow_ge : (1 : ℝ) ≤ χ ^ k := one_le_pow₀ hχ.le
    have hr_nonneg : 0 ≤ (r : ℝ) * (χ - 1) := mul_nonneg (Nat.cast_nonneg r) (by linarith)
    have hexp_ge : χ ^ k + (r : ℝ) * (χ - 1) ≤ χ ^ (k + r) := by
      rw [pow_add]
      nlinarith [chi_pow_ge_linear hχ r]
    have hexp_le : χ ^ (k + r) * (1 - a) ≤ χ ^ k * (1 - a) + (r : ℝ) * d := by
      have hm := mul_le_mul_of_nonpos_right hexp_ge (by linarith : 1 - a ≤ 0)
      dsimp only [d]
      linarith
    have hrpow1 : θ₀ ^ (χ ^ (k + r) * (1 - a)) ≤ θ₀ ^ (χ ^ k * (1 - a) + (r : ℝ) * d) :=
      Real.rpow_le_rpow_of_exponent_le hθ1 hexp_le
    rw [Real.rpow_add (by linarith)] at hrpow1
    have hbase_le : θ₀ ^ d ≤ q :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hθ hd_neg.le
    have hpow_le : θ₀ ^ ((r : ℝ) * d) ≤ q ^ r := by
      rw [mul_comm, Real.rpow_mul (by linarith : 0 ≤ θ₀), Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) d) hbase_le r
    exact hrpow1.trans (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (by linarith) _))
  calc ∑ r ∈ Finset.range j, (nmScale θ₀ χ (k + r)) ^ (1 - a)
      ≤ ∑ r ∈ Finset.range j, (nmScale θ₀ χ k) ^ (1 - a) * q ^ r :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = (nmScale θ₀ χ k) ^ (1 - a) * ∑ r ∈ Finset.range j, q ^ r := by
        rw [Finset.mul_sum]
    _ ≤ (nmScale θ₀ χ k) ^ (1 - a) * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_finset_sum_le hq0 hq1 j)
          (Real.rpow_nonneg (nmScale_pos hθ hχ k).le _)
    _ = (1 - q)⁻¹ * (nmScale θ₀ χ k) ^ (1 - a) := mul_comm _ _

/-- Superexponential decay `nmScale θ₀ χ k ^ (-α) → 0` as `k → ∞` for `α > 0`, `χ > 1`,
`θ₀ ≥ 2`. -/
theorem nmScale_rpow_neg_tendsto_zero {α χ θ₀ : ℝ} (hα : 0 < α) (hχ : 1 < χ) (hθ : 2 ≤ θ₀) :
    Tendsto (fun k : ℕ ↦ (nmScale θ₀ χ k) ^ (-α)) atTop (𝓝 0) := by
  let q : ℝ := (2 : ℝ) ^ (-α * (χ - 1))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  have hqt : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  refine squeeze_zero (fun k ↦ Real.rpow_nonneg (nmScale_pos hθ hχ k).le _) (fun k ↦ ?_) hqt
  unfold nmScale
  rw [← Real.rpow_mul (by linarith)]
  have hexp : 1 + (k : ℝ) * (χ - 1) ≤ χ ^ k := chi_pow_ge_linear hχ k
  have hpow : θ₀ ^ (χ ^ k * (-α)) ≤ θ₀ ^ ((k : ℝ) * (-α * (χ - 1))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hpow' : θ₀ ^ ((k : ℝ) * (-α * (χ - 1))) ≤ q ^ k := by
    have hbase : θ₀ ^ (-α * (χ - 1)) ≤ q := Real.rpow_le_rpow_of_nonpos (by norm_num) hθ
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [mul_comm (k : ℝ) (-α * (χ - 1)), Real.rpow_mul (by linarith : 0 ≤ θ₀), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hbase k
  exact hpow.trans hpow'

/-- **Sum 2 (High-norm sum)**: for `γ > 0` and `1 < χ`, there exists `C > 0`
(depending only on `γ, χ`) such that `∑_{i < k} θ_i ^ γ ≤ C * θ_k ^ (γ / χ)`. -/
theorem nm_high_sum_le {γ χ : ℝ} (hγ : 0 < γ) (hχ : 1 < χ) :
    ∃ C > 0, ∀ {θ₀ : ℝ}, 2 ≤ θ₀ → ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (nmScale θ₀ χ i) ^ γ ≤
        C * (nmScale θ₀ χ k) ^ (γ / χ) := by
  let d : ℝ := -γ * (χ - 1)
  have hd_neg : d < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  let q : ℝ := (2 : ℝ) ^ d
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) d
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hd_neg
  refine ⟨(1 - q)⁻¹, inv_pos.mpr (by linarith), fun {θ₀} hθ k ↦ ?_⟩
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (nmScale_pos hθ hχ 0).le _)
  | succ k' =>
    have hscale_div : (nmScale θ₀ χ (k' + 1)) ^ (γ / χ) = (nmScale θ₀ χ k') ^ γ := by
      rw [nmScale_succ (by linarith) χ k', ← Real.rpow_mul (nmScale_pos hθ hχ k').le,
        mul_div_cancel₀ γ (by linarith : χ ≠ 0)]
    rw [hscale_div]
    have hterm : ∀ i ∈ Finset.range (k' + 1), (nmScale θ₀ χ i) ^ γ ≤
        (nmScale θ₀ χ k') ^ γ * q ^ (k' - i) := fun i hi ↦ by
      have hi_le : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      unfold nmScale
      rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
      have hpow_ge : (1 : ℝ) ≤ χ ^ i := one_le_pow₀ hχ.le
      have hsub_ge : ((k' - i : ℕ) : ℝ) * (χ - 1) ≤ χ ^ k' - χ ^ i := by
        have hsum : χ ^ k' = χ ^ i * χ ^ (k' - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi_le]
        rw [hsum]
        have hlin := chi_pow_ge_linear hχ (k' - i)
        nlinarith [mul_nonneg (Nat.cast_nonneg (k' - i)) (by linarith : 0 ≤ χ - 1)]
      have hexp_le : χ ^ i * γ ≤ χ ^ k' * γ + ((k' - i : ℕ) : ℝ) * d := by
        dsimp only [d]; nlinarith
      have hrpow1 : θ₀ ^ (χ ^ i * γ) ≤ θ₀ ^ (χ ^ k' * γ + ((k' - i : ℕ) : ℝ) * d) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
      rw [Real.rpow_add (by linarith)] at hrpow1
      have hbase_le : θ₀ ^ d ≤ q := Real.rpow_le_rpow_of_nonpos (by norm_num) hθ hd_neg.le
      have hpow_le : θ₀ ^ (((k' - i : ℕ) : ℝ) * d) ≤ q ^ (k' - i) := by
        rw [mul_comm, Real.rpow_mul (by linarith : 0 ≤ θ₀), Real.rpow_natCast]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) d) hbase_le (k' - i)
      exact hrpow1.trans (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (by linarith) _))
    calc ∑ i ∈ Finset.range (k' + 1), (nmScale θ₀ χ i) ^ γ
        ≤ ∑ i ∈ Finset.range (k' + 1), (nmScale θ₀ χ k') ^ γ * q ^ (k' - i) :=
          Finset.sum_le_sum hterm
      _ = (nmScale θ₀ χ k') ^ γ * ∑ i ∈ Finset.range (k' + 1), q ^ (k' - i) := by
          rw [Finset.mul_sum]
      _ = (nmScale θ₀ χ k') ^ γ * ∑ j ∈ Finset.range (k' + 1), q ^ j := by
          congr 1
          exact sum_range_reverse_eq (f := fun j ↦ q ^ j) (k' + 1)
      _ ≤ (nmScale θ₀ χ k') ^ γ * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_finset_sum_le hq0 hq1 (k' + 1))
            (Real.rpow_nonneg (nmScale_pos hθ hχ k').le _)
      _ = (1 - q)⁻¹ * (nmScale θ₀ χ k') ^ γ := mul_comm _ _

/-- **Sum 3 (Weighted recurrence sum)**: for `1 ≤ C_ρ`, `0 < d`, `1 < χ`, there exists `C > 0`
(depending only on `C_ρ, d, χ`) such that
`∑_{i < k} C_ρ ^ (k - 1 - i) * θ_i ^ d ≤ C * θ_k ^ (d / χ)`. -/
theorem nm_weighted_sum_le {C_ρ d χ : ℝ} (hC : 1 ≤ C_ρ) (hd : 0 < d) (hχ : 1 < χ) :
    ∃ C > 0, ∀ {θ₀ : ℝ}, 2 ≤ θ₀ → ∀ k : ℕ,
      ∑ i ∈ Finset.range k, C_ρ ^ (k - 1 - i) * (nmScale θ₀ χ i) ^ d ≤
        C * (nmScale θ₀ χ k) ^ (d / χ) := by
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (2 * C_ρ)
  have hM_two : 2 * C_ρ ≤ (2 : ℝ) ^ M := by
    have hlt : M < 2 ^ M := Nat.lt_two_pow_self
    have hlt' : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast hlt
    linarith
  have hc_pos : 0 < d * ((χ - 1) ^ 2 / 2) := mul_pos hd (by positivity)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt ((M : ℝ) / (d * ((χ - 1) ^ 2 / 2)))
  let J : ℕ := max (K + 1) 2
  have hJ2 : 2 ≤ J := le_max_right _ _
  have hMJ : (M : ℝ) ≤ d * ((J : ℝ) - 1) * ((χ - 1) ^ 2 / 2) := by
    have hKJ : (K : ℝ) ≤ (J : ℝ) - 1 := by
      have : K + 1 ≤ J := le_max_left _ _
      have : (K : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast this
      linarith
    have hdiv : (M : ℝ) / (d * ((χ - 1) ^ 2 / 2)) ≤ (J : ℝ) - 1 := hK_gt.le.trans hKJ
    calc (M : ℝ) ≤ ((J : ℝ) - 1) * (d * ((χ - 1) ^ 2 / 2)) := (div_le_iff₀ hc_pos).mp hdiv
      _ = d * ((J : ℝ) - 1) * ((χ - 1) ^ 2 / 2) := by ring
  let w : ℕ → ℝ := fun j ↦ C_ρ ^ j * (2 : ℝ) ^ (-d * (χ ^ j - 1))
  have hw_nn : ∀ j : ℕ, 0 ≤ w j := fun j ↦
    mul_nonneg (pow_nonneg (by linarith) j) (Real.rpow_nonneg (by norm_num) _)
  have hw_small : ∀ j : ℕ, j < J → w j ≤ C_ρ ^ J := fun j hj ↦ by
    have hpow_ge : (1 : ℝ) ≤ χ ^ j := one_le_pow₀ hχ.le
    have hrpow_le : (2 : ℝ) ^ (-d * (χ ^ j - 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hC_le : C_ρ ^ j ≤ C_ρ ^ J := pow_le_pow_right₀ hC hj.le
    calc w j = C_ρ ^ j * (2 : ℝ) ^ (-d * (χ ^ j - 1)) := rfl
      _ ≤ C_ρ ^ J * 1 := mul_le_mul hC_le hrpow_le (Real.rpow_nonneg (by norm_num) _)
          (pow_nonneg (by linarith) J)
      _ = C_ρ ^ J := mul_one _
  have hw_tail : ∀ j : ℕ, J ≤ j → w j ≤ (1 / 2 : ℝ) ^ j := fun j hj ↦ by
    have hj_sub : (J : ℝ) - 1 ≤ (j : ℝ) - 1 := by
      have : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hquad := chi_pow_sub_one_ge_sq hχ j
    have hjm : (j : ℝ) * (M : ℝ) ≤ d * (χ ^ j - 1) := by
      have hM_j : (M : ℝ) ≤ d * ((j : ℝ) - 1) * ((χ - 1) ^ 2 / 2) := by
        refine hMJ.trans ?_
        have h1 := mul_le_mul_of_nonneg_left hj_sub hd.le
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      calc (j : ℝ) * (M : ℝ)
          ≤ (j : ℝ) * (d * ((j : ℝ) - 1) * ((χ - 1) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hM_j (Nat.cast_nonneg j)
        _ = d * ((j : ℝ) * ((j : ℝ) - 1) * ((χ - 1) ^ 2 / 2)) := by ring
        _ ≤ d * (χ ^ j - 1) := mul_le_mul_of_nonneg_left hquad hd.le
    have hrpow_le : (2 : ℝ) ^ (-d * (χ ^ j - 1)) ≤ ((2 : ℝ) ^ M)⁻¹ ^ j := by
      have h1 : (2 : ℝ) ^ (-d * (χ ^ j - 1)) ≤ (2 : ℝ) ^ (-(j : ℝ) * (M : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have h2 : (2 : ℝ) ^ (-(j : ℝ) * (M : ℝ)) = ((2 : ℝ) ^ M)⁻¹ ^ j := by
        rw [show -(j : ℝ) * (M : ℝ) = ((M : ℕ) : ℝ) * (-(j : ℝ)) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_natCast, ← Real.rpow_natCast _ j,
          Real.rpow_neg (by positivity)]
        simp [inv_pow]
      exact h1.trans_eq h2
    have hdiv_le : C_ρ * ((2 : ℝ) ^ M)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    calc w j = C_ρ ^ j * (2 : ℝ) ^ (-d * (χ ^ j - 1)) := rfl
      _ ≤ C_ρ ^ j * ((2 : ℝ) ^ M)⁻¹ ^ j :=
          mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg (by linarith) j)
      _ = (C_ρ * ((2 : ℝ) ^ M)⁻¹) ^ j := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ j :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (inv_nonneg.mpr (by positivity))) hdiv_le j
  let C_tot : ℝ := (J : ℝ) * C_ρ ^ J + 2
  have hC_tot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_tot_pos, fun {θ₀} hθ k ↦ ?_⟩
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg hC_tot_pos.le (Real.rpow_nonneg (nmScale_pos hθ hχ 0).le _)
  | succ k' =>
    have hscale_div : (nmScale θ₀ χ (k' + 1)) ^ (d / χ) = (nmScale θ₀ χ k') ^ d := by
      rw [nmScale_succ (by linarith) χ k', ← Real.rpow_mul (nmScale_pos hθ hχ k').le,
        mul_div_cancel₀ d (by linarith : χ ≠ 0)]
    rw [hscale_div]
    have hterm : ∀ i ∈ Finset.range (k' + 1),
        C_ρ ^ (k' - i) * (nmScale θ₀ χ i) ^ d ≤ (nmScale θ₀ χ k') ^ d * w (k' - i) :=
        fun i hi ↦ by
      have hi_le : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow_ge : (1 : ℝ) ≤ χ ^ i := one_le_pow₀ hχ.le
      have hsub_ge : χ ^ (k' - i) - 1 ≤ χ ^ k' - χ ^ i := by
        have hsum : χ ^ k' = χ ^ i * χ ^ (k' - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi_le]
        rw [hsum]
        have hlin : (1 : ℝ) ≤ χ ^ (k' - i) := one_le_pow₀ hχ.le
        nlinarith
      unfold nmScale
      rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
      have hexp_le : χ ^ i * d ≤ χ ^ k' * d + (-d * (χ ^ (k' - i) - 1)) := by nlinarith
      have hrpow1 : θ₀ ^ (χ ^ i * d) ≤ θ₀ ^ (χ ^ k' * d + (-d * (χ ^ (k' - i) - 1))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
      rw [Real.rpow_add (by linarith)] at hrpow1
      have hsub_nn : 0 ≤ χ ^ (k' - i) - 1 := by
        linarith [(one_le_pow₀ hχ.le : (1 : ℝ) ≤ χ ^ (k' - i))]
      have hbase_le : θ₀ ^ (-d * (χ ^ (k' - i) - 1)) ≤ (2 : ℝ) ^ (-d * (χ ^ (k' - i) - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hθ
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsub_nn)
      have hrpow2 := hrpow1.trans (mul_le_mul_of_nonneg_left hbase_le
        (Real.rpow_nonneg (by linarith) _))
      calc C_ρ ^ (k' - i) * θ₀ ^ (χ ^ i * d)
          ≤ C_ρ ^ (k' - i) * (θ₀ ^ (χ ^ k' * d) * (2 : ℝ) ^ (-d * (χ ^ (k' - i) - 1))) :=
            mul_le_mul_of_nonneg_left hrpow2 (pow_nonneg (by linarith) _)
        _ = θ₀ ^ (χ ^ k' * d) * w (k' - i) := by dsimp only [w]; ring
    have hw_sum_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, w j ≤ C_tot := fun n ↦ by
      rcases le_total n J with hnJ | hJn
      · calc ∑ j ∈ Finset.range n, w j
            ≤ ∑ _j ∈ Finset.range n, C_ρ ^ J :=
              Finset.sum_le_sum fun j hj ↦ hw_small j ((Finset.mem_range.mp hj).trans_le hnJ)
          _ = (n : ℝ) * C_ρ ^ J := by simp
          _ ≤ (J : ℝ) * C_ρ ^ J := mul_le_mul_of_nonneg_right (by exact_mod_cast hnJ)
              (pow_nonneg (by linarith) J)
          _ ≤ C_tot := by dsimp only [C_tot]; linarith
      · rw [show n = J + (n - J) from (Nat.add_sub_cancel' hJn).symm, Finset.sum_range_add]
        have hs1 : ∑ j ∈ Finset.range J, w j ≤ (J : ℝ) * C_ρ ^ J := by
          calc ∑ j ∈ Finset.range J, w j
              ≤ ∑ _j ∈ Finset.range J, C_ρ ^ J :=
                Finset.sum_le_sum fun j hj ↦ hw_small j (Finset.mem_range.mp hj)
            _ = (J : ℝ) * C_ρ ^ J := by simp
        have hs2 : ∑ r ∈ Finset.range (n - J), w (J + r) ≤ 2 := by
          calc ∑ r ∈ Finset.range (n - J), w (J + r)
              ≤ ∑ r ∈ Finset.range (n - J), (1 / 2 : ℝ) ^ (J + r) :=
                Finset.sum_le_sum fun r _ ↦ hw_tail (J + r) (Nat.le_add_right J r)
            _ ≤ ∑ r ∈ Finset.range (n - J), (1 / 2 : ℝ) ^ r :=
                Finset.sum_le_sum fun r _ ↦
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left r J)
            _ ≤ (1 - (1 / 2 : ℝ))⁻¹ := geom_finset_sum_le (by norm_num) (by norm_num) (n - J)
            _ = 2 := by norm_num
        dsimp only [C_tot]
        linarith
    calc ∑ i ∈ Finset.range (k' + 1), C_ρ ^ (k' + 1 - 1 - i) * (nmScale θ₀ χ i) ^ d
        = ∑ i ∈ Finset.range (k' + 1), C_ρ ^ (k' - i) * (nmScale θ₀ χ i) ^ d := by
          simp only [Nat.add_sub_cancel]
      _ ≤ ∑ i ∈ Finset.range (k' + 1), (nmScale θ₀ χ k') ^ d * w (k' - i) :=
          Finset.sum_le_sum hterm
      _ = (nmScale θ₀ χ k') ^ d * ∑ i ∈ Finset.range (k' + 1), w (k' - i) := by
          rw [Finset.mul_sum]
      _ = (nmScale θ₀ χ k') ^ d * ∑ j ∈ Finset.range (k' + 1), w j := by
          congr 1; exact sum_range_reverse_eq (f := w) (k' + 1)
      _ ≤ (nmScale θ₀ χ k') ^ d * C_tot :=
          mul_le_mul_of_nonneg_left (hw_sum_le (k' + 1))
            (Real.rpow_nonneg (nmScale_pos hθ hχ k').le _)
      _ = C_tot * (nmScale θ₀ χ k') ^ d := mul_comm _ _

/-- **Sum 4 (Geometric vs superexponential growth)**: for `1 ≤ C_ρ`, `0 < η`, `1 < χ`,
there exists `C > 0` (depending only on `C_ρ, η, χ`) such that for all `θ₀ ≥ 2` and `k : ℕ`,
`C_ρ ^ k ≤ C * θ_k ^ η`. -/
theorem nm_geom_le_scale_rpow {C_ρ η χ : ℝ} (hC : 1 ≤ C_ρ) (hη : 0 < η) (hχ : 1 < χ) :
    ∃ C > 0, ∀ {θ₀ : ℝ}, 2 ≤ θ₀ → ∀ k : ℕ, C_ρ ^ k ≤ C * (nmScale θ₀ χ k) ^ η := by
  obtain ⟨M, hM_gt⟩ := exists_nat_gt C_ρ
  have hM_two : C_ρ ≤ (2 : ℝ) ^ M := by
    have hlt : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hc_pos : 0 < η * ((χ - 1) ^ 2 / 2) := mul_pos hη (by positivity)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt ((M : ℝ) / (η * ((χ - 1) ^ 2 / 2)))
  let J : ℕ := max (K + 1) 2
  have hMJ : (M : ℝ) ≤ η * ((J : ℝ) - 1) * ((χ - 1) ^ 2 / 2) := by
    have hKJ : (K : ℝ) ≤ (J : ℝ) - 1 := by
      have : K + 1 ≤ J := le_max_left _ _
      have : (K : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast this
      linarith
    have hdiv : (M : ℝ) / (η * ((χ - 1) ^ 2 / 2)) ≤ (J : ℝ) - 1 := hK_gt.le.trans hKJ
    calc (M : ℝ) ≤ ((J : ℝ) - 1) * (η * ((χ - 1) ^ 2 / 2)) := (div_le_iff₀ hc_pos).mp hdiv
      _ = η * ((J : ℝ) - 1) * ((χ - 1) ^ 2 / 2) := by ring
  let C_η : ℝ := max (C_ρ ^ J) 1
  refine ⟨C_η, by positivity, fun {θ₀} hθ k ↦ ?_⟩
  rcases lt_or_ge k J with hkJ | hJk
  · have hscale1 : 1 ≤ (nmScale θ₀ χ k) ^ η :=
      Real.one_le_rpow (by linarith [nmScale_ge_two hθ hχ k]) hη.le
    calc C_ρ ^ k ≤ C_ρ ^ J := pow_le_pow_right₀ hC hkJ.le
      _ ≤ C_η := le_max_left _ _
      _ ≤ C_η * (nmScale θ₀ χ k) ^ η := le_mul_of_one_le_right (by positivity) hscale1
  · have hk_sub : (J : ℝ) - 1 ≤ (k : ℝ) - 1 := by
      have : (J : ℝ) ≤ (k : ℝ) := by exact_mod_cast hJk
      linarith
    have hquad := chi_pow_sub_one_ge_sq hχ k
    have hkM : (k : ℝ) * (M : ℝ) ≤ η * χ ^ k := by
      have hMk : (M : ℝ) ≤ η * ((k : ℝ) - 1) * ((χ - 1) ^ 2 / 2) := by
        refine hMJ.trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sub hη.le) (by positivity)
      calc (k : ℝ) * (M : ℝ)
          ≤ (k : ℝ) * (η * ((k : ℝ) - 1) * ((χ - 1) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hMk (Nat.cast_nonneg k)
        _ = η * ((k : ℝ) * ((k : ℝ) - 1) * ((χ - 1) ^ 2 / 2)) := by ring
        _ ≤ η * (χ ^ k - 1) := mul_le_mul_of_nonneg_left hquad hη.le
        _ ≤ η * χ ^ k := by linarith
    have hpow_le : C_ρ ^ k ≤ (nmScale θ₀ χ k) ^ η := by
      unfold nmScale
      rw [← Real.rpow_mul (by linarith)]
      have h1 : C_ρ ^ k ≤ ((2 : ℝ) ^ M) ^ k := pow_le_pow_left₀ (by linarith) hM_two k
      have h2 : ((2 : ℝ) ^ M) ^ k = (2 : ℝ) ^ ((k : ℝ) * (M : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ M) k, ← Real.rpow_natCast 2 M,
          ← Real.rpow_mul (by norm_num), mul_comm]
      have h3 : (2 : ℝ) ^ ((k : ℝ) * (M : ℝ)) ≤ (2 : ℝ) ^ (χ ^ k * η) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have h4 : (2 : ℝ) ^ (χ ^ k * η) ≤ θ₀ ^ (χ ^ k * η) :=
        Real.rpow_le_rpow (by norm_num) hθ
          (mul_nonneg (pow_nonneg (by linarith : 0 ≤ χ) k) hη.le)
      exact h1.trans (h2.trans_le (h3.trans h4))
    have h1C : 1 ≤ C_η := le_max_right _ _
    exact hpow_le.trans (le_mul_of_one_le_left (Real.rpow_nonneg (nmScale_pos hθ hχ k).le _) h1C)

/-- Unrolling a linear recurrence `a (i + 1) ≤ C_ρ * a i + b i`. -/
theorem recurrence_unroll {C_ρ : ℝ} (hC : 0 ≤ C_ρ) {a b : ℕ → ℝ}
    (hstep : ∀ i : ℕ, a (i + 1) ≤ C_ρ * a i + b i) (k : ℕ) :
    a k ≤ C_ρ ^ k * a 0 + ∑ i ∈ Finset.range k, C_ρ ^ (k - 1 - i) * b i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := (hstep k).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hC) (b k))
    have hsum : C_ρ * (C_ρ ^ k * a 0 + ∑ i ∈ Finset.range k, C_ρ ^ (k - 1 - i) * b i) + b k =
        C_ρ ^ (k + 1) * a 0 + ∑ i ∈ Finset.range (k + 1), C_ρ ^ (k + 1 - 1 - i) * b i := by
      rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum, Finset.sum_range_succ]
      have hre : ∑ x ∈ Finset.range k, C_ρ * (C_ρ ^ (k - 1 - x) * b x) =
          ∑ x ∈ Finset.range k, C_ρ ^ (k - x) * b x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx_lt : x < k := Finset.mem_range.mp hx
        rw [← mul_assoc, ← pow_succ']
        congr 2
        omega
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, hre]
      ring
    exact h1.trans_eq hsum

end

end

end Papers.arxiv_2611_15678
