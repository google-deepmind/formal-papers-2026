/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Recurrence
public import Papers.arxiv_2609_07802.SecondOrder
public import Papers.arxiv_2609_07802.AllOrders

/-!
# Theorem 4 and the leading asymptotics (1.4), (1.17), (1.18)
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open MeasureTheory Real Finset Filter Asymptotics Topology

/-- The `α`-expansion property of Theorem 4 (1.15) at order `M`, for coefficient sequences
`P Q` (only indices `1..M` are used). -/
def AlphaExpansion (P Q : ℕ → ℝ) (M : ℕ) : Prop :=
  (fun d : ℕ ↦ alphaC d - 8 / (3 * π) -
      ∑ j ∈ Icc 1 M, (P j * Real.log d + Q j) / (d : ℝ) ^ (2 * j)) =O[atTop]
    fun d : ℕ ↦ Real.log d / (d : ℝ) ^ (2 * M + 2)

/-- The `Δ`-expansion property of Theorem 4 (1.16) at order `M`, for coefficient sequences
`C D` (indices `0..M`). -/
def DeltaExpansion (C D : ℕ → ℝ) (M : ℕ) : Prop :=
  (fun d : ℕ ↦ Delta d -
      ∑ j ∈ range (M + 1), (C j * Real.log d + D j) / (d : ℝ) ^ (j + 3)) =O[atTop]
    fun d : ℕ ↦ Real.log d / (d : ℝ) ^ (M + 4)

/-- Coefficient extraction: if `(p log d + q)/d^k = O(log d / d^{k+r})` with `r ≥ 1`, then
`p = q = 0`. -/
theorem coeff_eq_zero_of_isBigO {p q : ℝ} {k r : ℕ} (hr : 1 ≤ r)
    (h : (fun d : ℕ ↦ (p * Real.log d + q) / (d : ℝ) ^ k) =O[atTop]
      fun d : ℕ ↦ Real.log d / (d : ℝ) ^ (k + r)) : p = 0 ∧ q = 0 := by
  obtain ⟨C, hC⟩ := h.bound
  have hC' : ∀ᶠ d : ℕ in atTop, |p * Real.log d + q| ≤ |C| * (Real.log d / d) := by
    filter_upwards [hC, eventually_ge_atTop 1] with d hd hd1
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hd0 : (0 : ℝ) < d := by linarith
    have hl := Real.log_nonneg hd'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_nonneg hl,
      abs_of_pos (pow_pos hd0 k), pow_add, abs_of_pos (mul_pos (pow_pos hd0 k) (pow_pos hd0 r))]
      at hd
    have hk : (0 : ℝ) < (d : ℝ) ^ k := by positivity
    have hdr : (d : ℝ) ≤ (d : ℝ) ^ r := by
      calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (d : ℝ) ^ r := pow_le_pow_right₀ hd' hr
    rw [div_le_iff₀ hk] at hd
    calc |p * Real.log d + q| ≤ C * (Real.log d / ((d : ℝ) ^ k * (d : ℝ) ^ r)) * (d : ℝ) ^ k := hd
      _ = C * (Real.log d / (d : ℝ) ^ r) := by field_simp
      _ ≤ |C| * (Real.log d / (d : ℝ) ^ r) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * (Real.log d / d) := by
          gcongr
  have hlim : Tendsto (fun d : ℕ ↦ |C| * (Real.log d / d)) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero
    have h2 := (this.comp tendsto_natCast_atTop_atTop).const_mul |C|
    simp only [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards with d; simp [Function.comp]
  have hp : p = 0 := by
    by_contra hp
    have hp' : 0 < |p| := abs_pos.mpr hp
    have hlog : Tendsto (fun d : ℕ ↦ Real.log d) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsmall : ∀ᶠ d : ℕ in atTop, |C| * (Real.log d / d) ≤ |p| / 2 * Real.log d := by
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (⌈2 * |C| / |p|⌉₊ + 1)]
        with d hd1 hd2
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have hl := Real.log_nonneg hd'
      have hd2' : 2 * |C| / |p| ≤ d := by
        have := Nat.le_ceil (2 * |C| / |p|)
        have h3 : ((⌈2 * |C| / |p|⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd2
        push_cast at h3; linarith
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hp'] at hd2'
      nlinarith [abs_nonneg C]
    obtain ⟨d, ⟨hd1, hd2⟩, hd3⟩ := ((hC'.and hsmall).and
      (hlog.eventually_gt_atTop (2 * |q| / |p| + 1))).exists
    have : |p| * Real.log d - |q| ≤ |p * Real.log d + q| := by
      have h2 : |p * Real.log d + q| ≥ |p * Real.log d| - |q| := by
        have := abs_sub_abs_le_abs_sub (p * Real.log d) (-q)
        simp only [sub_neg_eq_add, abs_neg] at this; linarith
      have hl : 0 ≤ Real.log d := by
        have := hd3; have : (0 : ℝ) ≤ 2 * |q| / |p| := by positivity
        linarith
      rw [abs_mul, abs_of_nonneg hl] at h2; linarith
    have h4 : |p| / 2 * Real.log d ≤ |q| := by linarith
    have h5 : 2 * |q| / |p| + 1 < Real.log d := hd3
    rw [div_add_one hp'.ne', div_lt_iff₀ hp'] at h5
    nlinarith
  subst hp
  refine ⟨rfl, ?_⟩
  have hq : ∀ᶠ d : ℕ in atTop, |q| ≤ |C| * (Real.log d / d) := by
    filter_upwards [hC'] with d hd; simpa using hd
  have := ge_of_tendsto hlim hq
  exact abs_nonpos_iff.mp (by linarith [abs_nonneg q])

/-- **Theorem 4** (existence): there are sequences `(P_j, Q_j)_{j≥1}` and `(C_j, D_j)_{j≥0}`
such that (1.15) and (1.16) hold for every `M ≥ 0`. -/
theorem theorem4_exists :
    ∃ P Q C D : ℕ → ℝ, (∀ M, AlphaExpansion P Q M) ∧ (∀ M, DeltaExpansion C D M) :=
  ⟨PA, QA, deltaC PA, deltaD PA QA, alpha_expansion_all, fun M ↦ by
    simpa only [DeltaExpansion, Delta_def] using delta_expansion_all M⟩

/-- **Theorem 4** (uniqueness): the coefficients in (1.15) are uniquely determined. -/
theorem theorem4_unique_alpha {P Q P' Q' : ℕ → ℝ}
    (h : ∀ M, AlphaExpansion P Q M) (h' : ∀ M, AlphaExpansion P' Q' M) :
    ∀ j, 1 ≤ j → P j = P' j ∧ Q j = Q' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hdiff := (h j).sub (h' j)
    have hsum : (fun d : ℕ ↦ (alphaC d - 8 / (3 * π) -
        ∑ i ∈ Icc 1 j, (P i * Real.log d + Q i) / (d : ℝ) ^ (2 * i)) -
        (alphaC d - 8 / (3 * π) - ∑ i ∈ Icc 1 j, (P' i * Real.log d + Q' i) / (d : ℝ) ^ (2 * i))) =
        fun d : ℕ ↦ ((P' j - P j) * Real.log d + (Q' j - Q j)) / (d : ℝ) ^ (2 * j) := by
      funext d
      have hsplit : ∀ R S : ℕ → ℝ, (∀ i, 1 ≤ i → i < j → R i = P i ∧ S i = Q i) →
          ∑ i ∈ Icc 1 j, (R i * Real.log d + S i) / (d : ℝ) ^ (2 * i) =
            ∑ i ∈ Icc 1 (j - 1), (P i * Real.log d + Q i) / (d : ℝ) ^ (2 * i) +
              (R j * Real.log d + S j) / (d : ℝ) ^ (2 * j) := by
        intro R S hRS
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega)]
        congr 1
        refine sum_congr rfl fun i hi ↦ ?_
        obtain ⟨h1, h2⟩ := mem_Icc.mp hi
        obtain ⟨e1, e2⟩ := hRS i h1 (by omega)
        rw [e1, e2]
      rw [hsplit P Q (fun i _ _ ↦ ⟨rfl, rfl⟩),
        hsplit P' Q' (fun i hi1 hi2 ↦ by
          obtain ⟨e1, e2⟩ := ih i hi2 hi1; exact ⟨e1.symm, e2.symm⟩)]
      ring
    rw [hsum] at hdiff
    have := coeff_eq_zero_of_isBigO (k := 2 * j) (r := 2) (by norm_num)
      (by simpa [show 2 * j + 2 = 2 * j + 2 by rfl] using hdiff)
    constructor <;> linarith [this.1, this.2]

/-- **Theorem 4** (uniqueness): the coefficients in (1.16) are uniquely determined. -/
theorem theorem4_unique_delta {C D C' D' : ℕ → ℝ}
    (h : ∀ M, DeltaExpansion C D M) (h' : ∀ M, DeltaExpansion C' D' M) :
    ∀ j, C j = C' j ∧ D j = D' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hdiff := (h j).sub (h' j)
    have hsum : (fun d : ℕ ↦ (Delta d -
        ∑ i ∈ range (j + 1), (C i * Real.log d + D i) / (d : ℝ) ^ (i + 3)) -
        (Delta d - ∑ i ∈ range (j + 1), (C' i * Real.log d + D' i) / (d : ℝ) ^ (i + 3))) =
        fun d : ℕ ↦ ((C' j - C j) * Real.log d + (D' j - D j)) / (d : ℝ) ^ (j + 3) := by
      funext d
      rw [sum_range_succ, sum_range_succ]
      have : ∑ i ∈ range j, (C i * Real.log d + D i) / (d : ℝ) ^ (i + 3) =
          ∑ i ∈ range j, (C' i * Real.log d + D' i) / (d : ℝ) ^ (i + 3) := by
        refine sum_congr rfl fun i hi ↦ ?_
        obtain ⟨e1, e2⟩ := ih i (mem_range.mp hi)
        rw [e1, e2]
      rw [this]
      ring
    rw [hsum] at hdiff
    have := coeff_eq_zero_of_isBigO (k := j + 3) (r := 1) le_rfl
      (by simpa [show j + 3 + 1 = j + 4 by ring] using hdiff)
    constructor <;> linarith [this.1, this.2]

/-- Equation (1.17). -/
theorem alpha_leading :
    (fun d : ℕ ↦ alphaC d - 8 / (3 * π) - (ell d - 17 / 6) / (16 * π * (d : ℝ) ^ 2)) =O[atTop]
      fun d : ℕ ↦ Real.log d / (d : ℝ) ^ 4 := by
  have h := alpha_expansion_all 1
  simp only [Icc_self, sum_singleton, PA_one, QA_one, mul_one] at h
  refine h.congr_left fun d ↦ ?_
  rw [ell_def]
  have := Real.pi_pos
  rcases eq_or_ne (d : ℝ) 0 with hd | hd
  · simp [hd]
  · field_simp
    ring

/-- Equation (1.18). -/
theorem delta_leading :
    (fun d : ℕ ↦ Delta d - (ell d - 10 / 3) / (8 * π * (d : ℝ) ^ 3)) =O[atTop]
      fun d : ℕ ↦ Real.log d / (d : ℝ) ^ 4 := by
  have h := delta_expansion_all 0
  simp only [zero_add, sum_range_one, deltaC_PA_zero, deltaD_PA_zero, ← Delta_def] at h
  refine h.congr_left fun d ↦ ?_
  rw [ell_def]
  have := Real.pi_pos
  rcases eq_or_ne (d : ℝ) 0 with hd | hd
  · simp [hd]
  · field_simp
    ring

/-- The second-order asymptotics of `α_ℂ` with an `o(d⁻²)` remainder (a weak form of (1.17)):
`16π d² (α_ℂ(d) − 8/(3π)) − log d → γ + 6 log 2 − 17/6`. This is the only asymptotic input
used in the proofs of Theorem 1 and Corollary 2. -/
theorem alpha_second_order :
    Tendsto (fun d : ℕ ↦ 16 * π * (d : ℝ) ^ 2 * (alphaC d - 8 / (3 * π)) - Real.log d) atTop
      (𝓝 (Real.eulerMascheroniConstant + 6 * Real.log 2 - 17 / 6)) :=
  alpha_second_order_aux

/-- Equation (1.4), limit part: `α_ℂ(d) → 8/(3π)`. -/
theorem tendsto_alphaC : Tendsto alphaC atTop (𝓝 (8 / (3 * π))) := by
  have h := alpha_second_order
  have hlog : Tendsto (fun d : ℕ ↦ Real.log d / (d : ℝ) ^ 2) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero
    have h2 := this.comp tendsto_natCast_atTop_atTop
    refine h2.congr' ?_
    filter_upwards with d
    simp [Function.comp]
  have hinv : Tendsto (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine this.congr fun d ↦ ?_
    simp [Function.comp]
  have hsum := ((h.add (tendsto_const_nhds (x := (0 : ℝ)))).mul hinv).add hlog
  have hsum' := (hsum.div_const (16 * π)).add (tendsto_const_nhds (x := 8 / (3 * π)))
  simp only [add_zero, mul_zero, zero_div, zero_add] at hsum'
  refine hsum'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpi := Real.pi_pos
  field_simp
  ring

/-- Equation (1.4), integral part: the first moment of the Marchenko–Pastur law with
parameter one. -/
theorem marchenkoPastur_sqrt_moment :
    ∫ x in (0 : ℝ)..4, Real.sqrt x * (1 / (2 * π) * Real.sqrt ((4 - x) / x)) = 8 / (3 * π) := by
  have hpi := Real.pi_pos
  -- the integrand is `√(4−x)/(2π)` on `(0, 4]`
  have hcongr : Set.EqOn (fun x ↦ Real.sqrt x * (1 / (2 * π) * Real.sqrt ((4 - x) / x)))
      (fun x ↦ 1 / (2 * π) * Real.sqrt (4 - x)) (Set.uIoc 0 4) := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hx0 : 0 < x := hx.1
    simp only
    rw [Real.sqrt_div' _ hx0.le]
    have : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    field_simp
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ hcongr hx)]
  rw [intervalIntegral.integral_const_mul]
  -- `∫₀⁴ √(4−x) dx = 16/3`
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 4, HasDerivAt (fun x ↦ -(2 / 3) * (4 - x) ^ ((3 : ℝ) / 2))
      (Real.sqrt (4 - x)) x := by
    intro x _
    have h := ((hasDerivAt_id x).const_sub (4 : ℝ)).rpow_const (p := (3 : ℝ) / 2)
      (Or.inr (by norm_num))
    convert h.const_mul (-(2 / 3 : ℝ)) using 1
    · funext y; simp only [id]
    · rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num]
      simp only [id]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_const.sub continuous_id).sqrt.intervalIntegrable _ _)]
  have h8 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  simp only [sub_self, sub_zero, h8]
  rw [Real.zero_rpow (by norm_num)]
  field_simp
  ring

end Papers.arxiv_2609_07802
