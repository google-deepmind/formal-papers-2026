/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.PSeries

/-!
# Landau's constant: `Σ_j (c_j² − 1/(π(j+1))) = 4 log 2 / π`

With `c_j = (1/2)_j / j!` (`halfCoeff`), the generating function of `c_j²` is the complete
elliptic integral `Σ_j c_j² x^j = (1/π) ∫_0^π (1 − x sin²θ)^{−1/2} dθ` (`0 ≤ x < 1`). Its
logarithmic singularity at `x = 1`, `∫_0^π (1 − x sin²θ)^{−1/2} dθ + log(1 − x) → 4 log 2`, is
obtained by comparison with `∫_0^π sin θ (cos²θ + 1 − x)^{−1/2} dθ = 2 arsinh((1 − x)^{−1/2})`
and dominated convergence. Abel's limit theorem then evaluates the convergent series
`Σ_j (c_j² − 1/(π(j+1)))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology MeasureTheory intervalIntegral

/-! ### The binomial series for `(1 − y)^{−1/2}` -/

theorem ascPochhammer_half_div (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ) = halfCoeff n := by
  induction n with
  | zero => simp [halfCoeff_zero]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, halfCoeff_succ, ← ih]
    push_cast
    field_simp
    ring

theorem ringChoose_half_eq (n : ℕ) : Ring.choose ((1 / 2 : ℝ) + n - 1) n = halfCoeff n := by
  rw [← Ring.multichoose_eq, ← ascPochhammer_half_div]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rw [← h]
  field_simp

/-- `Σ_n c_n yⁿ = (1 − y)^{−1/2}` for `|y| < 1`. -/
theorem hasSum_halfCoeff_mul_pow {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n ↦ halfCoeff n * y ^ n) (Real.sqrt (1 - y))⁻¹ := by
  have hmem : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((1 : ℝ) / 2)).hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  have hy1 : 0 ≤ 1 - y := by linarith [le_abs_self y]
  rw [← Real.sqrt_eq_rpow] at h
  convert h using 1
  · funext n
    rw [← ringChoose_half_eq, one_div]
  · rw [one_div]

/-! ### The elliptic generating function of `c_n²` -/

/-- `𝒦(x) := ∫_0^π (1 − x sin²θ)^{−1/2} dθ` (twice the complete elliptic integral `K(√x)`). -/
def ellK (x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, (Real.sqrt (1 - x * sin θ ^ 2))⁻¹

theorem ellK_def (x : ℝ) :
    ellK x = ∫ θ in (0 : ℝ)..π, (Real.sqrt (1 - x * sin θ ^ 2))⁻¹ := (rfl)

theorem prod_eq_halfCoeff (n : ℕ) :
    ∏ i ∈ range n, (2 * (i : ℝ) + 1) / (2 * i + 2) = halfCoeff n := by
  induction n with
  | zero => simp [halfCoeff_zero]
  | succ n ih => rw [prod_range_succ, ih, halfCoeff_succ]

theorem integral_sin_pow_two_mul (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, sin θ ^ (2 * n) = π * halfCoeff n := by
  rw [integral_sin_pow_even, prod_eq_halfCoeff]

/-- `Σ_n c_n² xⁿ = 𝒦(x)/π` for `0 ≤ x < 1`. -/
theorem hasSum_halfCoeff_sq_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n ↦ halfCoeff n ^ 2 * x ^ n) (ellK x / π) := by
  have hxa : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hsx := (hasSum_halfCoeff_mul_pow hxa).summable
  have hmain : HasSum (fun n ↦ ∫ θ in (0 : ℝ)..π, halfCoeff n * (x * sin θ ^ 2) ^ n)
      (ellK x) := by
    rw [ellK_def]
    refine hasSum_integral_of_dominated_convergence (fun n _ ↦ halfCoeff n * x ^ n)
      (fun n ↦ (Continuous.aestronglyMeasurable (by fun_prop))) ?_ ?_ ?_ ?_
    · intro n
      refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := halfCoeff_pos n; positivity)]
      have h1 : (x * sin θ ^ 2) ^ n ≤ x ^ n :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_right hx0 (by rw [sin_sq]; linarith [sq_nonneg (cos θ)])) n
      exact mul_le_mul_of_nonneg_left h1 (halfCoeff_pos n).le
    · exact Filter.Eventually.of_forall fun θ _ ↦ hsx
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      have hy : |x * sin θ ^ 2| < 1 := by
        rw [abs_of_nonneg (by positivity)]
        calc x * sin θ ^ 2 ≤ x * 1 :=
              mul_le_mul_of_nonneg_left (by rw [sin_sq]; linarith [sq_nonneg (cos θ)]) hx0
          _ < 1 := by linarith
      exact hasSum_halfCoeff_mul_pow hy
  have hterm : ∀ n, ∫ θ in (0 : ℝ)..π, halfCoeff n * (x * sin θ ^ 2) ^ n =
      π * (halfCoeff n ^ 2 * x ^ n) := by
    intro n
    simp_rw [mul_pow, ← pow_mul]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_pow_two_mul]
    ring
  simp_rw [hterm] at hmain
  have := hmain.div_const π
  simpa [mul_div_cancel_left₀ _ Real.pi_ne_zero] using this

/-! ### The logarithmic singularity of `𝒦` at `x = 1` -/

/-- `∫_0^π sin θ (cos²θ + s)^{−1/2} dθ = 2 arsinh(s^{−1/2})` for `s > 0`. -/
theorem integral_sin_mul_inv_sqrt {s : ℝ} (hs : 0 < s) :
    ∫ θ in (0 : ℝ)..π, sin θ * (Real.sqrt (cos θ ^ 2 + s))⁻¹ = 2 * arsinh (Real.sqrt s)⁻¹ := by
  have hss := Real.sqrt_pos.mpr hs
  have hderiv : ∀ θ, HasDerivAt (fun θ ↦ -arsinh (cos θ / Real.sqrt s))
      (sin θ * (Real.sqrt (cos θ ^ 2 + s))⁻¹) θ := by
    intro θ
    have h1 := ((Real.hasDerivAt_cos θ).div_const (Real.sqrt s)).arsinh.neg
    convert h1 using 1
    have key : Real.sqrt (1 + (cos θ / Real.sqrt s) ^ 2) * Real.sqrt s =
        Real.sqrt (cos θ ^ 2 + s) := by
      rw [← Real.sqrt_mul (by positivity), add_mul, div_pow, Real.sq_sqrt hs.le,
        div_mul_cancel₀ _ hs.ne', one_mul, add_comm]
    rw [← key, smul_eq_mul]
    have : 0 < Real.sqrt (1 + (cos θ / Real.sqrt s) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  have hcont : Continuous fun θ ↦ sin θ * (Real.sqrt (cos θ ^ 2 + s))⁻¹ :=
    continuous_sin.mul ((Real.continuous_sqrt.comp (by fun_prop)).inv₀
      fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  rw [integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ) (hcont.intervalIntegrable _ _)]
  simp only [Real.cos_pi, Real.cos_zero, neg_div, Real.arsinh_neg, one_div]
  ring

theorem arsinh_inv_sqrt {s : ℝ} (hs : 0 < s) :
    2 * arsinh (Real.sqrt s)⁻¹ = 2 * Real.log (1 + Real.sqrt (1 + s)) - Real.log s := by
  have hss := Real.sqrt_pos.mpr hs
  have h1 : (Real.sqrt s)⁻¹ + Real.sqrt (1 + (Real.sqrt s)⁻¹ ^ 2) =
      (1 + Real.sqrt (1 + s)) / Real.sqrt s := by
    have : Real.sqrt (1 + (Real.sqrt s)⁻¹ ^ 2) = Real.sqrt (1 + s) / Real.sqrt s := by
      rw [inv_pow, Real.sq_sqrt hs.le, ← Real.sqrt_div' _ hs.le]
      congr 1
      field_simp
      ring
    rw [this]
    field_simp
  have h2 : Real.log s = 2 * Real.log (Real.sqrt s) := by
    rw [show (2 : ℝ) * Real.log (Real.sqrt s) = Real.log (Real.sqrt s ^ 2) by
      rw [Real.log_pow]; norm_num, Real.sq_sqrt hs.le]
  rw [Real.arsinh, h1, Real.log_div (by positivity) hss.ne', h2]
  ring

/-- The pointwise bound `0 ≤ (c² + s t²)^{−1/2} − t (c² + s)^{−1/2} ≤ 2`. -/
theorem ellDiff_bound {s c t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (hct : c ^ 2 + t ^ 2 = 1) :
    0 ≤ (Real.sqrt (c ^ 2 + s * t ^ 2))⁻¹ - t * (Real.sqrt (c ^ 2 + s))⁻¹ ∧
      (Real.sqrt (c ^ 2 + s * t ^ 2))⁻¹ - t * (Real.sqrt (c ^ 2 + s))⁻¹ ≤ 2 := by
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg c]
  have hA : 0 < c ^ 2 + s * t ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg t]
  have hB : 0 < c ^ 2 + s := by positivity
  set a := Real.sqrt (c ^ 2 + s * t ^ 2) with ha_def
  set b := Real.sqrt (c ^ 2 + s) with hb_def
  have ha : 0 < a := Real.sqrt_pos.mpr hA
  have hb : 0 < b := Real.sqrt_pos.mpr hB
  have ha2 : a ^ 2 = c ^ 2 + s * t ^ 2 := Real.sq_sqrt hA.le
  have hb2 : b ^ 2 = c ^ 2 + s := Real.sq_sqrt hB.le
  have hab : a ≤ b := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])
  -- `b − a ≤ a b`
  have hkey : b - a ≤ a * b := by
    have hBA : b ^ 2 - a ^ 2 = s * c ^ 2 := by rw [ha2, hb2]; nlinarith
    have hprod : s * c ^ 2 ≤ (a * b) ^ 2 := by
      rw [mul_pow, ha2, hb2]
      nlinarith [sq_nonneg c, sq_nonneg t, mul_nonneg hs0.le (sq_nonneg t)]
    have h1 : (b - a) ^ 2 ≤ b ^ 2 - a ^ 2 := by nlinarith
    nlinarith [mul_pos ha hb]
  -- `1 − t ≤ b`
  have hkey2 : 1 - t ≤ b := by
    have : (1 - t) ^ 2 ≤ b ^ 2 := by rw [hb2]; nlinarith
    nlinarith
  constructor
  · rw [sub_nonneg]
    calc t * b⁻¹ ≤ 1 * b⁻¹ := mul_le_mul_of_nonneg_right ht1 (inv_pos.mpr hb).le
      _ = b⁻¹ := one_mul _
      _ ≤ a⁻¹ := inv_anti₀ ha hab
  · have e1 : a⁻¹ - b⁻¹ ≤ 1 := by
      rw [inv_sub_inv ha.ne' hb.ne', div_le_one (mul_pos ha hb)]
      linarith
    have e2 : (1 - t) * b⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hb]
      exact hkey2
    nlinarith

/-- `∫_0^π |cos θ| / (1 + sin θ) dθ = 2 log 2`. -/
theorem integral_abs_cos_div : ∫ θ in (0 : ℝ)..π, |cos θ| / (1 + sin θ) = 2 * Real.log 2 := by
  have hs : ∀ θ ∈ Set.Icc (0 : ℝ) π, 0 < 1 + sin θ := fun θ ⟨h0, hπ⟩ ↦ by
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ]
  have hcont : ContinuousOn (fun θ ↦ |cos θ| / (1 + sin θ)) (Set.Icc 0 π) :=
    (continuous_abs.comp continuous_cos).continuousOn.div (by fun_prop)
      fun θ hθ ↦ (hs θ hθ).ne'
  have hpi2 : (0 : ℝ) ≤ π / 2 := by positivity
  have hpi2' : π / 2 ≤ π := by linarith [Real.pi_pos]
  have hII : ∀ a b, Set.uIcc a b ⊆ Set.Icc 0 π → IntervalIntegrable
      (fun θ ↦ |cos θ| / (1 + sin θ)) volume a b :=
    fun a b h ↦ (hcont.mono h).intervalIntegrable
  rw [← integral_add_adjacent_intervals (b := π / 2)
    (hII 0 (π / 2) (by rw [Set.uIcc_of_le hpi2]; exact Set.Icc_subset_Icc le_rfl hpi2'))
    (hII (π / 2) π (by rw [Set.uIcc_of_le hpi2']; exact Set.Icc_subset_Icc hpi2 le_rfl))]
  have h1 : ∫ θ in (0 : ℝ)..π / 2, |cos θ| / (1 + sin θ) = Real.log 2 := by
    have hderiv : ∀ θ ∈ Set.uIcc 0 (π / 2), HasDerivAt (fun θ ↦ Real.log (1 + sin θ))
        (|cos θ| / (1 + sin θ)) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hpi2] at hθ
      have hθ' : θ ∈ Set.Icc 0 π := Set.Icc_subset_Icc le_rfl hpi2' hθ
      obtain ⟨hθ0, hθ1⟩ := hθ
      have hc : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
      rw [abs_of_nonneg hc]
      exact ((hasDerivAt_sin θ).const_add 1).log (hs θ hθ').ne'
    rw [integral_eq_sub_of_hasDerivAt hderiv (hII 0 (π / 2) (by
      rw [Set.uIcc_of_le hpi2]; exact Set.Icc_subset_Icc le_rfl hpi2'))]
    simp only [Real.sin_pi_div_two, Real.sin_zero, add_zero, Real.log_one, sub_zero]
    norm_num
  have h2 : ∫ θ in π / 2..π, |cos θ| / (1 + sin θ) = Real.log 2 := by
    have hderiv : ∀ θ ∈ Set.uIcc (π / 2) π, HasDerivAt (fun θ ↦ -Real.log (1 + sin θ))
        (|cos θ| / (1 + sin θ)) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hpi2'] at hθ
      have hθ' : θ ∈ Set.Icc 0 π := Set.Icc_subset_Icc hpi2 le_rfl hθ
      obtain ⟨hθ0, hθ1⟩ := hθ
      have hc : cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ0 (by linarith)
      rw [abs_of_nonpos hc]
      convert (((hasDerivAt_sin θ).const_add 1).log (hs θ hθ').ne').neg using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt hderiv (hII (π / 2) π (by
      rw [Set.uIcc_of_le hpi2']; exact Set.Icc_subset_Icc hpi2 le_rfl))]
    simp only [Real.sin_pi_div_two, Real.sin_pi, add_zero, Real.log_one, neg_zero]
    norm_num
  rw [h1, h2]
  ring

/-- The comparison defect `(1 − x sin²θ)^{−1/2} − sin θ (cos²θ + 1 − x)^{−1/2}`. -/
def ellDiff (x θ : ℝ) : ℝ :=
  (Real.sqrt (1 - x * sin θ ^ 2))⁻¹ - sin θ * (Real.sqrt (cos θ ^ 2 + (1 - x)))⁻¹

theorem continuous_inv_sqrt_one_sub {x : ℝ} (hx : x < 1) :
    Continuous fun θ ↦ (Real.sqrt (1 - x * sin θ ^ 2))⁻¹ := by
  have h1 : ∀ θ, Real.sqrt (1 - x * sin θ ^ 2) ≠ 0 := fun θ ↦ by
    refine (Real.sqrt_pos.mpr ?_).ne'
    rcases le_or_gt x 0 with h | h
    · nlinarith [sq_nonneg (sin θ)]
    · nlinarith [sin_sq_le_one θ]
  exact (Real.continuous_sqrt.comp (by fun_prop)).inv₀ h1

theorem continuous_ellDiff {x : ℝ} (hx : x < 1) : Continuous (ellDiff x) := by
  have h2 : ∀ θ, Real.sqrt (cos θ ^ 2 + (1 - x)) ≠ 0 := fun θ ↦
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (cos θ)])).ne'
  exact (continuous_inv_sqrt_one_sub hx).sub
    (continuous_sin.mul ((Real.continuous_sqrt.comp (by fun_prop)).inv₀ h2))

theorem cos_ne_zero_of_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) (hne : θ ≠ π / 2) : cos θ ≠ 0 := by
  intro hc
  apply hne
  refine Real.injOn_cos ⟨h0, h1⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  rw [hc, Real.cos_pi_div_two]

/-- For `0 < x < 1`, `𝒦(x) + log(1 − x)` splits as the integral of the comparison defect
plus `2 log(1 + √(2 − x))`. -/
private lemma ellK_add_log_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ellK x + Real.log (1 - x) =
      (∫ θ in (0 : ℝ)..π, ellDiff x θ) + 2 * Real.log (1 + Real.sqrt (1 + (1 - x))) := by
  obtain ⟨-, hx1⟩ := hx
  have hs : 0 < 1 - x := by linarith
  have hc2 : Continuous fun θ ↦ sin θ * (Real.sqrt (cos θ ^ 2 + (1 - x)))⁻¹ :=
    continuous_sin.mul ((Real.continuous_sqrt.comp (by fun_prop)).inv₀
      fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hc1 := continuous_inv_sqrt_one_sub hx1
  have : ∫ θ in (0 : ℝ)..π, ellDiff x θ = ellK x - 2 * arsinh (Real.sqrt (1 - x))⁻¹ := by
    rw [ellK_def, ← integral_sin_mul_inv_sqrt hs,
      ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    rfl
  rw [this, arsinh_inv_sqrt hs]
  ring

/-- Pointwise limit of the comparison defect: for `θ ∈ (0, π]`, `θ ≠ π/2`,
`ellDiff x θ → |cos θ| / (1 + sin θ)` as `x → 1⁻`. -/
private lemma tendsto_ellDiff_one {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 π) (hθne : θ ≠ π / 2) :
    Tendsto (fun x ↦ ellDiff x θ) (𝓝[<] 1) (𝓝 (|cos θ| / (1 + sin θ))) := by
  obtain ⟨hθ0, hθπ⟩ := hθ
  have hcos := cos_ne_zero_of_mem hθ0.le hθπ hθne
  have ht0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le hθπ
  have hc2 : 0 < cos θ ^ 2 := by positivity
  have e1 : Real.sqrt (1 - 1 * sin θ ^ 2) ≠ 0 := by
    rw [one_mul, ← cos_sq']; exact (Real.sqrt_pos.mpr hc2).ne'
  have e2 : Real.sqrt (cos θ ^ 2 + (1 - 1)) ≠ 0 := by
    rw [sub_self, add_zero]; exact (Real.sqrt_pos.mpr hc2).ne'
  have hcont : ContinuousAt (fun x ↦ ellDiff x θ) 1 := by
    unfold ellDiff
    exact (ContinuousAt.inv₀ (f := fun x : ℝ ↦ Real.sqrt (1 - x * sin θ ^ 2))
      (by fun_prop) e1).sub (continuousAt_const.mul
        (ContinuousAt.inv₀ (f := fun x : ℝ ↦ Real.sqrt (cos θ ^ 2 + (1 - x))) (by fun_prop) e2))
  convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
  unfold ellDiff
  rw [one_mul, ← cos_sq', sub_self, add_zero, Real.sqrt_sq_eq_abs]
  have habs : 0 < |cos θ| := abs_pos.mpr hcos
  have h1s : 0 < 1 + sin θ := by linarith
  field_simp
  nlinarith [sq_abs (cos θ), sin_sq_add_cos_sq θ]

/-- Dominated convergence for the comparison defect:
`∫_0^π ellDiff x θ dθ → 2 log 2` as `x → 1⁻`. -/
private lemma tendsto_integral_ellDiff :
    Tendsto (fun x ↦ ∫ θ in (0 : ℝ)..π, ellDiff x θ) (𝓝[<] 1) (𝓝 (2 * Real.log 2)) := by
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  rw [← integral_abs_cos_div]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hev] with x hx
    obtain ⟨-, hx1⟩ := hx
    exact (continuous_ellDiff hx1).aestronglyMeasurable
  · filter_upwards [hev] with x hx
    obtain ⟨hx0, hx1⟩ := hx
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    obtain ⟨hθ0, hθπ⟩ := hθ
    have ht0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le hθπ
    obtain ⟨h0, h2⟩ := ellDiff_bound (s := 1 - x) (c := cos θ) (t := sin θ)
      (by linarith) (by linarith) ht0 (by rw [add_comm]; exact sin_sq_add_cos_sq θ)
    have heq : 1 - x * sin θ ^ 2 = cos θ ^ 2 + (1 - x) * sin θ ^ 2 := by
      nlinarith [sin_sq_add_cos_sq θ]
    rw [Real.norm_eq_abs, ellDiff, heq, abs_of_nonneg h0]
    exact h2
  · filter_upwards [MeasureTheory.Measure.ae_ne volume (π / 2)] with θ hθne hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    exact tendsto_ellDiff_one hθ hθne

/-- **The logarithmic singularity**: `𝒦(x) + log(1 − x) → 4 log 2` as `x → 1⁻`. -/
theorem tendsto_ellK_add_log :
    Tendsto (fun x ↦ ellK x + Real.log (1 - x)) (𝓝[<] 1) (𝓝 (4 * Real.log 2)) := by
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hlim2 : Tendsto (fun x ↦ 2 * Real.log (1 + Real.sqrt (1 + (1 - x)))) (𝓝[<] 1)
      (𝓝 (2 * Real.log 2)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 2 * Real.log (1 + Real.sqrt (1 + (1 - x)))) 1 :=
      continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity))
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
    norm_num
  rw [show 4 * Real.log 2 = 2 * Real.log 2 + 2 * Real.log 2 by ring]
  exact (tendsto_integral_ellDiff.add hlim2).congr'
    (by filter_upwards [hev] with x hx; exact (ellK_add_log_eq hx).symm)

/-! ### Abel's theorem and Landau's constant -/

/-- Wallis bounds: `1/(π(j + 1/2)) ≤ c_j²`. -/
theorem halfCoeff_sq_ge (j : ℕ) : 1 / (π * ((j : ℝ) + 1 / 2)) ≤ halfCoeff j ^ 2 := by
  have hW := W_mul_halfCoeff j
  have hle := Real.Wallis.W_le j
  have hWpos := Real.Wallis.W_pos j
  have hpi := Real.pi_pos
  rw [div_le_iff₀ (by positivity)]
  have h1 : halfCoeff j ^ 2 * (2 * (j : ℝ) + 1) = (Real.Wallis.W j)⁻¹ :=
    (eq_inv_of_mul_eq_one_right hW)
  have h2 : 2 / π ≤ (Real.Wallis.W j)⁻¹ := by
    rw [div_le_iff₀ hpi]
    calc 2 = (Real.Wallis.W j)⁻¹ * (2 * Real.Wallis.W j) := by field_simp
      _ ≤ (Real.Wallis.W j)⁻¹ * π := by
          gcongr
          linarith
  rw [← h1] at h2
  rw [div_le_iff₀ hpi] at h2
  nlinarith

/-- The Landau terms `f_j := c_j² − 1/(π(j+1))`. -/
theorem landauTerm_bounds (j : ℕ) :
    0 ≤ halfCoeff j ^ 2 - 1 / (π * ((j : ℝ) + 1)) ∧
      halfCoeff j ^ 2 - 1 / (π * ((j : ℝ) + 1)) ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  constructor
  · have h := halfCoeff_sq_ge j
    have : 1 / (π * ((j : ℝ) + 1)) ≤ 1 / (π * ((j : ℝ) + 1 / 2)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [halfCoeff_zero, Nat.cast_zero, zero_add, one_pow, mul_one, one_div]
      have : 0 < π⁻¹ := inv_pos.mpr hpi
      linarith
    · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hlt := pi_mul_halfCoeff_sq_lt j hj
      have hc : halfCoeff j ^ 2 ≤ 1 / (π * j) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have : 1 / (π * j) - 1 / (π * ((j : ℝ) + 1)) ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
        have e : 1 / (π * j) - 1 / (π * ((j : ℝ) + 1)) = 1 / (π * j * ((j : ℝ) + 1)) := by
          field_simp
          ring
        rw [e]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (j : ℝ) + 1 ≤ π * j := by nlinarith
        nlinarith
      linarith

theorem summable_landauTerm :
    Summable fun j : ℕ ↦ halfCoeff j ^ 2 - 1 / (π * ((j : ℝ) + 1)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ (landauTerm_bounds j).left)
    (fun j ↦ (landauTerm_bounds j).right) ?_
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  simpa using this

/-- **Landau's constant**: `Σ_j (c_j² − 1/(π(j+1))) = 4 log 2 / π`. -/
theorem hasSum_landau :
    HasSum (fun j : ℕ ↦ halfCoeff j ^ 2 - 1 / (π * ((j : ℝ) + 1))) (4 * Real.log 2 / π) := by
  set f : ℕ → ℝ := fun j ↦ halfCoeff j ^ 2 - 1 / (π * ((j : ℝ) + 1)) with hf
  have hsum := summable_landauTerm
  have hAbel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hsum.hasSum.tendsto_sum_nat
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hval : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∑' n, f n * x ^ n =
      (ellK x + Real.log (1 - x)) / π + (1 - x) * Real.log (1 - x) / (π * x) := by
    rintro x ⟨hx0, hx1⟩
    have hxa : |x| < 1 := by rw [abs_of_pos hx0]; exact hx1
    have h1 := hasSum_halfCoeff_sq_mul_pow hx0.le hx1
    have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one hxa).div_const (π * x)
    have h3 : HasSum (fun n : ℕ ↦ 1 / (π * ((n : ℝ) + 1)) * x ^ n)
        (-Real.log (1 - x) / (π * x)) := by
      convert h2 using 2 with n
      rw [pow_succ]
      field_simp
    have := (h1.sub h3).tsum_eq
    simp only [← sub_mul] at this
    rw [hf]
    simp only
    rw [this]
    field_simp
    ring
  have hlim : Tendsto (fun x ↦ (ellK x + Real.log (1 - x)) / π +
      (1 - x) * Real.log (1 - x) / (π * x)) (𝓝[<] 1) (𝓝 (4 * Real.log 2 / π)) := by
    have hA := tendsto_ellK_add_log.div_const π
    have hB : Tendsto (fun x : ℝ ↦ (1 - x) * Real.log (1 - x) / (π * x)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x) / (π * x)) 1 :=
        ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousAt).div
          (by fun_prop) (by simp [Real.pi_ne_zero])
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using this
    simpa using hA.add hB
  have hlim' := hlim.congr' (by filter_upwards [hev] with x hx; exact (hval x hx).symm)
  have heq := tendsto_nhds_unique hAbel hlim'
  rw [← heq]
  exact hsum.hasSum

end Papers.arxiv_2609_07802
