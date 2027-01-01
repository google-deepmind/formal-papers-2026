module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.HardcoreVariational
public import Papers.arxiv_2610_40510.PottsColoringVariational

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variational Conditions, Unconditional Threshold Bounds, and Regime Characterizations

Umbrella module re-exporting `HardcoreVariational` (Lemma 4.17, hardcore) and
`PottsColoringVariational` (Lemma 4.17, Potts; Lemma 4.27, proper `q`-colorings), together with
unconditional threshold bounds (`0 < α_RSB(d) < 1/2`, `0 ≤ β_RSB(d, q) < 1`,
`(√(d - 1) - 1) / (√(d - 1) + 1) ≤ β_RSB(d, 2)`, `3 ≤ d_RSB(q) < ∞`), sub-threshold and
super-threshold regime characterizations, and the Section 4.5 large-`d`/large-`q` upper bounds from
Chen–Wang–Zhang (arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Elementary analytic and variance-entropy helpers -/

section AnalyticHelpers

private lemma one_sub_mul_le_pow_local {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * y ≤ (1 - y) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_mul_le_pow_local hy0 hy1 m
    have hstep : 1 - ((m + 1 : ℕ) : ℝ) * y ≤ (1 - (m : ℝ) * y) * (1 - y) := by
      push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg y)]
    calc 1 - ((m + 1 : ℕ) : ℝ) * y
        ≤ (1 - (m : ℝ) * y) * (1 - y) := hstep
      _ ≤ (1 - y) ^ m * (1 - y) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - y) ^ (m + 1) := (pow_succ (1 - y) m).symm

private lemma one_add_pow_le_two {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / (4 * (n : ℝ))) : (1 + x) ^ n ≤ 2 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hx14 : x ≤ 1 / 4 := hx.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hnx : (n : ℝ) * x ≤ 1 / 4 := by
    calc (n : ℝ) * x ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_left hx (by linarith)
      _ = 1 / 4 := by field_simp [show (n : ℝ) ≠ 0 by linarith]
  have hbern : 3 / 4 ≤ (1 - x) ^ n := by
    linarith [one_sub_mul_le_pow_local hx0 (by linarith) n]
  have hprod : (1 + x) ^ n * (1 - x) ^ n ≤ 1 := by
    rw [← mul_pow]
    have hsq : (1 + x) * (1 - x) = 1 - x ^ 2 := by ring
    rw [hsq]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h34 : (1 + x) ^ n * (3 / 4) ≤ (1 + x) ^ n * (1 - x) ^ n :=
    mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) n)
  linarith

private lemma mul_log_ge_neg_two_sqrt {u : ℝ} (hu : 0 < u) :
    -2 * Real.sqrt u ≤ u * Real.log u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hs)
  have hlog : Real.log u = -2 * Real.log (1 / Real.sqrt u) := by
    have hsq : (1 / Real.sqrt u) ^ 2 = 1 / u := by
      rw [div_pow, one_pow, Real.sq_sqrt hu.le]
    have h2 : 2 * Real.log (1 / Real.sqrt u) = Real.log (1 / u) := by
      rw [← hsq, Real.log_pow]; norm_num
    have h3 : Real.log (1 / u) = -Real.log u := by rw [one_div, Real.log_inv]
    linarith
  have hmul : u * Real.log (1 / Real.sqrt u) ≤ Real.sqrt u := by
    calc u * Real.log (1 / Real.sqrt u)
        ≤ u * (1 / Real.sqrt u - 1) := mul_le_mul_of_nonneg_left h1 hu.le
      _ ≤ u * (1 / Real.sqrt u) := by nlinarith
      _ = Real.sqrt u := by
          rw [mul_one_div, div_eq_iff hs.ne', Real.mul_self_sqrt hu.le]
  rw [hlog]; linarith

private lemma sym_xlogx_ge_sq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    θ ^ 2 ≤ (1 + θ) * Real.log (1 + θ) + (1 - θ) * Real.log (1 - θ) := by
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2
  let g' : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  let g'' : ℝ → ℝ := fun t => 1 / (1 + t) + 1 / (1 - t) - 2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) θ, HasDerivAt g (g' t) t := fun t ht => by
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have h1 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x)) (Real.log (1 + t) + 1) t := by
      convert ha.fun_mul (ha.log ht1.ne') using 1; field_simp [ht1.ne']
    have h2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - t) + 1)) t := by
      convert hb.fun_mul (hb.log ht2.ne') using 1; field_simp [ht2.ne']; ring
    convert (h1.fun_add h2).fun_sub (by simpa using hasDerivAt_pow 2 t) using 1
    dsimp only [g']; ring
  have hg'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) θ, HasDerivAt g' (g'' t) t := fun t ht => by
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add 1).log ht1.ne'
    have h2 : HasDerivAt (fun x => Real.log (1 - x)) (-(1 / (1 - t))) t := by
      convert (by simpa using (hasDerivAt_id' t).const_sub 1 :
        HasDerivAt (fun x : ℝ => 1 - x) (-1) t).log ht2.ne' using 1; ring
    convert (h1.fun_sub h2).fun_sub (by simpa using (hasDerivAt_id' t).const_mul 2) using 1
    dsimp only [g'']; ring
  have hg'_nn : ∀ t ∈ Set.Icc (0 : ℝ) θ, 0 ≤ g' t := fun t ht => by
    have hmono : MonotoneOn g' (Set.Icc 0 θ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
      (fun x hx => (hg'_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => by
        have hx' := interior_subset hx
        have h1 : 0 < 1 + x := by linarith [hx'.1]
        have h2 : 0 < 1 - x := by linarith [hx'.2]
        rw [(hg'_deriv x hx').deriv,
          show g'' x = 2 * x ^ 2 / ((1 + x) * (1 - x)) by dsimp only [g'']; field_simp; ring]
        positivity
    simpa [g'] using hmono ⟨le_rfl, hθ0⟩ ht ht.1
  have hmono_g : MonotoneOn g (Set.Icc 0 θ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
    (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => by rw [(hg_deriv x (interior_subset hx)).deriv]; exact hg'_nn x (interior_subset hx)
  have hge : 0 ≤ g θ := by simpa [g] using hmono_g ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0
  dsimp only [g] at hge; linarith

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (C : ℝ) (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

private lemma prod_le_pow_of_bounds {d : ℕ} {f : Fin d → ℝ} {C : ℝ}
    (h0 : ∀ i, 0 ≤ f i) (hC : ∀ i, f i ≤ C) : ∏ i : Fin d, f i ≤ C ^ d :=
  (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ => C)
    (fun i _ => h0 i) (fun i _ => hC i)).trans_eq (by simp)

private lemma integrable_pi_prod_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {d : ℕ} {f : α → ℝ} (C : ℝ) (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun x : Fin d → α => ∏ i : Fin d, f (x i)) (Measure.pi fun _ : Fin d => μ) :=
  integrable_of_abs_le (C ^ d)
    (Finset.measurable_prod Finset.univ fun i _ => hm.comp (measurable_pi_apply i))
    fun x => by
      rw [Finset.abs_prod]
      exact prod_le_pow_of_bounds (fun _ => abs_nonneg _) (fun i => hb (x i))

private lemma integral_mul_log_le_sq_sub_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {V : α → ℝ} {C : ℝ}
    (hC : 1 ≤ C) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) (hVC : ∀ x, V x ≤ C)
    (hV1 : ∫ x, V x ∂μ = 1) :
    ∫ x, V x * Real.log (V x) ∂μ ≤ ∫ x, (V x) ^ 2 ∂μ - 1 := by
  have hV_int : Integrable V μ :=
    integrable_of_abs_le C hVm fun x => by rw [abs_of_nonneg (hV0 x)]; exact hVC x
  have hV2_int : Integrable (fun x => (V x) ^ 2) μ :=
    integrable_of_abs_le (C ^ 2) (hVm.pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hV0 x) (hVC x) 2
  have hVlog_int : Integrable (fun x => V x * Real.log (V x)) μ :=
    integrable_of_abs_le (C ^ 2) (hVm.mul (Real.measurable_log.comp hVm)) fun x => abs_le.mpr ⟨by
      rcases le_or_gt (V x) 1 with hv1 | hv1
      · have := xlogx_sub_ge_quarter_sq (hV0 x) (by linarith)
        nlinarith [hV0 x, hC, sq_nonneg (V x - 1)]
      · have : 0 ≤ V x * Real.log (V x) := mul_nonneg (hV0 x) (Real.log_nonneg hv1.le)
        nlinarith [sq_nonneg C],
      by have := xlogx_sub_le_sq (hV0 x); nlinarith [hV0 x, hVC x, hC]⟩
  have hsub : Integrable (fun x => (V x) ^ 2 - V x) μ := hV2_int.sub hV_int
  have hm := integral_mono hVlog_int hsub fun x => by linarith [xlogx_sub_le_sq (hV0 x)]
  rwa [integral_sub hV2_int hV_int, hV1] at hm

private lemma quarter_sq_le_integral_mul_log {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {E : α → ℝ}
    (hEm : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (hE2 : ∀ x, E x ≤ 2)
    (hE1 : ∫ x, (E x - 1) ∂μ = 0) :
    (1 / 4 : ℝ) * ∫ x, (E x - 1) ^ 2 ∂μ ≤ ∫ x, E x * Real.log (E x) ∂μ := by
  have hEsub_int : Integrable (fun x => E x - 1) μ :=
    integrable_of_abs_le 1 (hEm.sub measurable_const) fun x =>
      abs_le.mpr ⟨by linarith [hE0 x], by linarith [hE2 x]⟩
  have hEsub2_int : Integrable (fun x => (E x - 1) ^ 2) μ :=
    integrable_of_abs_le 1 ((hEm.sub measurable_const).pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hE0 x, hE2 x]
  have hElog_int : Integrable (fun x => E x * Real.log (E x)) μ :=
    integrable_of_abs_le 2 (hEm.mul (Real.measurable_log.comp hEm)) fun x => abs_le.mpr
      ⟨by have := xlogx_sub_ge_quarter_sq (hE0 x) (hE2 x); nlinarith [sq_nonneg (E x - 1), hE0 x],
       by have := xlogx_sub_le_sq (hE0 x); nlinarith [hE0 x, hE2 x]⟩
  have hL1 : Integrable (fun x => (1 / 4 : ℝ) * (E x - 1) ^ 2) μ := hEsub2_int.const_mul _
  have hL : Integrable (fun x => (1 / 4 : ℝ) * (E x - 1) ^ 2 + (E x - 1)) μ := hL1.add hEsub_int
  have hm := integral_mono hL hElog_int fun x => by
    linarith [xlogx_sub_ge_quarter_sq (hE0 x) (hE2 x)]
  rwa [integral_add hL1 hEsub_int, integral_const_mul, hE1, add_zero] at hm

end AnalyticHelpers

/-! ### 2. Hardcore unconditional threshold bounds and regime characterizations -/

section HardcoreThresholds

private lemma hardcore_small_quad_bound {d : ℕ} (hd : 2 ≤ d) {α θ v : ℝ}
    (hθ0 : 0 < θ) (hθ_le : θ ≤ 1 / (4 * (d : ℝ)))
    (h1α_eq : 1 - α = 1 / (1 + θ)) (hαθ : (1 - α) * θ = α)
    (hv0 : 0 ≤ v) (hv_le : v ≤ θ) :
    (1 - α) ^ 2 * (1 + θ ^ 2 * v) ^ d + 2 * α * (1 - α) * (1 - θ * v) ^ d +
      α ^ 2 * (1 + v) ^ d - 1 ≤ (1 / 16 : ℝ) * v ^ 2 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hθ1 : θ < 1 := hθ_le.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have hα_lt1 : α < 1 := by linarith [show (0 : ℝ) < 1 / (1 + θ) by positivity]
  have hlin0 : (1 - α) ^ 2 * (1 + (d : ℝ) * (θ ^ 2 * v)) +
      2 * α * (1 - α) * (1 + (d : ℝ) * (-(θ * v))) + α ^ 2 * (1 + (d : ℝ) * v) = 1 := by
    have h0 : (1 - α) ^ 2 * θ ^ 2 - 2 * α * (1 - α) * θ + α ^ 2 = 0 := by
      calc (1 - α) ^ 2 * θ ^ 2 - 2 * α * (1 - α) * θ + α ^ 2
          = ((1 - α) * θ - α) ^ 2 := by ring
        _ = 0 := by rw [hαθ, sub_self, zero_pow two_ne_zero]
    linear_combination (d : ℝ) * v * h0
  have hrem1 := (le_abs_self _).trans (abs_one_add_pow_sub_le hd (x := θ ^ 2 * v) (B := θ) (by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg θ]))
  have hrem2 := (le_abs_self _).trans (abs_one_add_pow_sub_le hd (x := -(θ * v)) (B := θ) (by
    rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith))
  have hrem3 := (le_abs_self _).trans (abs_one_add_pow_sub_le hd (x := v) (B := θ) (by
    rw [abs_of_nonneg hv0]; exact hv_le))
  have hdecomp : (1 - α) ^ 2 * (1 + θ ^ 2 * v) ^ d + 2 * α * (1 - α) * (1 - θ * v) ^ d +
      α ^ 2 * (1 + v) ^ d - 1 =
      (1 - α) ^ 2 * ((1 + θ ^ 2 * v) ^ d - 1 - (d : ℝ) * (θ ^ 2 * v)) +
      2 * α * (1 - α) * ((1 + -(θ * v)) ^ d - 1 - (d : ℝ) * (-(θ * v))) +
      α ^ 2 * ((1 + v) ^ d - 1 - (d : ℝ) * v) := by
    rw [show (1 : ℝ) + -(θ * v) = 1 - θ * v by ring]; linarith [hlin0]
  have hcomb : (1 - α) ^ 2 * (1 + θ ^ 2 * v) ^ d + 2 * α * (1 - α) * (1 - θ * v) ^ d +
      α ^ 2 * (1 + v) ^ d - 1 ≤
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + θ) ^ (d - 2) *
        ((1 - α) ^ 2 * θ ^ 4 + 2 * α * (1 - α) * θ ^ 2 + α ^ 2) * v ^ 2 := by
    rw [hdecomp]
    have h1 := mul_le_mul_of_nonneg_left hrem1 (sq_nonneg (1 - α))
    have h2 := mul_le_mul_of_nonneg_left hrem2 (by nlinarith : 0 ≤ 2 * α * (1 - α))
    have h3 := mul_le_mul_of_nonneg_left hrem3 (sq_nonneg α)
    linarith
  have hw_id : (1 - α) ^ 2 * θ ^ 4 + 2 * α * (1 - α) * θ ^ 2 + α ^ 2 = θ ^ 2 := by
    have h1 : (1 - α) * (1 + θ) = 1 := by rw [h1α_eq]; field_simp [show 1 + θ ≠ 0 by linarith]
    calc (1 - α) ^ 2 * θ ^ 4 + 2 * α * (1 - α) * θ ^ 2 + α ^ 2
        = (1 - α) ^ 2 * θ ^ 4 + 2 * ((1 - α) * θ) * (1 - α) * θ ^ 2 + ((1 - α) * θ) ^ 2 := by
          rw [hαθ]
      _ = ((1 - α) * (1 + θ)) ^ 2 * θ ^ 2 := by ring
      _ = θ ^ 2 := by rw [h1, one_pow, one_mul]
  have hpow2 : (1 + θ) ^ (d - 2) ≤ 2 :=
    (pow_le_pow_right₀ (by linarith) (Nat.sub_le d 2)).trans
      (one_add_pow_le_two (by omega) hθ0.le hθ_le)
  have hcoeff : ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + θ) ^ (d - 2) * θ ^ 2 ≤ 1 / 16 := by
    have hθsq : θ ^ 2 ≤ (1 / (4 * (d : ℝ))) ^ 2 := pow_le_pow_left₀ hθ0.le hθ_le 2
    have h1 : ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + θ) ^ (d - 2) ≤ (d : ℝ) ^ 2 := by
      have hd1 : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hpow2 hd1]
    calc ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + θ) ^ (d - 2) * θ ^ 2
        ≤ (d : ℝ) ^ 2 * (1 / (4 * (d : ℝ))) ^ 2 :=
          mul_le_mul h1 hθsq (sq_nonneg θ) (sq_nonneg (d : ℝ))
      _ = 1 / 16 := by field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
  rw [hw_id] at hcomb
  exact hcomb.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg v))

/-- **Small-`α` hardcore variational RS**: for `d ≥ 2` and `0 < α ≤ 1 / (4 d + 1)`,
`IsVariationalRS (hardcoreKernel d) d α` holds unconditionally. -/
theorem hardcore_isVariationalRS_small {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / (4 * (d : ℝ) + 1)) :
    IsVariationalRS (hardcoreKernel d) (d : ℝ) α := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hα_lt_half : α < 1 / 2 :=
    hα.trans_lt (by rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith)
  let θ : ℝ := α / (1 - α)
  have hθ0 : 0 < θ := div_pos hα0 (by linarith)
  have hθ_le : θ ≤ 1 / (4 * (d : ℝ)) := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith [(le_div_iff₀ (by linarith)).mp hα]
  have hθ1 : θ < 1 := hθ_le.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have hα_eq : θ / (1 + θ) = α := by dsimp only [θ]; field_simp [show 1 - α ≠ 0 by linarith]; ring
  have h1α_eq : 1 - α = 1 / (1 + θ) := by
    dsimp only [θ]; field_simp [show 1 - α ≠ 0 by linarith]; ring
  have hαθ : (1 - α) * θ = α := by dsimp only [θ]; field_simp [show 1 - α ≠ 0 by linarith]
  intro ν hν
  rw [betheFunctional_natCast]
  let μm : Measure (Simplex Bool) := (ν : Measure (Simplex Bool))
  let Pd : Measure (Fin d → Simplex Bool) := Measure.pi (fun _ : Fin d => μm)
  let h : Simplex Bool → ℝ := fun x => (1 + θ) * x.1 true - θ
  have hh_meas : Measurable h :=
    ((continuous_const.mul (continuous_simplex_coord true)).sub continuous_const).measurable
  have hh_lo : ∀ x, -θ ≤ h x := fun x => by dsimp only [h]; nlinarith [x.2.1 true]
  have hh_hi : ∀ x, h x ≤ 1 := fun x => by dsimp only [h]; nlinarith [simplex_coord_le_one x true]
  have hh_abs : ∀ x, |h x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [hh_lo x], hh_hi x⟩
  have hh_int' : Integrable h μm := integrable_of_abs_le 1 hh_meas hh_abs
  have hh_int : ∫ x, h x ∂μm = 0 := by
    have hct : Integrable (fun x : Simplex Bool => x.1 true) μm :=
      integrable_of_abs_le 1 (continuous_simplex_coord true).measurable fun x => by
        rw [abs_of_nonneg (x.2.1 true)]; exact simplex_coord_le_one x true
    dsimp only [h]
    rw [integral_sub (hct.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, hν true]
    dsimp only; rw [(hardcoreKernel_π_re d α).2]; linarith [hαθ]
  have hh2_int : Integrable (fun x => (h x) ^ 2) μm :=
    integrable_of_abs_le 1 (hh_meas.pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; have := abs_le.mp (hh_abs x); nlinarith
  let v : ℝ := ∫ x, (h x) ^ 2 ∂μm
  have hv0 : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hv_le_θ : v ≤ θ := by
    have hrhs : Integrable (fun x => (1 - θ) * h x + θ) μm :=
      (hh_int'.const_mul (1 - θ)).add (integrable_const θ)
    have hm := integral_mono hh2_int hrhs fun x => by nlinarith [hh_lo x, hh_hi x]
    rwa [integral_add (hh_int'.const_mul _) (integrable_const θ), integral_const_mul, hh_int,
      mul_zero, zero_add, integral_const, probReal_univ, one_smul] at hm
  let V : (Fin d → Simplex Bool) → ℝ := cavityVertexFactor (hardcoreKernel d) d α
  let E : Simplex Bool × Simplex Bool → ℝ :=
    fun p => cavityEdgeFactor (hardcoreKernel d) α p.1 p.2
  have hV_eq : ∀ μ : Fin d → Simplex Bool,
      V μ = (1 - α) * (∏ i : Fin d, (1 + θ * h (μ i))) + α * ∏ i : Fin d, (1 - h (μ i)) :=
    fun μ => by
      have hfac : V μ = (∏ i : Fin d, (1 + θ * h (μ i)) + θ * ∏ i : Fin d, (1 - h (μ i))) /
          (1 + θ) := by
        simpa only [hα_eq] using
          (hardcore_factors_h d d hθ0 hθ1 μ (μ ⟨0, by omega⟩) (μ ⟨0, by omega⟩)).1
      rw [hfac, add_div, div_eq_mul_inv, div_eq_mul_inv,
        show (1 + θ)⁻¹ = 1 - α by rw [h1α_eq, one_div]]
      linear_combination (∏ i : Fin d, (1 - h (μ i))) * hαθ
  have hE_eq : ∀ p : Simplex Bool × Simplex Bool, E p = 1 - h p.1 * h p.2 := fun p => by
    simpa only [hα_eq] using (hardcore_factors_h d d hθ0 hθ1 (fun _ => p.1) p.1 p.2).2
  have hV_nn : ∀ μ, 0 ≤ V μ := fun μ => by
    rw [hV_eq μ]
    exact add_nonneg
      (mul_nonneg (by linarith) (Finset.prod_nonneg fun i _ => by nlinarith [hh_lo (μ i)]))
      (mul_nonneg hα0.le (Finset.prod_nonneg fun i _ => by linarith [hh_hi (μ i)]))
  have hV_le : ∀ μ, V μ ≤ 2 ^ d := fun μ => by
    rw [hV_eq μ]
    have hp1 : ∏ i : Fin d, (1 + θ * h (μ i)) ≤ 2 ^ d :=
      prod_le_pow_of_bounds (fun i => by nlinarith [hh_lo (μ i)])
        (fun i => by nlinarith [hh_hi (μ i)])
    have hp2 : ∏ i : Fin d, (1 - h (μ i)) ≤ 2 ^ d :=
      prod_le_pow_of_bounds (fun i => by linarith [hh_hi (μ i)])
        (fun i => by linarith [hh_lo (μ i)])
    nlinarith
  have hE_bounds : ∀ p, 0 ≤ E p ∧ E p ≤ 2 := fun p => by
    rw [hE_eq p]
    have hab := abs_le.mp (abs_mul_le_one (hh_abs p.1) (hh_abs p.2))
    exact ⟨by linarith, by linarith⟩
  have hV_meas : Measurable V := by
    rw [show V = fun μ => (1 - α) * (∏ i : Fin d, (1 + θ * h (μ i))) +
        α * ∏ i : Fin d, (1 - h (μ i)) from funext hV_eq]
    exact (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ =>
      measurable_const.add (measurable_const.mul (hh_meas.comp (measurable_pi_apply i))))).add
      (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ =>
        measurable_const.sub (hh_meas.comp (measurable_pi_apply i))))
  have hE_meas : Measurable E := by
    rw [show E = fun p => 1 - h p.1 * h p.2 from funext hE_eq]
    exact measurable_const.sub ((hh_meas.comp measurable_fst).mul (hh_meas.comp measurable_snd))
  have hquad : ∀ a b : ℝ, ∫ x, (1 + a * h x + b * (h x) ^ 2) ∂μm = 1 + b * v := fun a b => by
    have hi1 : Integrable (fun x => 1 + a * h x) μm :=
      (integrable_const (1 : ℝ)).add (hh_int'.const_mul a)
    rw [integral_add hi1 (hh2_int.const_mul b), integral_add (integrable_const 1)
      (hh_int'.const_mul a), integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, hh_int]; ring
  have hm1 : Measurable (fun x => 1 + θ * h x) :=
    measurable_const.add (measurable_const.mul hh_meas)
  have hm2 : Measurable (fun x => 1 - h x) := measurable_const.sub hh_meas
  have h1b : ∀ x, 0 ≤ 1 + θ * h x ∧ 1 + θ * h x ≤ 2 := fun x =>
    ⟨by nlinarith [hh_lo x], by nlinarith [hh_hi x]⟩
  have h2b : ∀ x, 0 ≤ 1 - h x ∧ 1 - h x ≤ 2 := fun x =>
    ⟨by linarith [hh_hi x], by linarith [hh_lo x]⟩
  have hV_mean : ∫ μ, V μ ∂Pd = 1 := by
    simp_rw [hV_eq]
    have hi1 := (integrable_pi_prod_of_abs_le (μ := μm) (d := d) 2 hm1 fun x => by
      rw [abs_of_nonneg (h1b x).1]; exact (h1b x).2).const_mul (1 - α)
    have hi2 := (integrable_pi_prod_of_abs_le (μ := μm) (d := d) 2 hm2 fun x => by
      rw [abs_of_nonneg (h2b x).1]; exact (h2b x).2).const_mul α
    have hI1 : ∫ x, (1 + θ * h x) ∂μm = 1 := by simpa using hquad θ 0
    have hI2 : ∫ x, (1 - h x) ∂μm = 1 := by
      simpa [show (fun x => 1 - h x) = fun x => 1 + (-1) * h x + 0 * (h x) ^ 2 from
        funext fun _ => by ring] using hquad (-1) 0
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_pi_prod_eq_prod μm d (fun _ x => 1 + θ * h x),
      integral_pi_prod_eq_prod μm d (fun _ x => 1 - h x)]
    simp_rw [hI1, hI2, Finset.prod_const_one]; ring
  have hV2_eval : ∫ μ, (V μ) ^ 2 ∂Pd =
      (1 - α) ^ 2 * (1 + θ ^ 2 * v) ^ d + 2 * α * (1 - α) * (1 - θ * v) ^ d +
        α ^ 2 * (1 + v) ^ d := by
    simp_rw [show ∀ μ, (V μ) ^ 2 =
        (1 - α) ^ 2 * (∏ i : Fin d, (1 + θ * h (μ i)) ^ 2) +
        (2 * α * (1 - α)) * (∏ i : Fin d, ((1 + θ * h (μ i)) * (1 - h (μ i)))) +
        α ^ 2 * (∏ i : Fin d, (1 - h (μ i)) ^ 2) from fun μ => by
      rw [hV_eq μ, Finset.prod_pow, Finset.prod_pow, Finset.prod_mul_distrib]; ring]
    have hm12 : Measurable (fun x => (1 + θ * h x) * (1 - h x)) := hm1.mul hm2
    have hi1 : Integrable (fun μ => (1 - α) ^ 2 * ∏ i : Fin d, (1 + θ * h (μ i)) ^ 2) Pd :=
      (integrable_pi_prod_of_abs_le 4 (hm1.pow_const 2) fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h1b x]).const_mul _
    have hi2 : Integrable
        (fun μ => 2 * α * (1 - α) * ∏ i : Fin d, (1 + θ * h (μ i)) * (1 - h (μ i))) Pd :=
      (integrable_pi_prod_of_abs_le 4 hm12 fun x => by
        rw [abs_of_nonneg (mul_nonneg (h1b x).1 (h2b x).1)]; nlinarith [h1b x, h2b x]).const_mul _
    have hi3 : Integrable (fun μ => α ^ 2 * ∏ i : Fin d, (1 - h (μ i)) ^ 2) Pd :=
      (integrable_pi_prod_of_abs_le 4 (hm2.pow_const 2) fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h2b x]).const_mul _
    have hi12 : Integrable (fun μ => (1 - α) ^ 2 * (∏ i : Fin d, (1 + θ * h (μ i)) ^ 2) +
        2 * α * (1 - α) * ∏ i : Fin d, (1 + θ * h (μ i)) * (1 - h (μ i))) Pd := hi1.add hi2
    have hI1 : ∫ x, (1 + θ * h x) ^ 2 ∂μm = 1 + θ ^ 2 * v := by
      rw [show (fun x => (1 + θ * h x) ^ 2) = fun x => 1 + (2 * θ) * h x + θ ^ 2 * (h x) ^ 2 from
        funext fun _ => by ring]; exact hquad (2 * θ) (θ ^ 2)
    have hI2 : ∫ x, (1 + θ * h x) * (1 - h x) ∂μm = 1 - θ * v := by
      rw [show (fun x => (1 + θ * h x) * (1 - h x)) =
        fun x => 1 + (θ - 1) * h x + (-θ) * (h x) ^ 2 from funext fun _ => by ring,
        hquad (θ - 1) (-θ)]; ring
    have hI3 : ∫ x, (1 - h x) ^ 2 ∂μm = 1 + v := by
      rw [show (fun x => (1 - h x) ^ 2) = fun x => 1 + (-2) * h x + 1 * (h x) ^ 2 from
        funext fun _ => by ring, hquad (-2) 1]; ring
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_pi_prod_eq_prod μm d (fun _ x => (1 + θ * h x) ^ 2),
      integral_pi_prod_eq_prod μm d (fun _ x => (1 + θ * h x) * (1 - h x)),
      integral_pi_prod_eq_prod μm d (fun _ x => (1 - h x) ^ 2)]
    simp_rw [hI1, hI2, hI3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hV_upper : ∫ μ, V μ * Real.log (V μ) ∂Pd ≤ (1 / 16 : ℝ) * v ^ 2 := by
    have h1 := integral_mul_log_le_sq_sub_one (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      hV_meas hV_nn hV_le hV_mean
    rw [hV2_eval] at h1
    exact h1.trans (hardcore_small_quad_bound hd hθ0 hθ_le h1α_eq hαθ hv0 hv_le_θ)
  have hE_lower : (1 / 4 : ℝ) * v ^ 2 ≤ ∫ p, E p * Real.log (E p) ∂(μm.prod μm) := by
    have hmean0 : ∫ p, (E p - 1) ∂(μm.prod μm) = 0 := by
      simp_rw [show ∀ p, E p - 1 = -(h p.1 * h p.2) from fun p => by rw [hE_eq p]; ring]
      rw [integral_neg, integral_prod_mul h h, hh_int, mul_zero, neg_zero]
    have hsq_eq : ∫ p, (E p - 1) ^ 2 ∂(μm.prod μm) = v ^ 2 := by
      simp_rw [show ∀ p, (E p - 1) ^ 2 = (h p.1) ^ 2 * (h p.2) ^ 2 from
        fun p => by rw [hE_eq p]; ring]
      rw [integral_prod_mul (fun x => (h x) ^ 2) (fun x => (h x) ^ 2), sq]
    have h1 := quarter_sq_le_integral_mul_log hE_meas (fun p => (hE_bounds p).1)
      (fun p => (hE_bounds p).2) hmean0
    rwa [hsq_eq] at h1
  unfold betheFunctionalInt
  have hmul : ((d : ℝ) / 2) * ((1 / 4 : ℝ) * v ^ 2) ≤
      ((d : ℝ) / 2) * ∫ p, E p * Real.log (E p) ∂(μm.prod μm) :=
    mul_le_mul_of_nonneg_left hE_lower (by positivity)
  nlinarith [sq_nonneg v]

/-- Unconditional lower bound `1 / (4 d + 1) ≤ α_RSB(d)` for `d ≥ 3`. -/
theorem one_div_four_mul_add_one_le_alphaRSB {d : ℕ} (hd : 3 ≤ d) :
    1 / (4 * (d : ℝ) + 1) ≤ alphaRSB d := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  unfold alphaRSB
  split_ifs with hne
  · refine le_csInf hne fun α hα => ?_
    by_contra hlt; push Not at hlt
    rcases hα with ⟨hα0, _, ν, hν, hpos⟩
    have hRS := hardcore_isVariationalRS_small (by omega) hα0 hlt.le ν hν
    rw [betheFunctional_natCast] at hRS
    linarith
  · rw [div_le_div_iff₀ (by linarith) two_pos]; linarith

/-- Unconditional positivity `0 < α_RSB(d)` for all `d ≥ 3`. -/
theorem alphaRSB_pos {d : ℕ} (hd : 3 ≤ d) : 0 < alphaRSB d :=
  lt_of_lt_of_le (by positivity) (one_div_four_mul_add_one_le_alphaRSB hd)

/-- **Hardcore trial-law lower bound**: for `d ≥ 1` and `θ ∈ (0, 1)`, the 2-point hard-field
distribution `ν_hard = (1 - α) δ_{(1,0)} + α δ_{(0,1)}` at `α = θ / (1 + θ)` satisfies
`((d - 2)/2) log(1 + θ) + (d/2)((1 - θ)/(1 + θ)) log(1 - θ) + (θ/(1 + θ)) log θ ≤ ℬ_{d,α}(ν_hard)`.
-/
theorem hardcore_hard_witness_lower {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let α := θ / (1 + θ)
    ∃ ν ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α : ℂ) a).re),
      ((d : ℝ) - 2) / 2 * Real.log (1 + θ) +
        ((d : ℝ) / 2) * ((1 - θ) / (1 + θ)) * Real.log (1 - θ) +
        (θ / (1 + θ)) * Real.log θ ≤ betheFunctionalInt (hardcoreKernel d) d α ν := by
  intro α
  have h1θ : (0 : ℝ) < 1 + θ := by linarith
  have h1mθ : (0 : ℝ) < 1 - θ := by linarith
  have hα0 : 0 < α := div_pos hθ0 h1θ
  have h1α : 1 - α = 1 / (1 + θ) := by dsimp only [α]; field_simp [h1θ.ne']; ring
  let w : Bool → ℝ := fun b => if b then α else 1 - α
  have hw_nn : ∀ b, 0 ≤ w b := fun b => by
    cases b
    · simp only [w, Bool.false_eq_true, ↓reduceIte, h1α]; positivity
    · simp only [w, ↓reduceIte]; exact hα0.le
  have hw_sum : ∑ b : Bool, w b = 1 := by rw [Fintype.sum_bool]; simp [w]
  let x : Bool → Simplex Bool := fun b =>
    ⟨fun a => if a = b then 1 else 0, fun a => by dsimp only; split_ifs <;> norm_num,
      by cases b <;> rw [Fintype.sum_bool] <;> simp⟩
  let ν : ProbabilityMeasure (Simplex Bool) := finProbMeasure w hw_nn hw_sum x
  have hν_mem : ν ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α : ℂ) a).re) := fun a => by
    change ∫ m, m.1 a ∂(finProbMeasure w hw_nn hw_sum x : Measure (Simplex Bool)) = _
    rw [integral_finProbMeasure hw_nn hw_sum x (fun m => m.1 a), Fintype.sum_bool]
    cases a <;> simp [w, x]
  refine ⟨ν, hν_mem, ?_⟩
  let h : Simplex Bool → ℝ := fun m => (1 + θ) * m.1 true - θ
  have hh_t : h (x true) = 1 := by simp [h, x]
  have hh_f : h (x false) = -θ := by simp [h, x]
  have hE_eval : ∫ p : Simplex Bool × Simplex Bool,
      cavityEdgeFactor (hardcoreKernel d) α p.1 p.2 *
        Real.log (cavityEdgeFactor (hardcoreKernel d) α p.1 p.2)
      ∂((ν : Measure (Simplex Bool)).prod (ν : Measure (Simplex Bool))) =
      ((1 - θ) / (1 + θ)) * Real.log (1 - θ) + Real.log (1 + θ) := by
    rw [integral_prod_finProbMeasure hw_nn hw_sum x]
    have hE_pt : ∀ a b : Bool,
        cavityEdgeFactor (hardcoreKernel d) α (x a) (x b) = 1 - h (x a) * h (x b) := fun a b =>
      (hardcore_factors_h d d hθ0 hθ1 (fun _ => x a) (x a) (x b)).2
    simp_rw [hE_pt, Fintype.sum_bool, hh_t, hh_f]
    have hlog_sq : Real.log (1 - -θ * -θ) = Real.log (1 - θ) + Real.log (1 + θ) := by
      have hfac : 1 - -θ * -θ = (1 - θ) * (1 + θ) := by ring
      rw [hfac, Real.log_mul h1mθ.ne' h1θ.ne']
    have h1p' : (1 - 1 * -θ : ℝ) = 1 + θ := by ring
    simp only [w, ↓reduceIte, Bool.false_eq_true, mul_one, sub_self, Real.log_zero, mul_zero,
      zero_add, h1p', hlog_sq, h1α]
    dsimp only [α]; field_simp [h1θ.ne']; ring
  let g : Bool → ℝ := fun b => if b then 1 + θ else 1 - θ ^ 2
  have hg_pos : ∀ b, 0 < g b := fun b => by
    cases b
    · simp only [g, Bool.false_eq_true, ↓reduceIte]; nlinarith
    · simp only [g, ↓reduceIte]; linarith
  have hwg_sum : ∑ b : Bool, w b * g b = 1 := by
    rw [Fintype.sum_bool]; simp only [w, g, ↓reduceIte, Bool.false_eq_true, h1α]
    dsimp only [α]; field_simp [h1θ.ne']; ring
  have hwglog_sum : ∑ b : Bool, w b * g b * Real.log (g b) =
      (1 - θ) * Real.log (1 - θ) + Real.log (1 + θ) := by
    rw [Fintype.sum_bool]; simp only [w, g, ↓reduceIte, Bool.false_eq_true, h1α]
    have hlog_sq : Real.log (1 - θ ^ 2) = Real.log (1 - θ) + Real.log (1 + θ) := by
      have hfac : 1 - θ ^ 2 = (1 - θ) * (1 + θ) := by ring
      rw [hfac, Real.log_mul h1mθ.ne' h1θ.ne']
    rw [hlog_sq]; dsimp only [α]; field_simp [h1θ.ne']; ring
  let T1 : (Fin d → Bool) → ℝ := fun c => (1 / (1 + θ)) * ∏ i : Fin d, g (c i)
  let T2 : (Fin d → Bool) → ℝ := fun c =>
    (θ / (1 + θ)) * ∏ i : Fin d, (if c i then 0 else 1 + θ)
  have hV_split : ∀ c : Fin d → Bool,
      cavityVertexFactor (hardcoreKernel d) d α (fun i => x (c i)) = T1 c + T2 c := fun c => by
    have hfac := (hardcore_factors_h d d hθ0 hθ1 (fun i => x (c i)) (x false) (x false)).1
    rw [hfac]
    have hp1 : ∏ i : Fin d, (1 + θ * h (x (c i))) = ∏ i : Fin d, g (c i) :=
      Finset.prod_congr rfl fun i _ => by
        cases c i
        · simp only [g, Bool.false_eq_true, ↓reduceIte, hh_f]; ring
        · simp [g, hh_t]
    have hp2 : ∏ i : Fin d, (1 - h (x (c i))) = ∏ i : Fin d, (if c i then 0 else 1 + θ) :=
      Finset.prod_congr rfl fun i _ => by cases c i <;> simp [hh_t, hh_f]
    rw [hp1, hp2]; dsimp only [T1, T2]; ring
  have hT1_sum : ∑ c : Fin d → Bool, (∏ i : Fin d, w (c i)) * (T1 c * Real.log (T1 c)) =
      (1 / (1 + θ)) * (-Real.log (1 + θ) +
        (d : ℝ) * ((1 - θ) * Real.log (1 - θ) + Real.log (1 + θ))) := by
    have hlogT1 : ∀ c : Fin d → Bool,
        Real.log (T1 c) = -Real.log (1 + θ) + ∑ j : Fin d, Real.log (g (c j)) := fun c => by
      dsimp only [T1]
      rw [Real.log_mul (by positivity) (Finset.prod_pos fun i _ => hg_pos (c i)).ne',
        one_div, Real.log_inv, Real.log_prod fun i _ => (hg_pos (c i)).ne']
    have hrew : ∀ c : Fin d → Bool, (∏ i : Fin d, w (c i)) * (T1 c * Real.log (T1 c)) =
        (1 / (1 + θ)) * ((-Real.log (1 + θ)) * (∏ i : Fin d, (w (c i) * g (c i))) +
          ∑ j : Fin d, (∏ i : Fin d, (w (c i) * g (c i))) * Real.log (g (c j))) := fun c => by
      rw [hlogT1 c]; dsimp only [T1]
      simp_rw [Finset.prod_mul_distrib, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have hsum1 : ∑ c : Fin d → Bool, ∏ i : Fin d, (w (c i) * g (c i)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin d) (b : Bool) => w b * g b)]
      simp_rw [hwg_sum]; simp
    have hsum2 : ∑ c : Fin d → Bool, ∑ j : Fin d,
        (∏ i : Fin d, (w (c i) * g (c i))) * Real.log (g (c j)) =
        (d : ℝ) * ((1 - θ) * Real.log (1 - θ) + Real.log (1 + θ)) := by
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin d, ∑ c : Fin d → Bool,
          (∏ i : Fin d, (w (c i) * g (c i))) * Real.log (g (c j)) =
          (1 - θ) * Real.log (1 - θ) + Real.log (1 + θ) := fun j => by
        have hfac : ∀ c : Fin d → Bool,
            (∏ i : Fin d, (w (c i) * g (c i))) * Real.log (g (c j)) =
            ∏ i : Fin d, (if i = j then w (c i) * g (c i) * Real.log (g (c i))
              else w (c i) * g (c i)) := fun c => by
          conv_lhs =>
            rw [← Finset.mul_prod_erase Finset.univ
              (fun i => w (c i) * g (c i)) (Finset.mem_univ j)]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte]
          conv_rhs =>
            rw [Finset.prod_congr rfl (g := fun i => w (c i) * g (c i)) fun i hi => by
              simp [(Finset.mem_erase.mp hi).1]]
          ring
        simp_rw [hfac]
        rw [← Fintype.prod_sum (fun (i : Fin d) (b : Bool) =>
          if i = j then w b * g b * Real.log (g b) else w b * g b),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, hwglog_sum]
        rw [Finset.prod_eq_one fun i hi => by
          rw [Finset.sum_congr rfl (g := fun b => w b * g b) fun b _ => by
            simp [(Finset.mem_erase.mp hi).1], hwg_sum], mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum2, ← Finset.mul_sum, hsum1, mul_one]
  have hT2_sum : ∑ c : Fin d → Bool, (∏ i : Fin d, w (c i)) * (T2 c * Real.log (T2 c)) =
      (θ / (1 + θ)) * (Real.log θ + ((d : ℝ) - 1) * Real.log (1 + θ)) := by
    rw [Finset.sum_eq_single (fun _ : Fin d => false)]
    · have hp_w : ∏ _i : Fin d, w false = (1 / (1 + θ)) ^ d := by simp [w, h1α]
      have hT2f : T2 (fun _ => false) = θ * (1 + θ) ^ (d - 1) := by
        dsimp only [T2]; simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        field_simp [h1θ.ne']
      rw [hp_w, hT2f, Real.log_mul hθ0.ne' (pow_pos h1θ _).ne', Real.log_pow,
        Nat.cast_sub hd, Nat.cast_one]
      have hfac : (1 / (1 + θ)) ^ d * (θ * (1 + θ) ^ (d - 1)) = θ / (1 + θ) := by
        have hpow : (1 / (1 + θ)) ^ d = (1 / (1 + θ)) ^ (d - 1) * (1 / (1 + θ)) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        rw [hpow]
        calc (1 / (1 + θ)) ^ (d - 1) * (1 / (1 + θ)) * (θ * (1 + θ) ^ (d - 1))
            = (1 / (1 + θ)) * (((1 / (1 + θ)) * (1 + θ)) ^ (d - 1) * θ) := by rw [mul_pow]; ring
          _ = θ / (1 + θ) := by rw [one_div_mul_cancel h1θ.ne', one_pow, one_mul]; ring
      rw [← mul_assoc, hfac]
    · intro c _ hne
      obtain ⟨i, hi⟩ : ∃ i : Fin d, c i = true := by
        by_contra h0; push Not at h0
        exact hne (funext fun i => Bool.eq_false_iff.mpr (h0 i))
      have hT20 : T2 c = 0 := by
        dsimp only [T2]; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
      simp [hT20]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold betheFunctionalInt
  rw [hE_eval, integral_pi_finProbMeasure d hw_nn hw_sum x]
  have hV_ge : (∑ c : Fin d → Bool, (∏ i : Fin d, w (c i)) * (T1 c * Real.log (T1 c))) +
      (∑ c : Fin d → Bool, (∏ i : Fin d, w (c i)) * (T2 c * Real.log (T2 c))) ≤
      ∑ c : Fin d → Bool, (∏ i : Fin d, w (c i)) *
        (cavityVertexFactor (hardcoreKernel d) d α (fun i => x (c i)) *
          Real.log (cavityVertexFactor (hardcoreKernel d) d α (fun i => x (c i)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← mul_add, hV_split c]
    refine mul_le_mul_of_nonneg_left (add_mul_log_ge ?_ ?_)
      (Finset.prod_nonneg fun i _ => hw_nn (c i))
    · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (hg_pos (c i)).le)
    · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith)
  rw [hT1_sum, hT2_sum] at hV_ge
  have hEq : (1 / (1 + θ)) * (-Real.log (1 + θ) +
        (d : ℝ) * ((1 - θ) * Real.log (1 - θ) + Real.log (1 + θ))) +
      (θ / (1 + θ)) * (Real.log θ + ((d : ℝ) - 1) * Real.log (1 + θ)) -
      ((d : ℝ) / 2) * (((1 - θ) / (1 + θ)) * Real.log (1 - θ) + Real.log (1 + θ)) =
      ((d : ℝ) - 2) / 2 * Real.log (1 + θ) +
        ((d : ℝ) / 2) * ((1 - θ) / (1 + θ)) * Real.log (1 - θ) +
        (θ / (1 + θ)) * Real.log θ := by field_simp [h1θ.ne']; ring
  linarith

/-- For every `d ≥ 3`, the hardcore RSB witness set `S_d` is nonempty. -/
theorem hardcoreRSBWitnessSet_nonempty {d : ℕ} (hd : 3 ≤ d) :
    (hardcoreRSBWitnessSet d).Nonempty := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  let ε : ℝ := 1 / (400 * (d : ℝ) ^ 2)
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 3600 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  let θ : ℝ := 1 - ε
  have hθ_gt_half : 1 / 2 < θ := by dsimp only [θ]; linarith
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  obtain ⟨ν, hν, hle⟩ := hardcore_hard_witness_lower (by omega : 1 ≤ d) hθ0 hθ1
  have hlog1p : 1 / 3 ≤ Real.log (1 + θ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith : (0 : ℝ) < 1 + θ))
    rw [one_div, Real.log_inv] at h1
    have h2 : θ / (1 + θ) ≤ Real.log (1 + θ) := by
      have : 1 - (1 + θ)⁻¹ = θ / (1 + θ) := by field_simp [show 1 + θ ≠ 0 by linarith]; ring
      linarith
    exact (show (1 / 3 : ℝ) ≤ θ / (1 + θ) by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith).trans h2
  have hlog1m : -(1 / (10 * (d : ℝ))) ≤ ((1 - θ) / (1 + θ)) * Real.log (1 - θ) := by
    rw [show 1 - θ = ε by dsimp only [θ]; ring]
    have hsq : Real.sqrt ε = 1 / (20 * (d : ℝ)) := by
      rw [show ε = (1 / (20 * (d : ℝ))) ^ 2 by dsimp only [ε]; ring, Real.sqrt_sq (by positivity)]
    have hmul := mul_log_ge_neg_two_sqrt hε0; rw [hsq] at hmul
    have hneg : ε * Real.log ε ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε0.le (Real.log_nonpos hε0.le (by linarith))
    have hinv : 1 / (1 + θ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    rw [show (ε / (1 + θ)) * Real.log ε = (1 / (1 + θ)) * (ε * Real.log ε) by ring]
    nlinarith [show -2 * (1 / (20 * (d : ℝ))) = -(1 / (10 * (d : ℝ))) by ring]
  have hlogθ : -(1 / 1800 : ℝ) ≤ (θ / (1 + θ)) * Real.log θ := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hθ0); rw [one_div, Real.log_inv] at h1
    have hsub : θ⁻¹ - 1 = ε / θ := by
      dsimp only [θ]; field_simp [show 1 - ε ≠ 0 by linarith]; ring
    have hdiv : ε / θ ≤ 2 * ε := by rw [div_le_iff₀ hθ0]; nlinarith
    have hneg : Real.log θ ≤ 0 := Real.log_nonpos hθ0.le hθ1.le
    have hfrac : θ / (1 + θ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have hpos : 0 < betheFunctionalInt (hardcoreKernel d) d (θ / (1 + θ)) ν := by
    have ht1 : (1 / 6 : ℝ) ≤ ((d : ℝ) - 2) / 2 * Real.log (1 + θ) := by nlinarith
    have ht2 : -(1 / 20 : ℝ) ≤ ((d : ℝ) / 2) * (((1 - θ) / (1 + θ)) * Real.log (1 - θ)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog1m (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
      have hEq : ((d : ℝ) / 2) * -(1 / (10 * (d : ℝ))) = -(1 / 20 : ℝ) := by
        field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
      linarith
    linarith
  refine ⟨θ / (1 + θ), div_pos hθ0 (by linarith), ?_, ν, hν, hpos⟩
  rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith

/-- Unconditional upper bound `α_RSB(d) < 1 / 2` for all `d ≥ 3`. -/
theorem alphaRSB_lt_half {d : ℕ} (hd : 3 ≤ d) : alphaRSB d < 1 / 2 := by
  have hne := hardcoreRSBWitnessSet_nonempty hd
  have hbdd : BddBelow (hardcoreRSBWitnessSet d) := ⟨0, fun x hx => hx.1.le⟩
  simp only [alphaRSB, hne, ↓reduceIte]
  obtain ⟨α, hα⟩ := hne
  exact (csInf_le hbdd hα).trans_lt hα.2.1

/-- For `d ≥ 3` and `0 < α < α_RSB(d)`, variational RS holds at `(d, α)`. -/
theorem hardcore_isVariationalRS_of_lt_alphaRSB {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα : α < alphaRSB d) :
    IsVariationalRS (hardcoreKernel d) (d : ℝ) α := by
  intro ν hν
  rw [betheFunctional_natCast]
  by_contra hgt; push Not at hgt
  have hmem : α ∈ hardcoreRSBWitnessSet d :=
    ⟨hα0, hα.trans (alphaRSB_lt_half hd), ν, hν, hgt⟩
  have hne : (hardcoreRSBWitnessSet d).Nonempty := ⟨α, hmem⟩
  have hbdd : BddBelow (hardcoreRSBWitnessSet d) := ⟨0, fun x hx => hx.1.le⟩
  have hle : alphaRSB d ≤ α := by simp only [alphaRSB, hne, ↓reduceIte]; exact csInf_le hbdd hmem
  linarith

/-- Sub-threshold hardcore regime (`d ≥ 3`, `0 < α < α_RSB(d)`): variational RS, Condition 1
(`UniqueVariationalMaximizer`), and Condition 2 (`StrictKS`) all hold at `(d, α)`. -/
theorem hardcore_variational_conditions_of_lt_alphaRSB {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα : α < alphaRSB d) :
    IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
      UniqueVariationalMaximizer (hardcoreKernel d) d α ∧
      StrictKS (hardcoreKernel d) d α := by
  let α' : ℝ := (α + alphaRSB d) / 2
  have hαα' : α < α' := by dsimp only [α']; linarith
  have hα'lt : α' < alphaRSB d := by dsimp only [α']; linarith
  have hRS' := hardcore_isVariationalRS_of_lt_alphaRSB hd (hα0.trans hαα') hα'lt
  exact ⟨hardcore_isVariationalRS_of_lt_alphaRSB hd hα0 hα,
    hardcore_variational_conditions (by omega) hα0 hαα' (hα'lt.trans (alphaRSB_lt_half hd)) hRS'⟩

/-- Super-threshold hardcore regime (`d ≥ 3`, `α_RSB(d) < α < 1/2`): `α ∈ hardcoreRSBWitnessSet d`.
-/
theorem hardcore_mem_witnessSet_of_alphaRSB_lt {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα : alphaRSB d < α) (hα2 : α < 1 / 2) :
    α ∈ hardcoreRSBWitnessSet d := by
  have hne := hardcoreRSBWitnessSet_nonempty hd
  have hlt : sInf (hardcoreRSBWitnessSet d) < α := by
    simpa only [alphaRSB, hne, ↓reduceIte] using hα
  obtain ⟨α₀, hα₀_mem, hα₀_lt⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨hα₀_mem.1.trans hα₀_lt, hα2, ?_⟩
  by_contra hno; push Not at hno
  have hRS : IsVariationalRS (hardcoreKernel d) (d : ℝ) α := fun ν hν => by
    rw [betheFunctional_natCast]; exact hno ν hν
  have hRS₀ := hardcore_isVariationalRS_antitone (by omega) hα₀_mem.1 hα₀_lt.le hα2 hRS
  rcases hα₀_mem with ⟨_, _, ν₀, hν₀, hpos₀⟩
  have hle₀ := hRS₀ ν₀ hν₀; rw [betheFunctional_natCast] at hle₀; linarith

/-- **Section 4.5 hardcore asymptotic upper bound**: for every `ε > 0`, for all sufficiently large
`d`, `α_RSB(d) ≤ (2 + ε) * log d / d`. -/
theorem alphaRSB_upper_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → alphaRSB d ≤ (2 + ε) * Real.log (d : ℝ) / (d : ℝ) := by
  let c : ℝ := 2 + ε
  have hc2 : 2 < c := by dsimp only [c]; linarith
  have hc0 : 0 < c := by linarith
  let N : ℕ := max 3 (max (Nat.ceil (4 * c ^ 2) + 1)
    (Nat.ceil (Real.exp (max (4 / ε) (Real.exp 2))) + 1))
  refine ⟨N, fun d hd => ?_⟩
  have hd3 : 3 ≤ d := (le_max_left 3 _).trans hd
  have hd_c : 4 * c ^ 2 < (d : ℝ) := by
    have h3 : ((Nat.ceil (4 * c ^ 2) + 1 : ℕ) : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right 3 _).trans hd))
    push_cast at h3; linarith [Nat.le_ceil (4 * c ^ 2)]
  have hd_exp : Real.exp (max (4 / ε) (Real.exp 2)) < (d : ℝ) := by
    have h3 : ((Nat.ceil (Real.exp (max (4 / ε) (Real.exp 2))) + 1 : ℕ) : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right 3 _).trans hd))
    push_cast at h3; linarith [Nat.le_ceil (Real.exp (max (4 / ε) (Real.exp 2)))]
  have hdR : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogd_gt : max (4 / ε) (Real.exp 2) < Real.log (d : ℝ) := by
    rw [← Real.log_exp (max (4 / ε) (Real.exp 2))]; exact Real.log_lt_log (Real.exp_pos _) hd_exp
  have hlogd_pos : 0 < Real.log (d : ℝ) :=
    (Real.exp_pos 2).trans_le ((le_max_right _ _).trans hlogd_gt.le)
  let θ : ℝ := c * Real.log (d : ℝ) / (d : ℝ)
  have hθ0 : 0 < θ := div_pos (mul_pos hc0 hlogd_pos) hdR
  have hθ1 : θ < 1 := by
    have hsd : 2 * c < Real.sqrt (d : ℝ) := by
      have : (2 * c) ^ 2 < (Real.sqrt (d : ℝ)) ^ 2 := by rw [Real.sq_sqrt hdR.le]; linarith
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hlog_le : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hdR)
      have h2 : Real.log (d : ℝ) = 2 * Real.log (Real.sqrt (d : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt hdR.le]
        rw [Real.log_pow]; norm_num
      linarith
    dsimp only [θ]; rw [div_lt_one hdR]
    calc c * Real.log (d : ℝ) ≤ c * (2 * Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le hc0.le
      _ < Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := by nlinarith [Real.sqrt_pos.mpr hdR]
      _ = (d : ℝ) := Real.mul_self_sqrt hdR.le
  obtain ⟨ν, hν, hle⟩ := hardcore_hard_witness_lower (by omega : 1 ≤ d) hθ0 hθ1
  have hsym_div : θ ^ 2 / (1 + θ) ≤
      Real.log (1 + θ) + ((1 - θ) / (1 + θ)) * Real.log (1 - θ) := by
    have h1θ : (0 : ℝ) < 1 + θ := by linarith
    rw [div_le_iff₀ h1θ]
    calc θ ^ 2 ≤ (1 + θ) * Real.log (1 + θ) + (1 - θ) * Real.log (1 - θ) :=
          sym_xlogx_ge_sq hθ0.le hθ1
      _ = (Real.log (1 + θ) + ((1 - θ) / (1 + θ)) * Real.log (1 - θ)) * (1 + θ) := by
          field_simp [h1θ.ne']
  have hlog1p : Real.log (1 + θ) ≤ θ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + θ)]
  have hlogθ_eq : Real.log θ = Real.log (c * Real.log (d : ℝ)) - Real.log (d : ℝ) := by
    dsimp only [θ]; rw [Real.log_div (mul_pos hc0 hlogd_pos).ne' hdR.ne']
  have hlogc_gt : 2 < Real.log (c * Real.log (d : ℝ)) := by
    rw [← Real.log_exp 2]
    refine Real.log_lt_log (Real.exp_pos 2) ?_
    have : Real.exp 2 < Real.log (d : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlogd_gt
    nlinarith [Real.exp_pos 2]
  have hinner_pos : 0 < ((d : ℝ) / 2) * θ - (1 + θ) + Real.log θ := by
    have hdθ : ((d : ℝ) / 2) * θ = (1 + ε / 2) * Real.log (d : ℝ) := by
      dsimp only [θ, c]; field_simp [hdR.ne']
    rw [hdθ, hlogθ_eq]; nlinarith
  have hpos : 0 < betheFunctionalInt (hardcoreKernel d) d (θ / (1 + θ)) ν := by
    have h1 : (θ / (1 + θ)) * (((d : ℝ) / 2) * θ - (1 + θ) + Real.log θ) ≤
        ((d : ℝ) - 2) / 2 * Real.log (1 + θ) +
          ((d : ℝ) / 2) * ((1 - θ) / (1 + θ)) * Real.log (1 - θ) +
          (θ / (1 + θ)) * Real.log θ := by
      have hmul := mul_le_mul_of_nonneg_left hsym_div (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
      have hrew : ((d : ℝ) / 2) * (θ ^ 2 / (1 + θ)) - θ + (θ / (1 + θ)) * Real.log θ =
          (θ / (1 + θ)) * (((d : ℝ) / 2) * θ - (1 + θ) + Real.log θ) := by
        field_simp [show 1 + θ ≠ 0 by linarith]
      linarith
    exact lt_of_lt_of_le (mul_pos (div_pos hθ0 (by linarith)) hinner_pos) (h1.trans hle)
  have hmem : θ / (1 + θ) ∈ hardcoreRSBWitnessSet d :=
    ⟨div_pos hθ0 (by linarith), by rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith,
      ν, hν, hpos⟩
  have hne : (hardcoreRSBWitnessSet d).Nonempty := ⟨_, hmem⟩
  have hle_rsb : alphaRSB d ≤ θ / (1 + θ) := by
    simp only [alphaRSB, hne, ↓reduceIte]
    exact csInf_le ⟨0, fun x hx => hx.1.le⟩ hmem
  exact hle_rsb.trans (div_le_self hθ0.le (by linarith))

end HardcoreThresholds

/-! ### 3. Potts unconditional threshold bounds, regime characterizations, and Ising KS bound -/

section PottsThresholds

/-- **Near-`β = 1` Potts variational RS**: for `d ≥ 2`, `q ≥ 2`, and `1 - 1 / (8 d) ≤ β ≤ 1`,
`IsVariationalRS (pottsKernel d q) d β` holds unconditionally. -/
theorem potts_isVariationalRS_near_one {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ_lo : 1 - 1 / (8 * (d : ℝ)) ≤ β) (hβ1 : β ≤ 1) :
    IsVariationalRS (pottsKernel d q) (d : ℝ) β := by
  rcases hβ1.eq_or_lt with rfl | hβ_lt1
  · exact potts_isVariationalRS_one d hq (d : ℝ)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hβ0 : 0 ≤ β := by
    have : 1 / (8 * (d : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hden : 0 < (q : ℝ) - 1 + β := by linarith
  let κ : ℝ := -(1 - β) / ((q : ℝ) - 1 + β)
  let lam : ℝ := (q : ℝ) * (1 - β) / ((q : ℝ) - 1 + β)
  have hlam0 : 0 < lam := div_pos (mul_pos hqR (by linarith)) hden
  have hlam_le : lam ≤ 1 / (4 * (d : ℝ)) := by
    have hq_le2 : (q : ℝ) / ((q : ℝ) - 1 + β) ≤ 2 := by rw [div_le_iff₀ hden]; linarith
    have h1β : 1 - β ≤ 1 / (8 * (d : ℝ)) := by linarith
    calc lam = ((q : ℝ) / ((q : ℝ) - 1 + β)) * (1 - β) := by dsimp only [lam]; ring
      _ ≤ 2 * (1 / (8 * (d : ℝ))) := mul_le_mul hq_le2 h1β (by linarith) (by norm_num)
      _ = 1 / (4 * (d : ℝ)) := by ring
  have hlam_lt1 : lam ≤ 1 := hlam_le.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hqκ_sq : ((q : ℝ) * κ) ^ 2 = lam ^ 2 := by dsimp only [κ, lam]; ring
  intro ν hν
  rw [betheFunctional_natCast]
  let μm : Measure (Simplex (Fin q)) := (ν : Measure (Simplex (Fin q)))
  let Pd : Measure (Fin d → Simplex (Fin q)) := Measure.pi (fun _ : Fin d => μm)
  let P2 : Measure (Simplex (Fin q) × Simplex (Fin q)) := μm.prod μm
  let δ : Fin q → Simplex (Fin q) → ℝ := fun a x => x.1 a - 1 / (q : ℝ)
  have hδ_meas : ∀ a, Measurable (δ a) := fun a =>
    ((continuous_simplex_coord a).sub continuous_const).measurable
  have hδ_abs : ∀ a x, |δ a x| ≤ 1 := fun a x => abs_sub_le_iff.mpr
    ⟨by linarith [simplex_coord_le_one x a, show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity],
     by linarith [x.2.1 a, show (1 : ℝ) / (q : ℝ) ≤ 1 by rw [div_le_one hqR]; linarith]⟩
  have hδ_int : ∀ a, Integrable (δ a) μm := fun a =>
    integrable_of_abs_le 1 (hδ_meas a) (hδ_abs a)
  have hδ_int0 : ∀ a, ∫ x, δ a x ∂μm = 0 := fun a => by
    have hc : Integrable (fun x : Simplex (Fin q) => x.1 a) μm :=
      integrable_of_abs_le 1 (continuous_simplex_coord a).measurable fun x => by
        rw [abs_of_nonneg (x.2.1 a)]; exact simplex_coord_le_one x a
    dsimp only [δ]
    rw [integral_sub hc (integrable_const _), integral_const, probReal_univ, one_smul, hν a]
    dsimp only; rw [pottsKernel_π_re d hq hβ0 a, sub_self]
  have hδ_sum0 : ∀ x, ∑ a : Fin q, δ a x = 0 := fun x => by
    dsimp only [δ]
    rw [Finset.sum_sub_distrib, x.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div_cancel hqR.ne', sub_self]
  let C : Fin q → Fin q → ℝ := fun a b => ((q : ℝ) * κ) ^ 2 * ∫ x, δ a x * δ b x ∂μm
  have hδab_int : ∀ a b, Integrable (fun x => δ a x * δ b x) μm := fun a b =>
    integrable_of_abs_le 1 ((hδ_meas a).mul (hδ_meas b)) fun x =>
      abs_mul_le_one (hδ_abs a x) (hδ_abs b x)
  have hC_abs : ∀ a b, |C a b| ≤ 1 / (4 * (d : ℝ)) := fun a b => by
    dsimp only [C]; rw [abs_mul, abs_of_nonneg (sq_nonneg _), hqκ_sq]
    have hint_le : |∫ x, δ a x * δ b x ∂μm| ≤ 1 := by
      calc |∫ x, δ a x * δ b x ∂μm|
          ≤ ∫ x, |δ a x * δ b x| ∂μm := abs_integral_le_integral_abs
        _ ≤ ∫ _x, (1 : ℝ) ∂μm := integral_mono (hδab_int a b).abs (integrable_const 1) fun x =>
            abs_mul_le_one (hδ_abs a x) (hδ_abs b x)
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    calc lam ^ 2 * |∫ x, δ a x * δ b x ∂μm|
        ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hint_le (sq_nonneg lam)
      _ ≤ lam := by nlinarith
      _ ≤ 1 / (4 * (d : ℝ)) := hlam_le
  have hC_sum0 : ∑ a : Fin q, ∑ b : Fin q, C a b = 0 := by
    simp_rw [C, ← Finset.mul_sum]
    suffices h : ∑ a : Fin q, ∑ b : Fin q, ∫ x, δ a x * δ b x ∂μm = 0 by rw [h, mul_zero]
    have hinner : ∀ a : Fin q, ∑ b : Fin q, ∫ x, δ a x * δ b x ∂μm = 0 := fun a => by
      rw [← integral_finsetSum Finset.univ fun b _ => hδab_int a b]
      simp_rw [← Finset.mul_sum, hδ_sum0, mul_zero, integral_zero]
    simp [hinner]
  let f : Fin q → Simplex (Fin q) → ℝ := fun a x => 1 + (q : ℝ) * κ * δ a x
  have hf_meas : ∀ a, Measurable (f a) := fun a =>
    measurable_const.add (measurable_const.mul (hδ_meas a))
  have hf_eq : ∀ a x, f a x = ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * x.1 b :=
    fun a x => (potts_M_apply d hq hβ0 a x).symm
  have hf_abs : ∀ a x, |f a x| ≤ 2 := fun a x => by
    rw [hf_eq a x]
    obtain ⟨h0, h2⟩ := potts_M_apply_bounds d hq hβ0 hβ1 a x
    rw [abs_of_nonneg h0]; exact h2
  have hf_int1 : ∀ a, ∫ x, f a x ∂μm = 1 := fun a => by
    dsimp only [f]
    rw [integral_add (integrable_const 1) ((hδ_int a).const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, hδ_int0 a, mul_zero, add_zero]
  have hfab_int : ∀ a b, ∫ x, f a x * f b x ∂μm = 1 + C a b := fun a b => by
    have hrew : ∀ x, f a x * f b x =
        1 + ((q : ℝ) * κ) * δ a x + ((q : ℝ) * κ) * δ b x +
          ((q : ℝ) * κ) ^ 2 * (δ a x * δ b x) := fun _ => by dsimp only [f]; ring
    simp_rw [hrew]
    have hi1 : Integrable (fun x => 1 + ((q : ℝ) * κ) * δ a x) μm :=
      (integrable_const 1).add ((hδ_int a).const_mul _)
    have hi2 : Integrable (fun x => 1 + ((q : ℝ) * κ) * δ a x + ((q : ℝ) * κ) * δ b x) μm :=
      hi1.add ((hδ_int b).const_mul _)
    rw [integral_add hi2 ((hδab_int a b).const_mul _), integral_add hi1 ((hδ_int b).const_mul _),
      integral_add (integrable_const 1) ((hδ_int a).const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, integral_const_mul, hδ_int0 a, hδ_int0 b]
    dsimp only [C]; ring
  let V : (Fin d → Simplex (Fin q)) → ℝ := cavityVertexFactor (pottsKernel d q) d β
  let E : Simplex (Fin q) × Simplex (Fin q) → ℝ :=
    fun p => cavityEdgeFactor (pottsKernel d q) β p.1 p.2
  have hV_eq : ∀ μ : Fin d → Simplex (Fin q),
      V μ = (1 / (q : ℝ)) * ∑ a : Fin q, ∏ i : Fin d, f a (μ i) := fun μ => by
    dsimp only [V]; unfold cavityVertexFactor
    simp_rw [pottsKernel_π_re d hq hβ0, ← Finset.mul_sum, ← hf_eq]
  have hV_meas : Measurable V := by
    rw [show V = fun μ => (1 / (q : ℝ)) * ∑ a : Fin q, ∏ i : Fin d, f a (μ i) from funext hV_eq]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ =>
      Finset.measurable_prod Finset.univ fun i _ => (hf_meas a).comp (measurable_pi_apply i))
  have hE_meas : Measurable E := by
    unfold E cavityEdgeFactor
    exact Finset.measurable_sum Finset.univ fun a _ => Finset.measurable_sum Finset.univ fun b _ =>
      (((continuous_simplex_coord a).measurable.comp measurable_fst).mul measurable_const).mul
        ((continuous_simplex_coord b).measurable.comp measurable_snd)
  have hV_mean : ∫ μ, V μ ∂Pd = 1 := by
    simp_rw [hV_eq, integral_const_mul]
    have hti : ∀ a : Fin q, Integrable (fun μ : Fin d → Simplex (Fin q) => ∏ i, f a (μ i)) Pd :=
      fun a => integrable_pi_prod_of_abs_le 2 (hf_meas a) (hf_abs a)
    rw [integral_finsetSum Finset.univ fun a _ => hti a]
    have h1 : ∀ a : Fin q, ∫ μ : Fin d → Simplex (Fin q), (∏ i : Fin d, f a (μ i)) ∂Pd = 1 :=
      fun a => (integral_pi_prod_eq_prod μm d (fun _ x => f a x)).trans (by simp [hf_int1 a])
    simp [h1, inv_mul_cancel₀ hqR.ne']
  have hV2_eval : ∫ μ, (V μ) ^ 2 ∂Pd =
      (1 / (q : ℝ)) ^ 2 * ∑ a : Fin q, ∑ b : Fin q, (1 + C a b) ^ d := by
    have hrew : ∀ μ, (V μ) ^ 2 = (1 / (q : ℝ)) ^ 2 *
        ∑ a : Fin q, ∑ b : Fin q, ∏ i : Fin d, (f a (μ i) * f b (μ i)) := fun μ => by
      rw [hV_eq μ, mul_pow]; congr 1; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => (Finset.prod_mul_distrib).symm
    simp_rw [hrew, integral_const_mul]; congr 1
    have hti : ∀ a b : Fin q, Integrable
        (fun μ : Fin d → Simplex (Fin q) => ∏ i : Fin d, (f a (μ i) * f b (μ i))) Pd :=
      fun a b => integrable_pi_prod_of_abs_le 4 ((hf_meas a).mul (hf_meas b)) fun x => by
        change |f a x * f b x| ≤ 4
        rw [abs_mul]
        exact (mul_le_mul (hf_abs a x) (hf_abs b x) (abs_nonneg _) (by norm_num)).trans
          (by norm_num)
    rw [integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => hti a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum Finset.univ fun b _ => hti a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (integral_pi_prod_eq_prod μm d (fun _ x => f a x * f b x)).trans
      (by simp [hfab_int a b])
  let S2 : ℝ := ∑ a : Fin q, ∑ b : Fin q, (∫ x, δ a x * δ b x ∂μm) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_upper : ∫ μ, V μ * Real.log (V μ) ∂Pd ≤ (1 / 16 : ℝ) * (((q : ℝ) * κ) ^ 2 * S2) := by
    have hle1 := integral_mul_log_le_sq_sub_one (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      hV_meas (fun μ => (potts_vertex_bounds d d hq hβ0 hβ1 μ).1)
      (fun μ => (potts_vertex_bounds d d hq hβ0 hβ1 μ).2) hV_mean
    rw [hV2_eval] at hle1
    have hdecomp : (1 / (q : ℝ)) ^ 2 * (∑ a : Fin q, ∑ b : Fin q, (1 + C a b) ^ d) - 1 =
        (1 / (q : ℝ)) ^ 2 * ∑ a : Fin q, ∑ b : Fin q, ((1 + C a b) ^ d - 1 - (d : ℝ) * C a b) := by
      have h1 : (∑ _a : Fin q, ∑ _b : Fin q, (1 : ℝ)) = (q : ℝ) ^ 2 := by simp [sq]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, hC_sum0, mul_zero, sub_zero]
      field_simp [hqR.ne']
    have hrem : ∑ a : Fin q, ∑ b : Fin q, ((1 + C a b) ^ d - 1 - (d : ℝ) * C a b) ≤
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 1 / (4 * (d : ℝ))) ^ (d - 2) *
          ∑ a : Fin q, ∑ b : Fin q, (C a b) ^ 2 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      linarith [(le_abs_self _).trans (abs_one_add_pow_sub_le hd (hC_abs a b))]
    have hC2_eq : ∑ a : Fin q, ∑ b : Fin q, (C a b) ^ 2 = lam ^ 2 * (((q : ℝ) * κ) ^ 2 * S2) := by
      dsimp only [S2, C]; simp_rw [hqκ_sq, mul_pow, ← Finset.mul_sum]; ring
    have hpow2 : (1 + 1 / (4 * (d : ℝ))) ^ (d - 2) ≤ 2 :=
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Nat.sub_le d 2)).trans
        (one_add_pow_le_two (by omega) (by positivity) le_rfl)
    have hq_inv : (1 / (q : ℝ)) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow, div_le_one (sq_pos_of_pos hqR)]; nlinarith
    have hcoeff : (1 / (q : ℝ)) ^ 2 *
        (((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 1 / (4 * (d : ℝ))) ^ (d - 2)) *
          lam ^ 2 ≤ 1 / 16 := by
      have h1 : ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 1 / (4 * (d : ℝ))) ^ (d - 2) ≤ (d : ℝ) ^ 2 :=
        by nlinarith [mul_le_mul_of_nonneg_left hpow2 (show 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 by
          nlinarith)]
      have h2 : (1 / (q : ℝ)) ^ 2 *
          (((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 1 / (4 * (d : ℝ))) ^ (d - 2)) ≤ (d : ℝ) ^ 2 :=
        (mul_le_mul hq_inv h1 (mul_nonneg (by nlinarith) (by positivity)) zero_le_one).trans_eq
          (one_mul _)
      calc _ ≤ (d : ℝ) ^ 2 * (1 / (4 * (d : ℝ))) ^ 2 :=
            mul_le_mul h2 (pow_le_pow_left₀ hlam0.le hlam_le 2) (sq_nonneg lam) (sq_nonneg _)
        _ = 1 / 16 := by field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
    refine hle1.trans ?_
    rw [hdecomp]
    have hmul := mul_le_mul_of_nonneg_left hrem (sq_nonneg (1 / (q : ℝ)))
    rw [hC2_eq] at hmul
    calc _ ≤ ((1 / (q : ℝ)) ^ 2 *
          (((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 1 / (4 * (d : ℝ))) ^ (d - 2)) * lam ^ 2) *
            (((q : ℝ) * κ) ^ 2 * S2) := by linarith
      _ ≤ (1 / 16 : ℝ) * (((q : ℝ) * κ) ^ 2 * S2) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg _) hS2_nn)
  have hE_lower : (1 / 4 : ℝ) * (((q : ℝ) * κ) ^ 2 * S2) ≤ ∫ p, E p * Real.log (E p) ∂P2 := by
    have hmean0 : ∫ p, (E p - 1) ∂P2 = 0 := by
      have hrew : ∀ p, E p - 1 = ((q : ℝ) * κ) * ∑ a : Fin q, δ a p.1 * δ a p.2 := fun p => by
        dsimp only [E, κ, δ]; rw [potts_edge_eq d hq hβ0]; ring
      simp_rw [hrew, integral_const_mul]
      have hti : ∀ a : Fin q,
          Integrable (fun p : Simplex (Fin q) × Simplex (Fin q) => δ a p.1 * δ a p.2) P2 :=
        fun a => integrable_of_abs_le 1
          (((hδ_meas a).comp measurable_fst).mul ((hδ_meas a).comp measurable_snd))
          fun p => abs_mul_le_one (hδ_abs a p.1) (hδ_abs a p.2)
      rw [integral_finsetSum Finset.univ fun a _ => hti a]
      have hs0 : ∑ a : Fin q, ∫ p : Simplex (Fin q) × Simplex (Fin q), δ a p.1 * δ a p.2 ∂P2 = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [integral_prod_mul (δ a) (δ a), hδ_int0 a, mul_zero]
      rw [hs0, mul_zero]
    have hsq_eq : ∫ p, (E p - 1) ^ 2 ∂P2 = ((q : ℝ) * κ) ^ 2 * S2 := by
      have hrew : ∀ p, (E p - 1) ^ 2 = ((q : ℝ) * κ) ^ 2 *
          ∑ a : Fin q, ∑ b : Fin q, (δ a p.1 * δ b p.1) * (δ a p.2 * δ b p.2) := fun p => by
        have h1 : E p - 1 = ((q : ℝ) * κ) * ∑ a : Fin q, δ a p.1 * δ a p.2 := by
          dsimp only [E, κ, δ]; rw [potts_edge_eq d hq hβ0]; ring
        rw [h1, mul_pow]; congr 1; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hrew, integral_const_mul]; congr 1
      have hti : ∀ a b : Fin q, Integrable (fun p : Simplex (Fin q) × Simplex (Fin q) =>
          (δ a p.1 * δ b p.1) * (δ a p.2 * δ b p.2)) P2 := fun a b =>
        integrable_of_abs_le 1
          ((((hδ_meas a).comp measurable_fst).mul ((hδ_meas b).comp measurable_fst)).mul
            (((hδ_meas a).comp measurable_snd).mul ((hδ_meas b).comp measurable_snd)))
          fun p => abs_mul_le_one (abs_mul_le_one (hδ_abs a p.1) (hδ_abs b p.1))
            (abs_mul_le_one (hδ_abs a p.2) (hδ_abs b p.2))
      rw [integral_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun b _ => hti a b]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum Finset.univ fun b _ => hti a b]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_prod_mul (fun x => δ a x * δ b x) (fun x => δ a x * δ b x), sq]
    have h1 := quarter_sq_le_integral_mul_log hE_meas
      (fun p => (potts_edge_bounds d hq hβ0 hβ1 p.1 p.2).1)
      (fun p => (potts_edge_bounds d hq hβ0 hβ1 p.1 p.2).2) hmean0
    rwa [hsq_eq] at h1
  unfold betheFunctionalInt
  have hmul : ((d : ℝ) / 2) * ((1 / 4 : ℝ) * (((q : ℝ) * κ) ^ 2 * S2)) ≤
      ((d : ℝ) / 2) * ∫ p, E p * Real.log (E p) ∂P2 :=
    mul_le_mul_of_nonneg_left hE_lower (by positivity)
  nlinarith [mul_nonneg (sq_nonneg ((q : ℝ) * κ)) hS2_nn]

/-- Unconditional nonnegativity `0 ≤ β_RSB(d, q)`. -/
theorem betaRSB_nonneg (d q : ℕ) : 0 ≤ betaRSB d q := by
  unfold betaRSB
  split_ifs with hne
  · obtain ⟨β, hβ⟩ := hne
    exact hβ.1.le.trans (le_csSup ⟨1, fun x hx => hx.2.1.le⟩ hβ)
  · exact le_rfl

/-- Unconditional upper bound `β_RSB(d, q) < 1` for all `d ≥ 3`, `q ≥ 2`. -/
theorem betaRSB_lt_one {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) : betaRSB d q < 1 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  let β₀ : ℝ := 1 - 1 / (8 * (d : ℝ))
  have hβ₀_lt1 : β₀ < 1 := by
    dsimp only [β₀]; linarith [show (0 : ℝ) < 1 / (8 * (d : ℝ)) by positivity]
  have hle : betaRSB d q ≤ β₀ := by
    unfold betaRSB
    split_ifs with hne
    · refine csSup_le hne fun β hβ => ?_
      by_contra hgt; push Not at hgt
      rcases hβ with ⟨_, hβ1, ν, hν, hpos⟩
      have hRS := potts_isVariationalRS_near_one (by omega) hq hgt.le hβ1.le ν hν
      rw [betheFunctional_natCast] at hRS
      linarith
    · dsimp only [β₀]
      have : 1 / (8 * (d : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
  exact hle.trans_lt hβ₀_lt1

/-- For `q ≥ 2` and `β_RSB(d, q) < β ≤ 1`, variational RS holds at `(d, β)`. -/
theorem potts_isVariationalRS_of_betaRSB_lt {d q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ : betaRSB d q < β) (hβ1 : β ≤ 1) :
    IsVariationalRS (pottsKernel d q) (d : ℝ) β := by
  rcases hβ1.eq_or_lt with rfl | hβ_lt1
  · exact potts_isVariationalRS_one d hq (d : ℝ)
  intro ν hν
  rw [betheFunctional_natCast]
  by_contra hgt; push Not at hgt
  have hβ0 : 0 < β := (betaRSB_nonneg d q).trans_lt hβ
  have hmem : β ∈ pottsRSBWitnessSet d q := ⟨hβ0, hβ_lt1, ν, hν, hgt⟩
  have hne : (pottsRSBWitnessSet d q).Nonempty := ⟨β, hmem⟩
  have hbdd : BddAbove (pottsRSBWitnessSet d q) := ⟨1, fun x hx => hx.2.1.le⟩
  have hle : β ≤ betaRSB d q := by simp only [betaRSB, hne, ↓reduceIte]; exact le_csSup hbdd hmem
  linarith

/-- High-temperature Potts regime (`d ≥ 3`, `q ≥ 2`, `β_RSB(d, q) < β < 1`): variational RS,
Condition 1 (`UniqueVariationalMaximizer`), and Condition 2 (`StrictKS`) all hold at `(d, β)`. -/
theorem potts_variational_conditions_of_betaRSB_lt {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ : betaRSB d q < β) (hβ1 : β < 1) :
    IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
      UniqueVariationalMaximizer (pottsKernel d q) d β ∧
      StrictKS (pottsKernel d q) d β := by
  let β' : ℝ := (betaRSB d q + β) / 2
  have hβ'gt : betaRSB d q < β' := by dsimp only [β']; linarith
  have hβ'lt : β' < β := by dsimp only [β']; linarith
  have hβ'0 : 0 ≤ β' := (betaRSB_nonneg d q).trans hβ'gt.le
  have hRS' : IsVariationalRS (pottsKernel d q) (d : ℝ) β' :=
    potts_isVariationalRS_of_betaRSB_lt hq hβ'gt (hβ'lt.trans hβ1).le
  exact ⟨potts_isVariationalRS_of_betaRSB_lt hq hβ hβ1.le,
    potts_variational_conditions (by omega) hq hβ'0 hβ'lt hβ1 hRS'⟩

/-- Low-temperature Potts regime (`d ≥ 3`, `q ≥ 2`, `0 < β < β_RSB(d, q)`):
`β ∈ pottsRSBWitnessSet d q`. -/
theorem potts_mem_witnessSet_of_lt_betaRSB {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ : β < betaRSB d q) :
    β ∈ pottsRSBWitnessSet d q := by
  have hne : (pottsRSBWitnessSet d q).Nonempty := by
    by_contra hemp
    have h0 : betaRSB d q = 0 := by simp only [betaRSB, hemp, ↓reduceIte]
    linarith
  have hlt : β < sSup (pottsRSBWitnessSet d q) := by simpa only [betaRSB, hne, ↓reduceIte] using hβ
  obtain ⟨β₀, hβ₀_mem, hβ₀_gt⟩ := exists_lt_of_lt_csSup hne hlt
  refine ⟨hβ0, hβ.trans (betaRSB_lt_one hd hq), ?_⟩
  by_contra hno; push Not at hno
  have hRS : IsVariationalRS (pottsKernel d q) (d : ℝ) β := fun ν hν => by
    rw [betheFunctional_natCast]; exact hno ν hν
  have hRS₀ := potts_isVariationalRS_mono (by omega) hq hβ0.le hβ₀_gt.le hβ₀_mem.2.1.le hRS
  rcases hβ₀_mem with ⟨_, _, ν₀, hν₀, hpos₀⟩
  have hle₀ := hRS₀ ν₀ hν₀
  rw [betheFunctional_natCast] at hle₀
  linarith

/-- **Unconditional Ising Kesten–Stigum lower bound**: for every `d ≥ 3`,
`(√(d - 1) - 1) / (√(d - 1) + 1) ≤ β_RSB(d, 2)`. -/
theorem ising_betaRSB_ge_ks {d : ℕ} (hd : 3 ≤ d) :
    (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) ≤ betaRSB d 2 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  let s : ℝ := Real.sqrt ((d : ℝ) - 1)
  have hs_gt1 : 1 < s := by
    dsimp only [s]; conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hs_sq : s ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  let βKS : ℝ := (s - 1) / (s + 1)
  have hβKS_lt1 : βKS < 1 := by dsimp only [βKS]; rw [div_lt_one (by linarith)]; linarith
  by_contra hlt; push Not at hlt
  have hKS := (potts_variational_conditions_of_betaRSB_lt hd (le_refl 2) hlt hβKS_lt1).2.2
  rw [strictKS_potts_iff d (le_refl 2) (div_nonneg (by linarith) (by linarith)) hβKS_lt1.le] at hKS
  have hratio : (1 - βKS) / (((2 : ℕ) : ℝ) - 1 + βKS) = 1 / s := by
    dsimp only [βKS]; push_cast
    field_simp [show s + 1 ≠ 0 by linarith, show s ≠ 0 by linarith]; ring
  rw [hratio] at hKS
  have heq1 : ((d : ℝ) - 1) * (1 / s) ^ 2 = 1 := by
    rw [div_pow, one_pow, hs_sq]; field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]
  linarith

end PottsThresholds

/-! ### 4. Proper `q`-coloring threshold bounds, regime characterizations, and asymptotics -/

section ColoringThresholds

/-- Unconditional lower bound `3 ≤ d_RSB(q)`. -/
theorem three_le_dRSB (q : ℕ) : (3 : EReal) ≤ dRSB q := by
  unfold dRSB
  refine le_sInf ?_
  rintro _ ⟨r, hr, rfl⟩
  exact EReal.coe_le_coe_iff.mpr hr.1

/-- **Proper `q`-coloring trial-law lower bound**: for `q ≥ 3` and every `k : ℕ`, the uniform
hard-field distribution `ν_hard = (1/q) ∑_a δ_{e_a}` satisfies
`(k / 2) log (q / (q - 1)) - log q ≤ ℬ_{k,0}(ν_hard)`. -/
theorem coloring_hard_witness_lower (d₀ k : ℕ) {q : ℕ} (hq : 3 ≤ q) :
    ∃ ν ∈ CavityMessageDist (fun a => ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re),
      ((k : ℝ) / 2) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ) ≤
        betheFunctionalInt (pottsKernel d₀ q) k 0 ν := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let w : Fin q → ℝ := fun _ => 1 / (q : ℝ)
  have hw_nn : ∀ _a, 0 ≤ w _a := fun _ => by positivity
  have hw_sum : ∑ a : Fin q, w a = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hqR.ne']
  let e : Fin q → Simplex (Fin q) := fun a =>
    ⟨fun b => if b = a then 1 else 0, fun b => by dsimp only; split_ifs <;> norm_num,
      by simp [Finset.sum_ite_eq']⟩
  let ν : ProbabilityMeasure (Simplex (Fin q)) := finProbMeasure w hw_nn hw_sum e
  have hν_mem : ν ∈ CavityMessageDist (fun a => ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re) :=
    fun a => by
      change ∫ m, m.1 a ∂(finProbMeasure w hw_nn hw_sum e : Measure (Simplex (Fin q))) = _
      rw [integral_finProbMeasure hw_nn hw_sum e (fun m => m.1 a)]
      dsimp only
      rw [pottsKernel_π_re d₀ (by omega) le_rfl a]
      simp only [w, e, ← Finset.mul_sum]
      have hs : ∑ i : Fin q, (if a = i then (1 : ℝ) else 0) = 1 := by simp [Finset.sum_ite_eq]
      rw [hs, mul_one]
  refine ⟨ν, hν_mem, ?_⟩
  have hq2 : 2 ≤ q := by omega
  have hE_pt : ∀ a b : Fin q, cavityEdgeFactor (pottsKernel d₀ q) 0 (e a) (e b) =
      if a = b then 0 else (q : ℝ) / ((q : ℝ) - 1) := fun a b => by
    simp only [cavityEdgeFactor, e, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pottsKernel_M_re d₀ hq2 le_rfl]
    by_cases hab : a = b <;> simp [hab]
  have hE_eval : ∫ p : Simplex (Fin q) × Simplex (Fin q),
      cavityEdgeFactor (pottsKernel d₀ q) 0 p.1 p.2 *
        Real.log (cavityEdgeFactor (pottsKernel d₀ q) 0 p.1 p.2)
      ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) =
      Real.log ((q : ℝ) / ((q : ℝ) - 1)) := by
    rw [integral_prod_finProbMeasure hw_nn hw_sum e]
    simp_rw [hE_pt, w]
    have hinner : ∀ a : Fin q, ∑ b : Fin q,
        (1 / (q : ℝ)) * (1 / (q : ℝ)) *
          ((if a = b then (0 : ℝ) else (q : ℝ) / ((q : ℝ) - 1)) *
            Real.log (if a = b then (0 : ℝ) else (q : ℝ) / ((q : ℝ) - 1))) =
        (1 / (q : ℝ)) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) := fun a => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [↓reduceIte, Real.log_zero, mul_zero, zero_add]
      rw [Finset.sum_congr rfl
          (g := fun _ => (1 / (q : ℝ)) * (1 / (q : ℝ)) *
            (((q : ℝ) / ((q : ℝ) - 1)) * Real.log ((q : ℝ) / ((q : ℝ) - 1))))
          fun b hb => by simp [(Finset.mem_erase.mp hb).1.symm],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      field_simp [hqR.ne', hqm1.ne']
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_one_div_cancel hqR.ne', one_mul]
  let g : Fin q → (Fin k → Fin q) → ℝ := fun a c =>
    (1 / (q : ℝ)) * ∏ i : Fin k, ((q : ℝ) / ((q : ℝ) - 1) * (if a = c i then 0 else 1))
  have hV_eq : ∀ c : Fin k → Fin q,
      cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)) = ∑ a : Fin q, g a c :=
    fun c => by
      unfold cavityVertexFactor
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [pottsKernel_π_re d₀ hq2 le_rfl, g, e, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pottsKernel_M_re d₀ hq2 le_rfl]
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : a = c i <;> simp [h]
  have hV_ge : (k : ℝ) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ) ≤
      ∑ c : Fin k → Fin q, (∏ i : Fin k, w (c i)) *
        (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)) *
          Real.log (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)))) := by
    have h1 : ∑ a : Fin q, ∑ c : Fin k → Fin q,
        (∏ i : Fin k, w (c i)) * (g a c * Real.log (g a c)) ≤
        ∑ c : Fin k → Fin q, (∏ i : Fin k, w (c i)) *
          (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)) *
            Real.log (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← Finset.mul_sum, hV_eq c]
      refine mul_le_mul_of_nonneg_left
        (sum_mul_log_ge Finset.univ fun a _ => mul_nonneg (by positivity)
          (Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)))
        (Finset.prod_nonneg fun i _ => hw_nn (c i))
    have hval : ∀ a : Fin q, ∑ c : Fin k → Fin q,
        (∏ i : Fin k, w (c i)) * (g a c * Real.log (g a c)) =
        (1 / (q : ℝ)) * ((k : ℝ) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ)) :=
      fun a => by
        let G : ℝ := (1 / (q : ℝ)) * ((q : ℝ) / ((q : ℝ) - 1)) ^ k
        have hG_log : Real.log G =
            (k : ℝ) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ) := by
          dsimp only [G]
          rw [Real.log_mul (by positivity) (pow_pos (div_pos hqR hqm1) k).ne', one_div,
            Real.log_inv, Real.log_pow]; ring
        have hrew : ∀ c : Fin k → Fin q,
            (∏ i : Fin k, w (c i)) * (g a c * Real.log (g a c)) =
            (∏ i : Fin k, (w (c i) * (if a = c i then 0 else 1))) * (G * Real.log G) := fun c => by
          by_cases hall : ∀ i : Fin k, a ≠ c i
          · have hgc : g a c = G := by
              dsimp only [g, G]; congr 1
              rw [Finset.prod_congr rfl (g := fun _ => (q : ℝ) / ((q : ℝ) - 1))
                fun i _ => by simp [hall i], Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hpw : ∏ i : Fin k, (w (c i) * (if a = c i then 0 else 1)) =
                ∏ i : Fin k, w (c i) := Finset.prod_congr rfl fun i _ => by simp [hall i]
            rw [hgc, hpw]
          · push Not at hall; rcases hall with ⟨i, hi⟩
            have hgc0 : g a c = 0 := by
              dsimp only [g]
              rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
            have hpw0 : ∏ j : Fin k, (w (c j) * (if a = c j then 0 else 1)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
            rw [hgc0, hpw0, zero_mul, mul_zero, zero_mul]
        simp_rw [hrew]
        rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin k) (b : Fin q) =>
          w b * (if a = b then (0 : ℝ) else 1))]
        have hsum_one : ∑ b : Fin q, w b * (if a = b then (0 : ℝ) else 1) =
            ((q : ℝ) - 1) / (q : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          simp only [↓reduceIte, mul_zero, zero_add]
          rw [Finset.sum_congr rfl (g := fun _ => 1 / (q : ℝ)) fun b hb => by
              simp [w, (Finset.mem_erase.mp hb).1.symm],
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
            mul_one_div]
        simp_rw [hsum_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hG_log]
        dsimp only [G]
        have h1 : (((q : ℝ) - 1) / (q : ℝ)) ^ k * ((q : ℝ) / ((q : ℝ) - 1)) ^ k = 1 := by
          rw [← mul_pow]; field_simp [hqR.ne', hqm1.ne']; rw [one_pow]
        linear_combination (1 / (q : ℝ)) *
          ((k : ℝ) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ)) * h1
    have hsum_val : ∑ a : Fin q, ∑ c : Fin k → Fin q,
        (∏ i : Fin k, w (c i)) * (g a c * Real.log (g a c)) =
        (k : ℝ) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ) := by
      simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_one_div_cancel hqR.ne', one_mul]
    linarith
  unfold betheFunctionalInt
  rw [hE_eval, integral_pi_finProbMeasure k hw_nn hw_sum e]
  linarith

/-- Explicit unconditional upper bound `d_RSB(q) ≤ 2 q log q + 3` for all `q ≥ 3`. -/
theorem dRSB_le_two_mul_log_add_three {q : ℕ} (hq : 3 ≤ q) :
    dRSB q ≤ ((2 * (q : ℝ) * Real.log (q : ℝ) + 3 : ℝ) : EReal) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlog_ge : 1 / (q : ℝ) ≤ Real.log ((q : ℝ) / ((q : ℝ) - 1)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hqm1 hqR)
    rw [show Real.log (((q : ℝ) - 1) / (q : ℝ)) = -Real.log ((q : ℝ) / ((q : ℝ) - 1)) by
      rw [← Real.log_inv, inv_div]] at h1
    have hsub : ((q : ℝ) - 1) / (q : ℝ) - 1 = -(1 / (q : ℝ)) := by field_simp [hqR.ne']; ring
    linarith
  let k : ℕ := max 3 (Nat.floor (2 * (q : ℝ) * Real.log (q : ℝ)) + 1)
  have hk3 : 3 ≤ k := le_max_left 3 _
  have hk_gt : 2 * (q : ℝ) * Real.log (q : ℝ) < (k : ℝ) := by
    have h3 : ((Nat.floor (2 * (q : ℝ) * Real.log (q : ℝ)) + 1 : ℕ) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (le_max_right 3 _)
    push_cast at h3; linarith [Nat.lt_floor_add_one (2 * (q : ℝ) * Real.log (q : ℝ))]
  have hk_le : (k : ℝ) ≤ 2 * (q : ℝ) * Real.log (q : ℝ) + 3 := by
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
    rcases le_or_gt 3 (Nat.floor (2 * (q : ℝ) * Real.log (q : ℝ)) + 1) with h | h
    · rw [show k = Nat.floor (2 * (q : ℝ) * Real.log (q : ℝ)) + 1 from max_eq_right h]; push_cast
      linarith [Nat.floor_le (mul_nonneg (mul_nonneg zero_le_two hqR.le) hlog_nn)]
    · rw [show k = 3 from max_eq_left h.le]; push_cast; nlinarith
  obtain ⟨ν, hν, hle⟩ := coloring_hard_witness_lower 3 k hq
  have hpos : 0 < betheFunctional (pottsKernel 3 q) (k : ℝ) 0 ν := by
    rw [betheFunctional_natCast]
    have h1 := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    have h2 : Real.log (q : ℝ) < ((k : ℝ) / 2) * (1 / (q : ℝ)) := by
      rw [mul_one_div, lt_div_iff₀ hqR]; linarith
    linarith
  have hle_rsb : dRSB q ≤ ((k : ℝ) : EReal) :=
    sInf_le ⟨(k : ℝ), ⟨Nat.cast_le.mpr hk3, ν, hν, hpos⟩, rfl⟩
  exact hle_rsb.trans (EReal.coe_le_coe_iff.mpr hk_le)

/-- Unconditional finiteness `d_RSB(q) < ⊤` for all `q ≥ 3`. -/
theorem dRSB_lt_top {q : ℕ} (hq : 3 ≤ q) : dRSB q < ⊤ :=
  (dRSB_le_two_mul_log_add_three hq).trans_lt (EReal.coe_lt_top _)

/-- **Section 4.5 coloring asymptotic upper bound**: for every `ε > 0`, for all sufficiently large
`q`, `d_RSB(q) ≤ (2 + ε) * q * log q`. -/
theorem dRSB_upper_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      dRSB q ≤ (((2 + ε) * (q : ℝ) * Real.log (q : ℝ) : ℝ) : EReal) := by
  let Q : ℕ := max 3 (max (Nat.ceil (3 / ε) + 1) (Nat.ceil (Real.exp 1) + 1))
  refine ⟨Q, fun q hq => ?_⟩
  have hq3 : 3 ≤ q := (le_max_left 3 _).trans hq
  have hq_eps : 3 / ε < (q : ℝ) := by
    have h3 : ((Nat.ceil (3 / ε) + 1 : ℕ) : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right 3 _).trans hq))
    push_cast at h3; linarith [Nat.le_ceil (3 / ε)]
  have hq_exp : Real.exp 1 < (q : ℝ) := by
    have h3 : ((Nat.ceil (Real.exp 1) + 1 : ℕ) : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right 3 _).trans hq))
    push_cast at h3; linarith [Nat.le_ceil (Real.exp 1)]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hq_exp.le
  refine (dRSB_le_two_mul_log_add_three hq3).trans (EReal.coe_le_coe_iff.mpr ?_)
  have h3le : 3 ≤ ε * (q : ℝ) := by have := (div_lt_iff₀ hε).mp hq_eps; linarith
  nlinarith

/-- For `3 ≤ r` and `(r : EReal) < d_RSB(q)`, variational RS holds at `(r, 0)`. -/
theorem coloring_isVariationalRS_of_lt_dRSB {q : ℕ} {r : ℝ}
    (hr3 : 3 ≤ r) (hr : (r : EReal) < dRSB q) :
    IsVariationalRS (pottsKernel 3 q) r 0 := by
  intro ν hν
  by_contra hgt; push Not at hgt
  have hmem : r ∈ coloringRSBWitnessSet q := ⟨hr3, ν, hν, hgt⟩
  have hle : dRSB q ≤ (r : EReal) := sInf_le ⟨r, hmem, rfl⟩
  exact not_le_of_gt hr hle

/-- Sub-threshold proper `q`-coloring regime (`q ≥ 3`, `d ≥ 3`, `d < d_RSB(q)`):
there exists real `r > d` with `IsVariationalRS (pottsKernel 3 q) r 0`, and variational RS,
Condition 1 (`UniqueVariationalMaximizer`), and Condition 2 (`StrictKS`) all hold at `(d, 0)`. -/
theorem coloring_variational_conditions_of_lt_dRSB {q d : ℕ} (hq : 3 ≤ q) (hd : 3 ≤ d)
    (hd_lt : ((d : ℝ) : EReal) < dRSB q) :
    (∃ r : ℝ, (d : ℝ) < r ∧ IsVariationalRS (pottsKernel 3 q) r 0) ∧
      IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
      UniqueVariationalMaximizer (pottsKernel d q) d 0 ∧
      StrictKS (pottsKernel d q) d 0 := by
  have htop : dRSB q ≠ ⊤ := (dRSB_lt_top hq).ne
  have hbot : dRSB q ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 3) (three_le_dRSB q)).ne'
  have hcoe : (((dRSB q).toReal : ℝ) : EReal) = dRSB q := EReal.coe_toReal htop hbot
  have hd_lt_real : (d : ℝ) < (dRSB q).toReal := by
    rw [← EReal.coe_lt_coe_iff, hcoe]; exact hd_lt
  let r : ℝ := ((d : ℝ) + (dRSB q).toReal) / 2
  have hdr : (d : ℝ) < r := by dsimp only [r]; linarith
  have hr_lt : (r : EReal) < dRSB q := by
    rw [← hcoe, EReal.coe_lt_coe_iff]; dsimp only [r]; linarith
  have hr3 : 3 ≤ r := (Nat.cast_le.mpr hd).trans hdr.le
  have hRS_r : IsVariationalRS (pottsKernel 3 q) r 0 :=
    coloring_isVariationalRS_of_lt_dRSB hr3 hr_lt
  have hRS_d : IsVariationalRS (pottsKernel d q) (d : ℝ) 0 :=
    (pottsKernel_isVariationalRS_iff d 3 q (d : ℝ) 0).mpr
      (coloring_isVariationalRS_antitone 3 (by omega)
        (by have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith) hdr.le hRS_r)
  exact ⟨⟨r, hdr, hRS_r⟩, hRS_d,
    coloring_variational_conditions 3 (by omega) (by omega) hdr hRS_r⟩

/-- Super-threshold proper `q`-coloring regime (`q ≥ 3`, `d_RSB(q) < r`):
`r ∈ coloringRSBWitnessSet q`. -/
theorem coloring_mem_witnessSet_of_dRSB_lt {q : ℕ} (hq : 3 ≤ q) {r : ℝ}
    (hr : dRSB q < (r : EReal)) :
    r ∈ coloringRSBWitnessSet q := by
  rw [dRSB, sInf_lt_iff] at hr
  rcases hr with ⟨_, ⟨r₀, hr₀_mem, rfl⟩, hr₀_lt⟩
  have hr₀_lt' : r₀ < r := EReal.coe_lt_coe_iff.mp hr₀_lt
  refine ⟨hr₀_mem.1.trans hr₀_lt'.le, ?_⟩
  by_contra hno; push Not at hno
  have hRS : IsVariationalRS (pottsKernel 3 q) r 0 := hno
  have hRS₀ := coloring_isVariationalRS_antitone 3 (by omega) (by linarith [hr₀_mem.1])
    hr₀_lt'.le hRS
  rcases hr₀_mem with ⟨_, ν₀, hν₀, hpos₀⟩
  linarith [hRS₀ ν₀ hν₀]

end ColoringThresholds

end Papers.arxiv_2610_40510
