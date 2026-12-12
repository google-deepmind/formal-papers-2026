module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.HardcoreFiniteGraph
public import Papers.arxiv_2610_40510.VariationalBridges
public import Papers.arxiv_2610_40510.HardcoreCavityBP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulant `0⁺` Expansion and Hoeffding Orthogonal Decomposition

Formalizes the first two analytical building blocks for Lemma 4.11
(`lem:hc-pointwise-rs-free-energy`) in Section 4.1 of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):
- `0⁺` cumulant limit and right derivative of `hardcoreFracFunctional d α m (hcMsgToReal η)`;
- general Hoeffding orthogonal decomposition `hcCondAvg` / `hcHoeffdingA` on compact product
  probability spaces (continuity, tower property, Möbius inversion, orthogonality, `L²` Pythagorean
  identity, and permutation invariance).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Elementary Taylor Bounds & Cumulant `0⁺` Expansion -/

section CumulantExpansion

/-- Cubic Taylor remainder bound for `Real.exp` on `[-1, 1]`:
`|e^x - (1 + x + x² / 2)| ≤ (1 / 2) * |x|^3`. -/
private lemma abs_exp_sub_quad_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ (1 / 2) * |x| ^ 3 := by
  have hx1 : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx
  have hexp_lt3 : ∀ t ≤ (1 : ℝ), Real.exp t ≤ 3 := fun t ht =>
    (Real.exp_le_exp.mpr ht).trans (by linarith [Real.exp_one_lt_d9])
  -- If `f(0) = 0` and `f' ≥ 0` on `[-1, 1]`, then `f ≥ 0` on `[0, 1]` and `f ≤ 0` on `[-1, 0]`.
  have hmono_sign : ∀ (f f' : ℝ → ℝ), (∀ t, HasDerivAt f (f' t) t) → f 0 = 0 →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f' t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 0, f t ≤ 0) := by
    intro f f' hf hf0 hnn
    have hmono : MonotoneOn f (Set.Icc (-1 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1)
        (fun t _ => (hf t).continuousAt.continuousWithinAt)
        (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hf t).deriv]; exact hnn t (interior_subset ht))
    exact ⟨fun t ht => hf0 ▸ hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1,
      fun t ht => hf0 ▸ hmono ⟨ht.1, by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ ht.2⟩
  -- `g2(t) = e^t - (1 + t + t^2 / 2)` satisfies `g2 ≥ 0` on `[0, 1]` and `g2 ≤ 0` on `[-1, 0]`.
  let g0 (t : ℝ) := Real.exp t - 1
  let g1 (t : ℝ) := Real.exp t - (1 + t)
  let g2 (t : ℝ) := Real.exp t - (1 + t + t ^ 2 / 2)
  have hg0 : (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g0 t) ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 0, g0 t ≤ 0) :=
    hmono_sign g0 Real.exp (fun t => by simpa [g0] using (Real.hasDerivAt_exp t).sub_const 1)
      (by simp [g0]) (fun t _ => (Real.exp_pos t).le)
  have hg1_deriv : ∀ s, HasDerivAt g1 (g0 s) s := fun s =>
    ((Real.hasDerivAt_exp s).sub
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s))).congr_deriv
      (by dsimp only [g0]; ring)
  have hg1_pos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g1 t := fun t ht => by
    rcases le_total 0 t with h0 | h0
    · have hmono : MonotoneOn g1 (Set.Icc (0 : ℝ) 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun s _ => (hg1_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hg1_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [(hg1_deriv s).deriv]; exact hg0.1 s (interior_subset hs))
      have h0eq : g1 0 = 0 := by simp [g1]
      exact h0eq ▸ hmono ⟨le_rfl, zero_le_one⟩ ⟨h0, ht.2⟩ h0
    · have hanti : AntitoneOn g1 (Set.Icc (-1 : ℝ) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
          (fun s _ => (hg1_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hg1_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [(hg1_deriv s).deriv]; exact hg0.2 s (interior_subset hs))
      have h0eq : g1 0 = 0 := by simp [g1]
      exact h0eq ▸ hanti ⟨ht.1, h0⟩ ⟨by norm_num, le_rfl⟩ h0
  have hg2 : (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g2 t) ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 0, g2 t ≤ 0) :=
    hmono_sign g2 g1 (fun t =>
      ((Real.hasDerivAt_exp t).sub
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by dsimp only [g1]; ring))
      (by simp [g2]) hg1_pos
  -- `h2(t) = 1 + t + t^2 / 2 + t^3 / 2 - e^t` has `h2'''(t) = 3 - e^t ≥ 0` on `[-1, 1]`.
  let h0 (t : ℝ) := 1 + 3 * t - Real.exp t
  let h1 (t : ℝ) := 1 + t + 3 * t ^ 2 / 2 - Real.exp t
  let h2 (t : ℝ) := 1 + t + t ^ 2 / 2 + t ^ 3 / 2 - Real.exp t
  have hh0 : (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h0 t) ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 0, h0 t ≤ 0) :=
    hmono_sign h0 (fun t => 3 - Real.exp t) (fun t =>
      (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul 3)).sub
        (Real.hasDerivAt_exp t)).congr_deriv (by ring))
      (by simp [h0]) (fun t ht => by linarith [hexp_lt3 t ht.2])
  have hh1_deriv : ∀ s, HasDerivAt h1 (h0 s) s := fun s =>
    ((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).add
      (((hasDerivAt_pow 2 s).const_mul 3).div_const 2)).sub
      (Real.hasDerivAt_exp s)).congr_deriv (by dsimp only [h0]; ring)
  have hh1_pos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ h1 t := fun t ht => by
    rcases le_total 0 t with h0t | h0t
    · have hmono : MonotoneOn h1 (Set.Icc (0 : ℝ) 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun s _ => (hh1_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hh1_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [(hh1_deriv s).deriv]; exact hh0.1 s (interior_subset hs))
      have h0eq : h1 0 = 0 := by simp [h1]
      exact h0eq ▸ hmono ⟨le_rfl, zero_le_one⟩ ⟨h0t, ht.2⟩ h0t
    · have hanti : AntitoneOn h1 (Set.Icc (-1 : ℝ) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
          (fun s _ => (hh1_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hh1_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [(hh1_deriv s).deriv]; exact hh0.2 s (interior_subset hs))
      have h0eq : h1 0 = 0 := by simp [h1]
      exact h0eq ▸ hanti ⟨ht.1, h0t⟩ ⟨by norm_num, le_rfl⟩ h0t
  have hh2 : (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h2 t) ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 0, h2 t ≤ 0) :=
    hmono_sign h2 h1 (fun t =>
      (((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 2)).sub
        (Real.hasDerivAt_exp t)).congr_deriv (by dsimp only [h1]; ring))
      (by simp [h2]) hh1_pos
  rcases le_total 0 x with hx0 | hx0
  · have hlo : 0 ≤ g2 x := hg2.1 x ⟨hx0, hx1.2⟩
    have hhi : 0 ≤ h2 x := hh2.1 x ⟨hx0, hx1.2⟩
    dsimp only [g2, h2] at hlo hhi
    rw [abs_of_nonneg hlo, abs_of_nonneg hx0]; linarith
  · have hhi : g2 x ≤ 0 := hg2.2 x ⟨hx1.1, hx0⟩
    have hlo : h2 x ≤ 0 := hh2.2 x ⟨hx1.1, hx0⟩
    dsimp only [g2, h2] at hlo hhi
    rw [abs_of_nonpos hhi, abs_of_nonpos hx0]; ring_nf at hlo ⊢; linarith

/-- Quadratic error bound for `Real.log (1 + u)` on `[-1/2, 1/2]`:
`|log(1 + u) - u| ≤ 2 * u²`. -/
private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu1 : -1 / 2 ≤ u ∧ u ≤ 1 / 2 := by
    have := abs_le.mp hu; exact ⟨by linarith, this.2⟩
  have h1u : 1 / 2 ≤ 1 + u := by linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have hupper : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos h1u_pos; linarith
  have hlower : u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
    have hinv := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1u_pos)
    rw [one_div, Real.log_inv] at hinv
    have hrew : u - (1 - (1 + u)⁻¹) = u ^ 2 / (1 + u) := by
      field_simp [h1u_pos.ne']; ring
    have hdiv : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ h1u_pos]; nlinarith [sq_nonneg u]
    linarith
  rw [abs_of_nonpos (by linarith)]; linarith

/-- Quantitative small-`m` remainder estimate for the cumulant `0⁺` expansion. -/
private lemma cumulant_zero_right_quant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : Measurable X) (hX_pos : ∀ ω, 0 < X ω)
    {B : ℝ} (hB_ge1 : 1 ≤ B)
    (hY_bd : ∀ ω, |Real.log (X ω) - ∫ ω', Real.log (X ω') ∂μ| ≤ B)
    (hlog_int : Integrable (fun ω => Real.log (X ω)) μ)
    {m : ℝ} (hm : 0 < m)
    (hmm0 : m ≤ min (1 / B) (1 / (2 * (B ^ 2 / 2 + B ^ 3 / 2 + 1)))) :
    let μY := ∫ ω, Real.log (X ω) ∂μ
    let varY := ∫ ω, (Real.log (X ω) - μY) ^ 2 ∂μ
    |((1 / m) * Real.log (∫ ω, (X ω) ^ m ∂μ) - μY) / m - (1 / 2) * varY| ≤
      (B ^ 3 + 2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2) * m := by
  intro μY varY
  have hB_pos : 0 < B := by linarith
  let Y (ω : Ω) : ℝ := Real.log (X ω) - μY
  have hY_int : Integrable Y μ := hlog_int.sub (integrable_const μY)
  have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
    dsimp only [Y, μY]
    rw [integral_sub hlog_int (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hY2_int : Integrable (fun ω => (Y ω) ^ 2) μ :=
    Integrable.of_bound ((hXm.log.sub measurable_const).pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd ω) 2)
  have hvar_bd : 0 ≤ varY ∧ varY ≤ B ^ 2 := by
    refine ⟨integral_nonneg fun ω => sq_nonneg _, ?_⟩
    calc varY = ∫ ω, (Y ω) ^ 2 ∂μ := rfl
      _ ≤ ∫ _ω : Ω, B ^ 2 ∂μ := integral_mono hY2_int (integrable_const _) fun ω => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd ω) 2
      _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hmB : m * B ≤ 1 := (le_div_iff₀ hB_pos).mp (hmm0.trans (min_le_left _ _))
  have hm_le1 : m ≤ 1 := by nlinarith
  have hXpow : ∀ ω, (X ω) ^ m = Real.exp (m * μY) * Real.exp (m * Y ω) := fun ω => by
    rw [Real.rpow_def_of_pos (hX_pos ω), ← Real.exp_add]
    congr 1; dsimp only [Y]; ring
  have hexp_int : Integrable (fun ω => Real.exp (m * Y ω)) μ :=
    Integrable.of_bound
      ((measurable_const.mul (hXm.log.sub measurable_const)).exp).aestronglyMeasurable
      (Real.exp 1)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_of_pos hm]
          exact (mul_le_mul_of_nonneg_left (hY_bd ω) hm.le).trans hmB)))
  have hRem : ∀ ω, |Real.exp (m * Y ω) - (1 + m * Y ω + (m * Y ω) ^ 2 / 2)| ≤
      (1 / 2) * B ^ 3 * m ^ 3 := fun ω => by
    have hmY : |m * Y ω| ≤ 1 := by
      rw [abs_mul, abs_of_pos hm]
      exact (mul_le_mul_of_nonneg_left (hY_bd ω) hm.le).trans hmB
    calc |Real.exp (m * Y ω) - (1 + m * Y ω + (m * Y ω) ^ 2 / 2)|
        ≤ (1 / 2) * |m * Y ω| ^ 3 := abs_exp_sub_quad_le hmY
      _ = (1 / 2) * (m ^ 3 * |Y ω| ^ 3) := by rw [abs_mul, abs_of_pos hm, mul_pow]
      _ ≤ (1 / 2) * (m ^ 3 * B ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hY_bd ω) 3) (by positivity)) (by norm_num)
      _ = (1 / 2) * B ^ 3 * m ^ 3 := by ring
  let poly (ω : Ω) : ℝ := 1 + m * Y ω + (m * Y ω) ^ 2 / 2
  have h1_int : Integrable (fun ω => 1 + m * Y ω) μ :=
    (integrable_const (1 : ℝ)).add (hY_int.const_mul m)
  have h2_int : Integrable (fun ω => (m * Y ω) ^ 2 / 2) μ :=
    (hY2_int.const_mul (m ^ 2 / 2)).congr (ae_of_all _ fun ω => by ring)
  have hpoly_int : Integrable poly μ := h1_int.add h2_int
  have hpoly_eval : ∫ ω, poly ω ∂μ = 1 + (m ^ 2 / 2) * varY := by
    have hsq_eq : (fun ω => (m * Y ω) ^ 2 / 2) = fun ω => (m ^ 2 / 2) * (Y ω) ^ 2 :=
      funext fun ω => by ring
    dsimp only [poly]
    rw [integral_add h1_int h2_int,
      integral_add (integrable_const (1 : ℝ)) (hY_int.const_mul m),
      integral_const, probReal_univ, one_smul, integral_const_mul, hY_mean, mul_zero,
      add_zero, hsq_eq, integral_const_mul]
  let u : ℝ := (∫ ω, Real.exp (m * Y ω) ∂μ) - 1
  have hu_diff : |u - (m ^ 2 / 2) * varY| ≤ (1 / 2) * B ^ 3 * m ^ 3 := by
    have hrew : u - (m ^ 2 / 2) * varY = ∫ ω, (Real.exp (m * Y ω) - poly ω) ∂μ := by
      rw [integral_sub hexp_int hpoly_int, hpoly_eval]; dsimp only [u]; ring
    rw [hrew]
    calc |∫ ω, (Real.exp (m * Y ω) - poly ω) ∂μ|
        ≤ ∫ ω, |Real.exp (m * Y ω) - poly ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω : Ω, ((1 / 2) * B ^ 3 * m ^ 3) ∂μ :=
          integral_mono (hexp_int.sub hpoly_int).abs (integrable_const _) hRem
      _ = (1 / 2) * B ^ 3 * m ^ 3 := by rw [integral_const, probReal_univ, one_smul]
  have hu_bd : |u| ≤ (B ^ 2 / 2 + B ^ 3 / 2) * m ^ 2 := by
    have h1 : |(m ^ 2 / 2) * varY| ≤ (B ^ 2 / 2) * m ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) hvar_bd.1)]
      nlinarith [hvar_bd.2]
    have h2 : (1 / 2) * B ^ 3 * m ^ 3 ≤ (B ^ 3 / 2) * m ^ 2 := by
      have hm3 : m ^ 3 ≤ m ^ 2 := by nlinarith
      nlinarith [pow_nonneg hB_pos.le 3]
    have htri := abs_sub_le u ((m ^ 2 / 2) * varY) 0
    rw [sub_zero, sub_zero] at htri
    linarith
  have hu_half : |u| ≤ 1 / 2 := by
    have hm2 : m ≤ 1 / (2 * (B ^ 2 / 2 + B ^ 3 / 2 + 1)) := hmm0.trans (min_le_right _ _)
    have hden : 0 < 2 * (B ^ 2 / 2 + B ^ 3 / 2 + 1) := by positivity
    have hprod : m * (2 * (B ^ 2 / 2 + B ^ 3 / 2 + 1)) ≤ 1 := (le_div_iff₀ hden).mp hm2
    have hm_sq : m ^ 2 ≤ m := by nlinarith
    calc |u| ≤ (B ^ 2 / 2 + B ^ 3 / 2) * m ^ 2 := hu_bd
      _ ≤ (B ^ 2 / 2 + B ^ 3 / 2 + 1) * m := by nlinarith
      _ ≤ 1 / 2 := by linarith
  have hlog_u : |Real.log (1 + u) - u| ≤ 2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2 * m ^ 4 := by
    refine (abs_log_one_add_sub_le hu_half).trans ?_
    have hsq : u ^ 2 ≤ ((B ^ 2 / 2 + B ^ 3 / 2) * m ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_bd 2
    nlinarith
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu_half).1]
  have hlog_eq : (1 / m) * Real.log (∫ ω, (X ω) ^ m ∂μ) - μY = (1 / m) * Real.log (1 + u) := by
    have hI : ∫ ω, (X ω) ^ m ∂μ = Real.exp (m * μY) * (1 + u) := by
      simp_rw [hXpow]; rw [integral_const_mul]; dsimp only [u]; ring
    rw [hI, Real.log_mul (Real.exp_pos _).ne' h1u_pos.ne', Real.log_exp]
    field_simp [hm.ne']
    ring
  rw [hlog_eq]
  have hdiv_eq : ((1 / m) * Real.log (1 + u)) / m - (1 / 2) * varY =
      (Real.log (1 + u) - (m ^ 2 / 2) * varY) / m ^ 2 := by
    field_simp [hm.ne']
  rw [hdiv_eq, abs_div, abs_of_pos (pow_pos hm 2)]
  have hm4 : m ^ 4 ≤ m ^ 3 := by
    calc m ^ 4 = m * m ^ 3 := by ring
      _ ≤ 1 * m ^ 3 := mul_le_mul_of_nonneg_right hm_le1 (pow_nonneg hm.le 3)
      _ = m ^ 3 := one_mul _
  have hnum_bd : |Real.log (1 + u) - (m ^ 2 / 2) * varY| ≤
      (B ^ 3 + 2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2) * m ^ 3 := by
    have htri := abs_sub_le (Real.log (1 + u)) u ((m ^ 2 / 2) * varY)
    have hterm1 : 2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2 * m ^ 4 ≤
        2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2 * m ^ 3 :=
      mul_le_mul_of_nonneg_left hm4 (by positivity)
    have hterm2 : (1 / 2) * B ^ 3 * m ^ 3 ≤ B ^ 3 * m ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hB_pos.le 3]) (pow_nonneg hm.le 3)
    have hsum : 2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2 * m ^ 3 + B ^ 3 * m ^ 3 =
        (B ^ 3 + 2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2) * m ^ 3 := by ring
    linarith
  rw [div_le_iff₀ (pow_pos hm 2)]
  calc |Real.log (1 + u) - (m ^ 2 / 2) * varY|
      ≤ (B ^ 3 + 2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2) * m ^ 3 := hnum_bd
    _ = (B ^ 3 + 2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2) * m * m ^ 2 := by ring

/-- Cumulant `0⁺` expansion on a probability space for any measurable bounded positive `X`:
1. `(1 / m) * log (∫ X^m dμ) → ∫ log X dμ` as `m → 0⁺`;
2. `((1 / m) * log (∫ X^m dμ) - ∫ log X dμ) / m → (1 / 2) * Var_μ(log X)` as `m → 0⁺`. -/
theorem cumulant_zero_right_expansion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : Measurable X) {c C : ℝ} (hc : 0 < c)
    (hX_bd : ∀ ω, c ≤ X ω ∧ X ω ≤ C) :
    let μY := ∫ ω, Real.log (X ω) ∂μ
    let varY := ∫ ω, (Real.log (X ω) - μY) ^ 2 ∂μ
    Tendsto (fun m : ℝ => (1 / m) * Real.log (∫ ω, (X ω) ^ m ∂μ)) (𝓝[>] 0) (𝓝 μY) ∧
    Tendsto (fun m : ℝ => ((1 / m) * Real.log (∫ ω, (X ω) ^ m ∂μ) - μY) / m)
      (𝓝[>] 0) (𝓝 ((1 / 2) * varY)) := by
  intro μY varY
  have hX_pos : ∀ ω, 0 < X ω := fun ω => lt_of_lt_of_le hc (hX_bd ω).1
  have hlog_bd : ∀ ω, |Real.log (X ω)| ≤ max |Real.log c| |Real.log C| := fun ω => by
    have h1 : Real.log c ≤ Real.log (X ω) := Real.log_le_log hc (hX_bd ω).1
    have h2 : Real.log (X ω) ≤ Real.log C := Real.log_le_log (hX_pos ω) (hX_bd ω).2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
      by linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩
  have hlog_int : Integrable (fun ω => Real.log (X ω)) μ :=
    Integrable.of_bound (hXm.log).aestronglyMeasurable (max |Real.log c| |Real.log C|)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hlog_bd ω)
  let B : ℝ := max |Real.log c| |Real.log C| + |μY| + 1
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]
    linarith [abs_nonneg μY, le_max_left |Real.log c| |Real.log C|, abs_nonneg (Real.log c)]
  have hB_pos : 0 < B := by linarith
  have hY_bd : ∀ ω, |Real.log (X ω) - μY| ≤ B := fun ω => by
    dsimp only [B]; exact (abs_sub _ _).trans (by linarith [hlog_bd ω])
  let K : ℝ := B ^ 3 + 2 * (B ^ 2 / 2 + B ^ 3 / 2) ^ 2
  let m₀ : ℝ := min (1 / B) (1 / (2 * (B ^ 2 / 2 + B ^ 3 / 2 + 1)))
  have hm₀_pos : 0 < m₀ := lt_min (by positivity) (by positivity)
  have hslope : Tendsto (fun m : ℝ => ((1 / m) * Real.log (∫ ω, (X ω) ^ m ∂μ) - μY) / m)
      (𝓝[>] 0) (𝓝 ((1 / 2) * varY)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hKpos : 0 < K + 1 := by dsimp only [K]; positivity
    filter_upwards [Ioo_mem_nhdsGT (lt_min hm₀_pos (div_pos hε hKpos))] with m hm
    rw [Real.dist_eq]
    calc |((1 / m) * Real.log (∫ ω, (X ω) ^ m ∂μ) - μY) / m - (1 / 2) * varY|
        ≤ K * m :=
          cumulant_zero_right_quant hXm hX_pos hB_ge1 hY_bd hlog_int hm.1
            (hm.2.le.trans (min_le_left _ _))
      _ < (K + 1) * (ε / (K + 1)) := by
          have h1 : m < ε / (K + 1) := hm.2.trans_le (min_le_right _ _)
          nlinarith [hm.1, show 0 ≤ K by dsimp only [K]; positivity]
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
  have hlim : Tendsto (fun m : ℝ => (1 / m) * Real.log (∫ ω, (X ω) ^ m ∂μ))
      (𝓝[>] 0) (𝓝 μY) := by
    have hmul : Tendsto (fun m : ℝ =>
        (((1 / m) * Real.log (∫ ω, (X ω) ^ m ∂μ) - μY) / m) * m + μY)
        (𝓝[>] 0) (𝓝 (((1 / 2) * varY) * 0 + μY)) :=
      (hslope.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
    simp only [mul_zero, zero_add] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
    rw [div_mul_cancel₀ _ hm.ne', sub_add_cancel]
  exact ⟨hlim, hslope⟩

/-- Helper identifying the product of pushforward measures with the pushforward of the product. -/
private lemma measure_pi_map_val {d : ℕ} {lam : ℝ}
    (η : ProbabilityMeasure (hcMsgInterval d lam)) :
    Measure.pi (fun _ : Fin d => (hcMsgToReal η : Measure ℝ)) =
      (Measure.pi (fun _ : Fin d => (η : Measure (hcMsgInterval d lam)))).map
        (fun q i => (q i).1) := by
  have hm : Measurable (fun q : Fin d → hcMsgInterval d lam => fun i => (q i).1) :=
    measurable_pi_iff.mpr fun i => continuous_subtype_val.measurable.comp (measurable_pi_apply i)
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : Fin d → hcMsgInterval d lam => fun i => (q i).1) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (Subtype.val : hcMsgInterval d lam → ℝ) ⁻¹' s i) := by
    ext q; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hcMsgToReal, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply continuous_subtype_val.measurable (hs i)]

/-- `0⁺` limit and right derivative of `hardcoreFracFunctional d α m (hcMsgToReal η)`. -/
theorem hardcoreFracFunctional_zero_right {d : ℕ} {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (η : ProbabilityMeasure (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re)) :
    let I := hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re
    let μd := Measure.pi (fun _ : Fin d => (η : Measure I))
    let μ2 := (η : Measure I).prod (η : Measure I)
    let fV (q : Fin d → I) := Real.log (hardcoreBPVertex d α (fun i => (q i).1))
    let fE (p : I × I) := Real.log (hardcoreBPEdge p.1.1 p.2.1)
    let varV := ∫ q, (fV q - ∫ r, fV r ∂μd) ^ 2 ∂μd
    let varE := ∫ p, (fE p - ∫ r, fE r ∂μ2) ^ 2 ∂μ2
    Tendsto (fun m : ℝ => hardcoreFracFunctional d α m (hcMsgToReal η))
      (𝓝[>] 0) (𝓝 (hcBPEnergy d α η)) ∧
    Tendsto (fun m : ℝ => (hardcoreFracFunctional d α m (hcMsgToReal η) - hcBPEnergy d α η) / m)
      (𝓝[>] 0) (𝓝 ((1 / 2) * (varV - ((d : ℝ) / 2) * varE))) := by
  intro I μd μ2 fV fE varV varE
  have hlam : 0 < (hardcoreFugacity d (α : ℂ)).re := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + (hardcoreFugacity d (α : ℂ)).re := by linarith
  have hV_cont : Continuous (fun q : Fin d → I => hardcoreBPVertex d α (fun i => (q i).1)) := by
    unfold hardcoreBPVertex; fun_prop
  have hE_cont : Continuous (fun p : I × I => hardcoreBPEdge p.1.1 p.2.1) := by
    unfold hardcoreBPEdge; fun_prop
  obtain ⟨hV_lim, hV_slope⟩ := cumulant_zero_right_expansion (μ := μd) hV_cont.measurable
    zero_lt_one (fun q => hardcoreBPVertex_bounds hα hα2 (fun i => (q i).2))
  obtain ⟨hE_lim, hE_slope⟩ := cumulant_zero_right_expansion (μ := μ2) hE_cont.measurable
    (by positivity : (0 : ℝ) < 1 / (1 + (hardcoreFugacity d (α : ℂ)).re))
    (fun p => hardcoreBPEdge_bounds hlam p.1.2 p.2.2)
  have hfrac_eq : ∀ m : ℝ, 0 < m →
      hardcoreFracFunctional d α m (hcMsgToReal η) =
      (1 / m) * Real.log (∫ q : Fin d → I, (hardcoreBPVertex d α (fun i => (q i).1)) ^ m ∂μd) -
        ((d : ℝ) / 2) *
          ((1 / m) * Real.log (∫ p : I × I, (hardcoreBPEdge p.1.1 p.2.1) ^ m ∂μ2)) := by
    intro m hm
    have hV_eq : (∫ q : Fin d → ℝ, (hardcoreBPVertex d α q) ^ m
          ∂Measure.pi (fun _ : Fin d => (hcMsgToReal η : Measure ℝ))) =
        ∫ q : Fin d → I, (hardcoreBPVertex d α (fun i => (q i).1)) ^ m ∂μd := by
      rw [measure_pi_map_val]
      have hm_val : Measurable (fun q : Fin d → I => fun i => (q i).1) :=
        measurable_pi_iff.mpr fun i =>
          continuous_subtype_val.measurable.comp (measurable_pi_apply i)
      have hf_meas : AEStronglyMeasurable (fun q : Fin d → ℝ => (hardcoreBPVertex d α q) ^ m)
          (μd.map (fun q i => (q i).1)) := by
        have hcont : Continuous (fun q : Fin d → ℝ => (hardcoreBPVertex d α q) ^ m) := by
          have h1 : Continuous (fun q : Fin d → ℝ => hardcoreBPVertex d α q) := by
            unfold hardcoreBPVertex; fun_prop
          exact h1.rpow_const fun _ => Or.inr hm.le
        exact hcont.aestronglyMeasurable
      exact integral_map hm_val.aemeasurable hf_meas
    have hE_eq : (∫ p : ℝ × ℝ, (hardcoreBPEdge p.1 p.2) ^ m
          ∂((hcMsgToReal η : Measure ℝ).prod (hcMsgToReal η : Measure ℝ))) =
        ∫ p : I × I, (hardcoreBPEdge p.1.1 p.2.1) ^ m ∂μ2 := by
      have hprod_map : ((hcMsgToReal η : Measure ℝ).prod (hcMsgToReal η : Measure ℝ)) =
          μ2.map (Prod.map Subtype.val Subtype.val) := by
        dsimp only [hcMsgToReal, μ2]
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_prod_map _ _
          continuous_subtype_val.measurable continuous_subtype_val.measurable]
      rw [hprod_map]
      have hf_cont : Continuous (fun p : ℝ × ℝ => (hardcoreBPEdge p.1 p.2) ^ m) := by
        have h1 : Continuous (fun p : ℝ × ℝ => hardcoreBPEdge p.1 p.2) := by
          unfold hardcoreBPEdge; fun_prop
        exact h1.rpow_const fun _ => Or.inr hm.le
      exact integral_map (continuous_subtype_val.measurable.prodMap
        continuous_subtype_val.measurable).aemeasurable hf_cont.aestronglyMeasurable
    dsimp only [hardcoreFracFunctional]
    rw [hV_eq, hE_eq]
    ring
  constructor
  · have hcomb := hV_lim.sub (hE_lim.const_mul ((d : ℝ) / 2))
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
    exact (hfrac_eq m hm).symm
  · have hcomb := hV_slope.sub (hE_slope.const_mul ((d : ℝ) / 2))
    have htarget : (1 / 2) * varV - ((d : ℝ) / 2) * ((1 / 2) * varE) =
        (1 / 2) * (varV - ((d : ℝ) / 2) * varE) := by ring
    rw [htarget] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
    rw [hfrac_eq m hm]
    dsimp only [hcBPEnergy, ProbabilityMeasure.toMeasure_pi, ProbabilityMeasure.toMeasure_prod]
    ring

end CumulantExpansion

/-! ### 2. General Hoeffding Orthogonal Decomposition on Compact Product Spaces -/

section HoeffdingDecomposition

/-- Change-of-variables helper for a non-injective `MeasurePreserving` map. -/
private lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg)).symm

/-- Finite sums of continuous real-valued functions are continuous. -/
private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α => (0 : ℝ))
  | insert b s hbs ih =>
      simp_rw [Finset.sum_insert hbs]
      exact (hf b (Finset.mem_insert_self b s)).add
        (ih fun b' hb' => hf b' (Finset.mem_insert_of_mem hb'))

/-- Mixing two independent product draws along a coordinate subset `J : Finset (Fin d)` preserves
the i.i.d. product measure `μ^d`. -/
private lemma measurePreserving_mixPi {I : Type*} [MeasurableSpace I] {d : ℕ}
    (μ : Measure I) [IsProbabilityMeasure μ] (J : Finset (Fin d)) :
    MeasurePreserving
      (fun p : (Fin d → I) × (Fin d → I) => fun i : Fin d => if i ∈ J then p.1 i else p.2 i)
      ((Measure.pi fun _ : Fin d => μ).prod (Measure.pi fun _ : Fin d => μ))
      (Measure.pi fun _ : Fin d => μ) := by
  have hm : Measurable (fun p : (Fin d → I) × (Fin d → I) =>
      fun i : Fin d => if i ∈ J then p.1 i else p.2 i) :=
    measurable_pi_iff.mpr fun i => by
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_fst
      · simp only [hi, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin d → I) × (Fin d → I) =>
        fun i : Fin d => if i ∈ J then p.1 i else p.2 i) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if i ∈ J then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if i ∈ J then Set.univ else s i) := by
    ext ⟨r, t⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod]
    constructor
    · intro h; constructor <;> intro i <;> by_cases hi : i ∈ J
      · have h' := h i; simp only [hi, ↓reduceIte] at h' ⊢; exact h'
      · simp only [hi, ↓reduceIte]; trivial
      · simp only [hi, ↓reduceIte]; trivial
      · have h' := h i; simp only [hi, ↓reduceIte] at h' ⊢; exact h'
    · rintro ⟨h1, h2⟩ i; by_cases hi : i ∈ J
      · simpa [hi] using h1 i
      · simpa [hi] using h2 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J <;> simp [hi, measure_univ]

/-- Conditional expectation of `f` given coordinates `J : Finset (Fin d)` under `μ^d`:
`g_J(q) = ∫ r, f(if i ∈ J then q i else r i) dμ^d(r)`. -/
@[expose] noncomputable def hcCondAvg {I : Type*} [MeasurableSpace I] {d : ℕ}
    (μ : Measure I) (f : (Fin d → I) → ℝ) (J : Finset (Fin d)) (q : Fin d → I) : ℝ :=
  ∫ r : Fin d → I, f (fun i => if i ∈ J then q i else r i) ∂(Measure.pi fun _ : Fin d => μ)

/-- Hoeffding orthogonal component `A_S(q) = ∑_{J ⊆ S} (-1)^{|S| - |J|} g_J(q)`. -/
@[expose] noncomputable def hcHoeffdingA {I : Type*} [MeasurableSpace I] {d : ℕ}
    (μ : Measure I) (f : (Fin d → I) → ℝ) (S : Finset (Fin d)) (q : Fin d → I) : ℝ :=
  ∑ J ∈ S.powerset, (-1 : ℝ) ^ (S.card - J.card) * hcCondAvg μ f J q

lemma continuous_hcCondAvg {I : Type*} [TopologicalSpace I] [CompactSpace I]
    [SecondCountableTopology I] [MeasurableSpace I] [BorelSpace I] {d : ℕ} (μ : Measure I)
    [IsProbabilityMeasure μ] {f : (Fin d → I) → ℝ} (hf : Continuous f) (J : Finset (Fin d)) :
    Continuous (hcCondAvg μ f J) := by
  have : IsFiniteMeasure (Measure.pi fun _ : Fin d => μ) := inferInstance
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · intro q
    have hcont_r : Continuous (fun r : Fin d → I => f (fun i => if i ∈ J then q i else r i)) :=
      hf.comp (continuous_pi fun i => by
        by_cases hi : i ∈ J
        · simp only [hi, ↓reduceIte]; exact continuous_const
        · simp only [hi, ↓reduceIte]; exact continuous_apply i)
    exact hcont_r.aestronglyMeasurable
  · intro q; exact ae_of_all _ fun r => hC _ (Set.mem_univ _)
  · exact ae_of_all _ fun r => hf.comp (continuous_pi fun i => by
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte]; exact continuous_apply i
      · simp only [hi, ↓reduceIte]; exact continuous_const)

lemma continuous_hcHoeffdingA {I : Type*} [TopologicalSpace I] [CompactSpace I]
    [SecondCountableTopology I] [MeasurableSpace I] [BorelSpace I] {d : ℕ} (μ : Measure I)
    [IsProbabilityMeasure μ] {f : (Fin d → I) → ℝ} (hf : Continuous f) (S : Finset (Fin d)) :
    Continuous (hcHoeffdingA μ f S) := by
  unfold hcHoeffdingA
  exact continuous_sum_finset fun J _ => continuous_const.mul (continuous_hcCondAvg μ hf J)

/-- Tower property of `hcCondAvg`: averaging `hcCondAvg μ f J₁` over coordinates outside `J₂`
yields `hcCondAvg μ f (J₁ ∩ J₂)`. -/
lemma hcCondAvg_hcCondAvg {I : Type*} [TopologicalSpace I] [CompactSpace I]
    [SecondCountableTopology I] [MeasurableSpace I] [BorelSpace I] {d : ℕ} (μ : Measure I)
    [IsProbabilityMeasure μ] {f : (Fin d → I) → ℝ} (hf : Continuous f)
    (J₁ J₂ : Finset (Fin d)) (q : Fin d → I) :
    hcCondAvg μ (hcCondAvg μ f J₁) J₂ q = hcCondAvg μ f (J₁ ∩ J₂) q := by
  let μd := Measure.pi fun _ : Fin d => μ
  let F : (Fin d → I) × (Fin d → I) → ℝ := fun p =>
    f (fun i => if i ∈ J₁ then (if i ∈ J₂ then q i else p.1 i) else p.2 i)
  have hF_cont : Continuous F :=
    hf.comp (continuous_pi fun i => by
      by_cases h1 : i ∈ J₁ <;> by_cases h2 : i ∈ J₂ <;> simp only [h1, h2, ↓reduceIte]
      · exact continuous_const
      · exact (continuous_apply i).comp continuous_fst
      · exact (continuous_apply i).comp continuous_snd
      · exact (continuous_apply i).comp continuous_snd)
  have hF_int : Integrable F (μd.prod μd) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : hcCondAvg μ (hcCondAvg μ f J₁) J₂ q = ∫ p, F p ∂(μd.prod μd) := by
    dsimp only [hcCondAvg]; exact (integral_prod F hF_int).symm
  rw [h1]
  have hmp := measurePreserving_mixPi μ J₁
  have hrew : ∀ p : (Fin d → I) × (Fin d → I), F p =
      f (fun i => if i ∈ J₁ ∩ J₂ then q i else (if i ∈ J₁ then p.1 i else p.2 i)) :=
    fun ⟨r, s⟩ => by
      dsimp only [F]; congr 1; funext i
      by_cases h1 : i ∈ J₁ <;> by_cases h2 : i ∈ J₂ <;> simp [h1, h2]
  simp_rw [hrew]
  have hg_cont : Continuous (fun t : Fin d → I =>
      f (fun i => if i ∈ J₁ ∩ J₂ then q i else t i)) :=
    hf.comp (continuous_pi fun i => by
      by_cases hi : i ∈ J₁ ∩ J₂
      · simp only [hi, ↓reduceIte]; exact continuous_const
      · simp only [hi, ↓reduceIte]; exact continuous_apply i)
  exact integral_comp_of_measurePreserving hmp hg_cont.aestronglyMeasurable

/-- Averaging `hcHoeffdingA μ f S` over coordinates outside `K` vanishes whenever `¬ S ⊆ K`. -/
lemma hcCondAvg_hcHoeffdingA_eq_zero {I : Type*} [TopologicalSpace I] [CompactSpace I]
    [SecondCountableTopology I] [MeasurableSpace I] [BorelSpace I] {d : ℕ} (μ : Measure I)
    [IsProbabilityMeasure μ] {f : (Fin d → I) → ℝ} (hf : Continuous f)
    {S K : Finset (Fin d)} (hnot : ¬ S ⊆ K) (q : Fin d → I) :
    hcCondAvg μ (hcHoeffdingA μ f S) K q = 0 := by
  let μd := Measure.pi fun _ : Fin d => μ
  have hInt : ∀ J : Finset (Fin d), Integrable (fun r : Fin d → I =>
      (-1 : ℝ) ^ (S.card - J.card) *
        hcCondAvg μ f J (fun i => if i ∈ K then q i else r i)) μd :=
    fun J => (continuous_const.mul ((continuous_hcCondAvg μ hf J).comp
      (continuous_pi fun i => by
        by_cases hi : i ∈ K
        · simp only [hi, ↓reduceIte]; exact continuous_const
        · simp only [hi, ↓reduceIte]; exact continuous_apply i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlin : ∀ t : Finset (Finset (Fin d)),
      ∫ r : Fin d → I, (∑ J ∈ t, (-1 : ℝ) ^ (S.card - J.card) *
        hcCondAvg μ f J (fun i => if i ∈ K then q i else r i)) ∂μd =
      ∑ J ∈ t, (-1 : ℝ) ^ (S.card - J.card) * hcCondAvg μ f (J ∩ K) q := by
    intro t
    refine Finset.induction_on t (by simp) fun J t hJt ih => ?_
    simp_rw [Finset.sum_insert hJt]
    have hIt : Integrable (fun r : Fin d → I => ∑ J' ∈ t, (-1 : ℝ) ^ (S.card - J'.card) *
        hcCondAvg μ f J' (fun i => if i ∈ K then q i else r i)) μd :=
      (continuous_sum_finset fun J' _ => continuous_const.mul
        ((continuous_hcCondAvg μ hf J').comp (continuous_pi fun i => by
          by_cases hi : i ∈ K
          · simp only [hi, ↓reduceIte]; exact continuous_const
          · simp only [hi, ↓reduceIte]; exact continuous_apply i))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add (hInt J) hIt, ih, integral_const_mul]
    exact congrArg (· + _) (congrArg ((-1 : ℝ) ^ (S.card - J.card) * ·)
      (hcCondAvg_hcCondAvg μ hf J K q))
  change ∫ r : Fin d → I, (∑ J ∈ S.powerset, (-1 : ℝ) ^ (S.card - J.card) *
    hcCondAvg μ f J (fun i => if i ∈ K then q i else r i)) ∂μd = 0
  rw [hlin S.powerset]
  rw [Finset.not_subset] at hnot
  rcases hnot with ⟨j, hjS, hjK⟩
  let P0 := (S.erase j).powerset
  have hsplit : S.powerset = P0 ∪ P0.image (insert j) := by
    ext J; simp only [P0, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hJS
      by_cases hj : j ∈ J
      · right; refine ⟨J.erase j, ?_, Finset.insert_erase hj⟩
        exact Finset.erase_subset_erase j hJS
      · left; exact Finset.subset_erase.mpr ⟨hJS, hj⟩
    · rintro (hJ | ⟨J', hJ', rfl⟩)
      · exact hJ.trans (Finset.erase_subset j S)
      · exact Finset.insert_subset hjS (hJ'.trans (Finset.erase_subset j S))
  have hdisj : Disjoint P0 (P0.image (insert j)) := by
    rw [Finset.disjoint_left]
    intro J h1 h2
    rcases Finset.mem_image.mp h2 with ⟨J', _, rfl⟩
    exact (Finset.mem_erase.mp
      ((Finset.mem_powerset.mp h1) (Finset.mem_insert_self j J'))).1 rfl
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun J₁ hJ₁ J₂ hJ₂ heq => by
    have hn1 : j ∉ J₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ₁ h)).1 rfl
    have hn2 : j ∉ J₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ₂ h)).1 rfl
    have := congrArg (fun s => Finset.erase s j) heq
    simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun J hJ => ?_
  have hnJ : j ∉ J := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ h)).1 rfl
  have hJ_sub : J ⊆ S := (Finset.mem_powerset.mp hJ).trans (Finset.erase_subset j S)
  have hcard_lt : J.card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJ_sub, fun h => hnJ (h ▸ hjS)⟩)
  have hinter : insert j J ∩ K = J ∩ K := by
    ext i; simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun hij => hjK (hij ▸ h2)), h2⟩,
      fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
  rw [hinter, Finset.card_insert_of_notMem hnJ]
  have hpow_eq : S.card - J.card = (S.card - (J.card + 1)) + 1 := by omega
  rw [hpow_eq, pow_succ]; ring

/-- Möbius inversion for Hoeffding decomposition: `∑_{S ⊆ K} A_S(q) = g_K(q)`. -/
lemma sum_hcHoeffdingA_eq_hcCondAvg {I : Type*} [MeasurableSpace I] {d : ℕ}
    (μ : Measure I) (f : (Fin d → I) → ℝ) (K : Finset (Fin d)) (q : Fin d → I) :
    ∑ S ∈ K.powerset, hcHoeffdingA μ f S q = hcCondAvg μ f K q := by
  classical
  dsimp only [hcHoeffdingA]
  have hswap :
      ∑ S ∈ K.powerset, ∑ J ∈ S.powerset, (-1 : ℝ) ^ (S.card - J.card) * hcCondAvg μ f J q =
      ∑ J ∈ K.powerset,
        (∑ S ∈ K.powerset.filter (fun S => J ⊆ S), (-1 : ℝ) ^ (S.card - J.card)) *
        hcCondAvg μ f J q := by
    have h1 : ∀ S ∈ K.powerset,
        ∑ J ∈ S.powerset, (-1 : ℝ) ^ (S.card - J.card) * hcCondAvg μ f J q =
        ∑ J ∈ K.powerset, if J ⊆ S then (-1 : ℝ) ^ (S.card - J.card) * hcCondAvg μ f J q
          else 0 := fun S hS => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext J; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩, fun ⟨_, h⟩ => h⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hswap]
  have hcoeff : ∀ J ∈ K.powerset,
      (∑ S ∈ K.powerset.filter (fun S => J ⊆ S), (-1 : ℝ) ^ (S.card - J.card)) =
      if J = K then 1 else 0 := fun J hJ => by
    have hJK : J ⊆ K := Finset.mem_powerset.mp hJ
    by_cases heq : J = K
    · subst heq
      have hsing : J.powerset.filter (fun S => J ⊆ S) = {J} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2,
          fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
      rw [hsing, Finset.sum_singleton, Nat.sub_self, pow_zero]
      simp only [↓reduceIte]
    · simp only [heq, ↓reduceIte]
      have hne : (K \ J).Nonempty := Finset.sdiff_nonempty.mpr fun h => heq (hJK.antisymm h)
      rcases hne with ⟨j, hj⟩
      have hjK : j ∈ K := (Finset.mem_sdiff.mp hj).1
      have hjJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
      let F0 := (K.erase j).powerset.filter (fun S => J ⊆ S)
      have hsplit : K.powerset.filter (fun S => J ⊆ S) = F0 ∪ F0.image (insert j) := by
        ext S; simp only [F0, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
          Finset.mem_image]
        constructor
        · rintro ⟨hSK, hJS⟩
          by_cases hjS : j ∈ S
          · right; refine ⟨S.erase j, ⟨Finset.erase_subset_erase j hSK,
              Finset.subset_erase.mpr ⟨hJS, hjJ⟩⟩, Finset.insert_erase hjS⟩
          · left; exact ⟨Finset.subset_erase.mpr ⟨hSK, hjS⟩, hJS⟩
        · rintro (⟨h1, h2⟩ | ⟨S', ⟨h1, h2⟩, rfl⟩)
          · exact ⟨h1.trans (Finset.erase_subset j K), h2⟩
          · exact ⟨Finset.insert_subset hjK (h1.trans (Finset.erase_subset j K)),
              h2.trans (Finset.subset_insert j S')⟩
      have hdisj : Disjoint F0 (F0.image (insert j)) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        rcases Finset.mem_image.mp h2 with ⟨S', _, rfl⟩
        exact (Finset.mem_erase.mp
          ((Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1)
            (Finset.mem_insert_self j S'))).1 rfl
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h => by
        have hn1 : j ∉ S₁ := fun hm =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1 hm)).1 rfl
        have hn2 : j ∉ S₂ := fun hm =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1 hm)).1 rfl
        have := congrArg (fun s => Finset.erase s j) h
        simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this),
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hnS : j ∉ S := fun hm =>
        (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hm)).1 rfl
      have hJS : J ⊆ S := (Finset.mem_filter.mp hS).2
      rw [Finset.card_insert_of_notMem hnS]
      have hsub : S.card + 1 - J.card = (S.card - J.card) + 1 := by
        have := Finset.card_le_card hJS; omega
      rw [hsub, pow_succ]; ring
  have hsum_eq : ∑ J ∈ K.powerset,
      (∑ S ∈ K.powerset.filter (fun S => J ⊆ S), (-1 : ℝ) ^ (S.card - J.card)) *
        hcCondAvg μ f J q =
      ∑ J ∈ K.powerset, if J = K then hcCondAvg μ f J q else 0 := by
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [hcoeff J hJ]; split_ifs <;> ring
  rw [hsum_eq, Finset.sum_ite_eq' K.powerset K]
  simp only [Finset.mem_powerset, Finset.Subset.rfl, ↓reduceIte]

/-- Orthogonality of Hoeffding components: `∫ A_S(q) A_{S'}(q) dμ^d(q) = 0` for `S ≠ S'`. -/
lemma integral_hcHoeffdingA_mul_eq_zero {I : Type*} [TopologicalSpace I] [CompactSpace I]
    [SecondCountableTopology I] [MeasurableSpace I] [BorelSpace I] {d : ℕ} (μ : Measure I)
    [IsProbabilityMeasure μ] {f : (Fin d → I) → ℝ} (hf : Continuous f)
    {S S' : Finset (Fin d)} (hne : S ≠ S') :
    ∫ q : Fin d → I, hcHoeffdingA μ f S q * hcHoeffdingA μ f S' q
      ∂(Measure.pi fun _ : Fin d => μ) = 0 := by
  let μd := Measure.pi fun _ : Fin d => μ
  suffices hsub : ∀ {A B : Finset (Fin d)}, ¬ A ⊆ B →
      ∫ q : Fin d → I, hcHoeffdingA μ f A q * hcHoeffdingA μ f B q ∂μd = 0 by
    by_cases h : S ⊆ S'
    · have h' : ¬ S' ⊆ S := fun h2 => hne (h.antisymm h2)
      simp_rw [mul_comm (hcHoeffdingA μ f S _)]
      exact hsub h'
    · exact hsub h
  intro A B hnot
  have hmp := measurePreserving_mixPi μ B
  have hB_dep : ∀ q r : Fin d → I,
      hcHoeffdingA μ f B (fun i => if i ∈ B then q i else r i) = hcHoeffdingA μ f B q := by
    intro q r; dsimp only [hcHoeffdingA]
    refine Finset.sum_congr rfl fun J hJ => congrArg _ ?_
    dsimp only [hcCondAvg]
    refine integral_congr_ae (ae_of_all _ fun t => congrArg f (funext fun i => ?_))
    by_cases hi : i ∈ J
    · have hiB : i ∈ B := (Finset.mem_powerset.mp hJ) hi
      simp only [hi, hiB, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
  let G : (Fin d → I) × (Fin d → I) → ℝ := fun p =>
    hcHoeffdingA μ f A (fun i => if i ∈ B then p.1 i else p.2 i) * hcHoeffdingA μ f B p.1
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun p : (Fin d → I) × (Fin d → I) =>
        fun i : Fin d => if i ∈ B then p.1 i else p.2 i) :=
      continuous_pi fun i => by
        by_cases hi : i ∈ B
        · simp only [hi, ↓reduceIte]; exact (continuous_apply i).comp continuous_fst
        · simp only [hi, ↓reduceIte]; exact (continuous_apply i).comp continuous_snd
    exact ((continuous_hcHoeffdingA μ hf A).comp h1).mul
      ((continuous_hcHoeffdingA μ hf B).comp continuous_fst)
  have hG_int : Integrable G (μd.prod μd) :=
    hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrew : ∫ q : Fin d → I, hcHoeffdingA μ f A q * hcHoeffdingA μ f B q ∂μd =
      ∫ p, G p ∂(μd.prod μd) := by
    symm
    have h1 : ∀ p : (Fin d → I) × (Fin d → I), G p =
        hcHoeffdingA μ f A (fun i => if i ∈ B then p.1 i else p.2 i) *
        hcHoeffdingA μ f B (fun i => if i ∈ B then p.1 i else p.2 i) :=
      fun ⟨q, r⟩ => by dsimp only [G]; rw [hB_dep q r]
    simp_rw [h1]
    exact integral_comp_of_measurePreserving hmp
      ((continuous_hcHoeffdingA μ hf A).mul (continuous_hcHoeffdingA μ hf B)).aestronglyMeasurable
  rw [hrew, integral_prod G hG_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun q => ?_)
  dsimp only [G]
  rw [integral_mul_const,
    show (∫ r, hcHoeffdingA μ f A (fun i => if i ∈ B then q i else r i) ∂μd) =
      hcCondAvg μ (hcHoeffdingA μ f A) B q from rfl,
    hcCondAvg_hcHoeffdingA_eq_zero μ hf hnot q, zero_mul]
  rfl

/-- `L²` Pythagorean identity for any subfamily `ℱ : Finset (Finset (Fin d))`:
`∫ (∑_{S ∈ ℱ} A_S)^2 = ∑_{S ∈ ℱ} ∫ A_S^2`. -/
lemma integral_sq_sum_hcHoeffdingA {I : Type*} [TopologicalSpace I] [CompactSpace I]
    [SecondCountableTopology I] [MeasurableSpace I] [BorelSpace I] {d : ℕ} (μ : Measure I)
    [IsProbabilityMeasure μ] {f : (Fin d → I) → ℝ} (hf : Continuous f)
    (ℱ : Finset (Finset (Fin d))) :
    ∫ q : Fin d → I, (∑ S ∈ ℱ, hcHoeffdingA μ f S q) ^ 2 ∂(Measure.pi fun _ : Fin d => μ) =
      ∑ S ∈ ℱ, ∫ q : Fin d → I, (hcHoeffdingA μ f S q) ^ 2 ∂(Measure.pi fun _ : Fin d => μ) := by
  let μd := Measure.pi fun _ : Fin d => μ
  have hsum_int : ∀ (t : Finset (Finset (Fin d))) (F : Finset (Fin d) → (Fin d → I) → ℝ),
      (∀ S ∈ t, Continuous (F S)) →
      ∫ q : Fin d → I, (∑ S ∈ t, F S q) ∂μd = ∑ S ∈ t, ∫ q : Fin d → I, F S q ∂μd := by
    intro t F
    refine Finset.induction_on t (fun _ => by simp) fun S t hSt ih hFc => ?_
    simp_rw [Finset.sum_insert hSt]
    have h1 : Integrable (F S) μd :=
      (hFc S (Finset.mem_insert_self S t)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun q => ∑ S' ∈ t, F S' q) μd :=
      (continuous_sum_finset fun S' hS' =>
        hFc S' (Finset.mem_insert_of_mem hS')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add h1 h2, ih (fun S' hS' => hFc S' (Finset.mem_insert_of_mem hS'))]
  have hsq : ∀ q : Fin d → I, (∑ S ∈ ℱ, hcHoeffdingA μ f S q) ^ 2 =
      ∑ S ∈ ℱ, ∑ S' ∈ ℱ, hcHoeffdingA μ f S q * hcHoeffdingA μ f S' q := fun q => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [hsum_int ℱ (fun S q => ∑ S' ∈ ℱ, hcHoeffdingA μ f S q * hcHoeffdingA μ f S' q)
    (fun S _ => continuous_sum_finset fun S' _ =>
      (continuous_hcHoeffdingA μ hf S).mul (continuous_hcHoeffdingA μ hf S'))]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [hsum_int ℱ (fun S' q => hcHoeffdingA μ f S q * hcHoeffdingA μ f S' q)
    (fun S' _ =>
      (continuous_hcHoeffdingA μ hf S).mul (continuous_hcHoeffdingA μ hf S'))]
  have hite : ∀ S' ∈ ℱ, ∫ q, hcHoeffdingA μ f S q * hcHoeffdingA μ f S' q ∂μd =
      if S' = S then ∫ q, (hcHoeffdingA μ f S q) ^ 2 ∂μd else 0 := fun S' _ => by
    by_cases h : S' = S
    · subst h; simp only [↓reduceIte, sq]
    · simp only [h, ↓reduceIte]; exact integral_hcHoeffdingA_mul_eq_zero μ hf (Ne.symm h)
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' ℱ S]
  simp only [hS, ↓reduceIte]
  rfl

/-- Permutation invariance of Hoeffding `L²` energies for symmetric `f`. -/
lemma integral_sq_hcHoeffdingA_perm {I : Type*} [MeasurableSpace I] {d : ℕ} (μ : Measure I)
    [IsProbabilityMeasure μ] {f : (Fin d → I) → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin d)) (q : Fin d → I), f (q ∘ σ) = f q)
    (σ : Equiv.Perm (Fin d)) (S : Finset (Fin d)) :
    ∫ q : Fin d → I, (hcHoeffdingA μ f (S.map σ.toEmbedding) q) ^ 2
      ∂(Measure.pi fun _ : Fin d => μ) =
    ∫ q : Fin d → I, (hcHoeffdingA μ f S q) ^ 2 ∂(Measure.pi fun _ : Fin d => μ) := by
  let μd := Measure.pi fun _ : Fin d => μ
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin d => I) σ) μd μd :=
    measurePreserving_piCongrLeft (fun _ : Fin d => μ) σ
  have hpi_apply : ∀ (r : Fin d → I) (i : Fin d),
      MeasurableEquiv.piCongrLeft (fun _ : Fin d => I) σ r (σ i) = r i := fun r i => by
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hcond : ∀ (J : Finset (Fin d)) (q : Fin d → I),
      hcCondAvg μ f (J.map σ.toEmbedding) (q ∘ σ.symm) = hcCondAvg μ f J q := by
    intro J q
    dsimp only [hcCondAvg]
    have h1 := (hmp.integral_comp' (g := fun r : Fin d → I =>
      f (fun i => if i ∈ J.map σ.toEmbedding then (q ∘ σ.symm) i else r i))).symm
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    have heq : (fun i => if i ∈ J.map σ.toEmbedding then (q ∘ σ.symm) i else
        (MeasurableEquiv.piCongrLeft (fun _ : Fin d => I) σ r) i) ∘ σ =
        fun i => if i ∈ J then q i else r i := by
      funext i; dsimp only [Function.comp_apply]
      by_cases hi : i ∈ J
      · have hm : σ i ∈ J.map σ.toEmbedding := Finset.mem_map.mpr ⟨i, hi, rfl⟩
        simp only [hi, hm, ↓reduceIte, Equiv.symm_apply_apply]
      · have hm : σ i ∉ J.map σ.toEmbedding := by
          intro h; rcases Finset.mem_map.mp h with ⟨j, hj, hjeq⟩
          exact hi (σ.injective hjeq ▸ hj)
        simp only [hi, hm, ↓reduceIte, hpi_apply]
    dsimp only
    rw [← hsym σ, heq]
  have hA : ∀ q : Fin d → I,
      hcHoeffdingA μ f (S.map σ.toEmbedding) (q ∘ σ.symm) = hcHoeffdingA μ f S q := by
    intro q; symm; dsimp only [hcHoeffdingA]
    refine Finset.sum_nbij (fun J => J.map σ.toEmbedding)
      (fun J hJ => Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hJ)))
      (fun J₁ _ J₂ _ h => by
        ext i; have := Finset.ext_iff.mp h (σ i)
        simpa using this)
      (fun J' hJ' => ⟨J'.map σ.symm.toEmbedding,
        Finset.mem_powerset.mpr fun i hi => by
          rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
          have hjS := Finset.mem_powerset.mp hJ' hj
          rcases Finset.mem_map.mp hjS with ⟨k, hk, rfl⟩
          simpa using hk,
        by ext j; simp only [Finset.mem_map, Equiv.toEmbedding_apply]; constructor
           · rintro ⟨i, ⟨k, hk, rfl⟩, rfl⟩; simpa using hk
           · intro hj; exact ⟨σ.symm j, ⟨j, hj, rfl⟩, by simp⟩⟩)
      (fun J _ => by rw [Finset.card_map, Finset.card_map, hcond J q])
  have h2 := hmp.integral_comp' (g := fun q : Fin d → I =>
    (hcHoeffdingA μ f (S.map σ.toEmbedding) q) ^ 2)
  rw [← h2]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hq : MeasurableEquiv.piCongrLeft (fun _ : Fin d => I) σ q = q ∘ σ.symm :=
    funext fun i => by
      have := hpi_apply q (σ.symm i)
      simpa using this
  dsimp only
  rw [hq, hA q]

end HoeffdingDecomposition

end Papers.arxiv_2610_40510
