module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Variational Bridges: Shared Machinery and Hardcore Fractional-Moment Bridge

Formalization of the shared cavity-expectation, Eq. (24) fractional-moment left-derivative, and
configuration-model Gaussian-tail concentration bridge helpers together with the hardcore
fractional-moment bridge (Proposition 4.15, Lemma 4.5, Lemma 4.13(i), Corollary 4.14 hardcore,
and Appendix A.4 hardcore algebra) of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2). The companion file `PottsVariationalBridges.lean` builds on these shared
helpers for the antiferromagnetic Potts and proper-coloring bridges.

External literature results encapsulated as explicit `: Prop` hypotheses:
* `LelargeOulamara2018Hyp` (Lemma 4.5, adapting Lelarge–Oulamara 2018).
-/

public section

namespace Papers.arxiv_2610_40510

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset ProbabilityTheory Papers.arxiv_2610_40510

/-! ### 1. Shared Cavity-Mean, Fractional-Moment Derivative, and Concentration Helpers -/

section SharedHelpers

private lemma continuous_simplex_coord' {Ω : Type*} [Fintype Ω] (a : Ω) :
    Continuous (fun μ : Simplex Ω => μ.1 a) :=
  (continuous_apply a).comp continuous_subtype_val

private lemma simplex_coord_le_one' {Ω : Type*} [Fintype Ω] (μ : Simplex Ω) (a : Ω) :
    μ.1 a ≤ 1 := by
  calc μ.1 a ≤ ∑ b : Ω, μ.1 b := Finset.single_le_sum (fun b _ => μ.2.1 b) (Finset.mem_univ a)
    _ = 1 := μ.2.2

private lemma sum_M_re_mul_pi_re {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re) (a : Ω) :
    ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1 := by
  have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
  have hπim : ∀ c, (bk.π (t : ℂ) c).im = 0 := fun c => by simp [BetheKernel.π, hPreal]
  have hπne : ∀ c, bk.π (t : ℂ) c ≠ 0 := fun c h => (hπpos c).ne' (by simp [h])
  have hMreal : ∀ c b, (bk.M (t : ℂ) c b).im = 0 := fun c b => by
    rw [BetheKernel.M, hR _ (hPreal c b), hR _ (hπim c), hR _ (hπim b),
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  have hC := congrArg Complex.re (bk.sum_M_mul_π (z := (t : ℂ)) (a := a) hπne)
  rw [Complex.re_sum, Complex.one_re] at hC
  exact (Finset.sum_congr rfl fun b _ => by
    simp [Complex.mul_re, hMreal a b, hπim b]).trans hC

/-- For every `ν ∈ 𝒫_{π(t)}`, the cavity vertex factor `V_{k,t}` has expectation `1` under
`ν^⊗k`. -/
theorem integral_cavityVertexFactor_eq_one {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (k : ℕ) {t : ℝ} (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hπsum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    {ν : ProbabilityMeasure (Simplex Ω)}
    (hν : ν ∈ CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)) :
    ∫ μ : Fin k → Simplex Ω, cavityVertexFactor bk k t μ
      ∂Measure.pi (fun _ : Fin k => (ν : Measure (Simplex Ω))) = 1 := by
  let νm : Measure (Simplex Ω) := ν.toMeasure
  have hcoord : ∀ b : Ω, Integrable (fun μ : Simplex Ω => μ.1 b) νm := fun b =>
    Integrable.of_bound (continuous_simplex_coord' b).aestronglyMeasurable 1 (ae_of_all _ fun μ =>
      by rw [Real.norm_eq_abs, abs_of_nonneg (μ.2.1 b)]; exact simplex_coord_le_one' μ b)
  have hrow : ∀ a : Ω, ∫ μ : Simplex Ω, (∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) ∂νm = 1 :=
    fun a => by
      rw [integral_finsetSum _ fun b _ => (hcoord b).const_mul _]
      simp_rw [integral_const_mul, show ∀ b, ∫ μ, μ.1 b ∂νm = _ from hν]
      exact sum_M_re_mul_pi_re bk hPreal hπpos a
  have hterm : ∀ a : Ω, Integrable (fun μ : Fin k → Simplex Ω =>
      (bk.π (t : ℂ) a).re * ∏ i : Fin k, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b)
      (Measure.pi (fun _ : Fin k => νm)) := fun a => by
    let B : ℝ := ∑ b : Ω, |(bk.M (t : ℂ) a b).re|
    refine Integrable.of_bound (continuous_const.mul (continuous_finsetProd _ fun i _ =>
        continuous_finsetSum _ fun b _ => continuous_const.mul
          ((continuous_simplex_coord' b).comp (continuous_apply i)))).aestronglyMeasurable
      (|(bk.π (t : ℂ) a).re| * B ^ k) (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, show B ^ k = ∏ _ : Fin k, B by simp]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (f := fun i : Fin k => |∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b|)
      (fun _ _ => abs_nonneg _) fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun b _ => by
          rw [abs_mul, abs_of_nonneg ((μ i).2.1 b)]
          exact mul_le_of_le_one_right (abs_nonneg _) (simplex_coord_le_one' (μ i) b)))
      (abs_nonneg _)
  simp only [cavityVertexFactor]
  rw [integral_finsetSum _ fun a _ => hterm a,
    Finset.sum_congr (g := fun a => (bk.π (t : ℂ) a).re) rfl fun a _ => by
      rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin k => νm)
        (fun _ μ => ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b)]; simp [hrow a]]
  exact hπsum

/-- For every `ν ∈ 𝒫_{π(t)}`, the cavity edge factor `E_t` has expectation `1` under `ν ⊗ ν`. -/
theorem integral_cavityEdgeFactor_eq_one {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hπsum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    {ν : ProbabilityMeasure (Simplex Ω)}
    (hν : ν ∈ CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)) :
    ∫ p : Simplex Ω × Simplex Ω, cavityEdgeFactor bk t p.1 p.2
      ∂((ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω))) = 1 := by
  let νm : Measure (Simplex Ω) := ν.toMeasure
  have hterm : ∀ a b : Ω, Integrable (fun p : Simplex Ω × Simplex Ω =>
      p.1.1 a * (bk.M (t : ℂ) a b).re * p.2.1 b) (νm.prod νm) := fun a b =>
    Integrable.of_bound
      ((((continuous_simplex_coord' a).comp continuous_fst).mul continuous_const).mul
        ((continuous_simplex_coord' b).comp continuous_snd)).aestronglyMeasurable
      |(bk.M (t : ℂ) a b).re| (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (p.1.2.1 a),
          abs_of_nonneg (p.2.2.1 b)]
        exact (mul_le_of_le_one_right (mul_nonneg (p.1.2.1 a) (abs_nonneg _))
          (simplex_coord_le_one' p.2 b)).trans
          (mul_le_of_le_one_left (abs_nonneg _) (simplex_coord_le_one' p.1 a)))
  simp only [cavityEdgeFactor]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm a b,
    Finset.sum_congr (g := fun a => (bk.π (t : ℂ) a).re) rfl fun a _ => by
      rw [integral_finsetSum _ fun b _ => hterm a b,
        Finset.sum_congr (g := fun b =>
          (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re)) rfl fun b _ => by
          rw [show (fun p : Simplex Ω × Simplex Ω => p.1.1 a * (bk.M (t : ℂ) a b).re * p.2.1 b) =
              fun p => (bk.M (t : ℂ) a b).re * (p.1.1 a * p.2.1 b) from funext fun _ => by ring,
            integral_const_mul, integral_prod_mul (f := fun μ : Simplex Ω => μ.1 a)
              (g := fun μ : Simplex Ω => μ.1 b), show ∫ μ, μ.1 a ∂νm = _ from hν a,
            show ∫ μ, μ.1 b ∂νm = _ from hν b]; ring,
        ← Finset.mul_sum, sum_M_re_mul_pi_re bk hPreal hπpos a, mul_one]]
  exact hπsum

/-- **Fractional-moment left derivative at `m = 1` (Eq. 24).** For a bounded nonnegative random
variable `X` with `𝔼[X] = 1`, the left derivative of `m ↦ (1 / m) log 𝔼[X^m]` at `m = 1` equals
`𝔼[X log X]`. -/
theorem hasDerivWithinAt_inv_mul_log_integral_rpow {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X : α → ℝ} {B : ℝ}
    (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXB : ∀ ω, X ω ≤ B)
    (hX1 : ∫ ω, X ω ∂P = 1) :
    HasDerivWithinAt (fun m : ℝ => (1 / m) * Real.log (∫ ω, X ω ^ m ∂P))
      (∫ ω, X ω * Real.log (X ω) ∂P) (Set.Iio 1) 1 := by
  let B' : ℝ := max B 1
  have hB'1 : 1 ≤ B' := le_max_right B 1
  have hB'pos : 0 < B' := lt_of_lt_of_le zero_lt_one hB'1
  have hXB' : ∀ ω, X ω ≤ B' := fun ω => (hXB ω).trans (le_max_left B 1)
  have hIntX : Integrable X P :=
    Integrable.of_bound hXm.aestronglyMeasurable B'
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hX0 ω)]; exact hXB' ω)
  let C : ℝ := max 2 (B' * Real.log B')
  have hC0 : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  -- Step 1: Left derivative of `m ↦ ∫ X ^ m` at `m = 1` is `∫ X * log X`.
  have hF : HasDerivWithinAt (fun m : ℝ => ∫ ω, X ω ^ m ∂P)
      (∫ ω, X ω * Real.log (X ω) ∂P) (Set.Iio 1) 1 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (1 : ℝ))]
    have hmem : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
    have hcongr : ∀ᶠ m in 𝓝[<] (1 : ℝ),
        slope (fun s : ℝ => ∫ ω, X ω ^ s ∂P) 1 m =
          ∫ ω, (X ω ^ m - X ω) / (m - 1) ∂P := by
      filter_upwards [hmem] with m hm
      have hm0 : 0 < m := lt_trans (by norm_num) hm.1
      have hInt_m : Integrable (fun ω => X ω ^ m) P :=
        Integrable.of_bound (hXm.pow_const m).aestronglyMeasurable (B' ^ m)
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hX0 ω) m)]
            exact Real.rpow_le_rpow (hX0 ω) (hXB' ω) hm0.le)
      rw [slope_def_field, show (∫ ω, X ω ^ (1 : ℝ) ∂P) = ∫ ω, X ω ∂P by simp,
        ← integral_sub hInt_m hIntX, integral_div]
    refine (tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrable_const C) ?_).congr' (hcongr.mono fun _ h => h.symm)
    · filter_upwards [hmem] with m _
      exact (((hXm.pow_const m).sub hXm).div_const (m - 1)).aestronglyMeasurable
    · filter_upwards [hmem] with m hm
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs]
      by_cases hx0 : X ω = 0
      · have hm0 : m ≠ 0 := (lt_trans (by norm_num) hm.1).ne'
        simp [hx0, Real.zero_rpow hm0, hC0]
      · have hxpos : 0 < X ω := lt_of_le_of_ne (hX0 ω) (Ne.symm hx0)
        have hderiv : ∀ s ∈ Set.Ioo m 1,
            HasDerivAt (fun r : ℝ => X ω ^ r) (X ω ^ s * Real.log (X ω)) s := fun s _ => by
          simpa [mul_comm] using (hasDerivAt_id s).const_rpow hxpos
        have hcont : ContinuousOn (fun r : ℝ => X ω ^ r) (Set.Icc m 1) :=
          (continuous_const.rpow continuous_id (fun _ => Or.inl hxpos.ne')).continuousOn
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => X ω ^ r)
          (fun s => X ω ^ s * Real.log (X ω)) hm.2 hcont hderiv
        have hquot : (X ω ^ m - X ω) / (m - 1) = X ω ^ ξ * Real.log (X ω) := by
          have h1 : (X ω ^ (1 : ℝ) - X ω ^ m) / (1 - m) = (X ω ^ m - X ω) / (m - 1) := by
            rw [Real.rpow_one, ← neg_div_neg_eq]; congr 1 <;> ring
          rw [← h1, hslope]
        rw [hquot, abs_mul, abs_of_nonneg (Real.rpow_nonneg hxpos.le ξ)]
        rcases le_or_gt (X ω) 1 with hx1 | hx1
        · have hξ_ge : (1 / 2 : ℝ) ≤ ξ := (hm.1.trans hξ.1).le
          have hrpow_le : X ω ^ ξ ≤ X ω ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hξ_ge
          have hlog_neg : Real.log (X ω) ≤ 0 := Real.log_nonpos hxpos.le hx1
          rw [abs_of_nonpos hlog_neg]
          have hhalf_pos : 0 < X ω ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos (1 / 2)
          have hlog_eq : -Real.log (X ω) = 2 * Real.log ((X ω ^ (1 / 2 : ℝ))⁻¹) := by
            rw [Real.log_inv, Real.log_rpow hxpos]; ring
          have hlog_le : Real.log ((X ω ^ (1 / 2 : ℝ))⁻¹) ≤ (X ω ^ (1 / 2 : ℝ))⁻¹ :=
            (Real.log_le_sub_one_of_pos (inv_pos.mpr hhalf_pos)).trans (by linarith)
          have hprod_le : X ω ^ (1 / 2 : ℝ) * (-Real.log (X ω)) ≤ 2 := by
            rw [hlog_eq]
            calc X ω ^ (1 / 2 : ℝ) * (2 * Real.log ((X ω ^ (1 / 2 : ℝ))⁻¹))
                = 2 * (X ω ^ (1 / 2 : ℝ) * Real.log ((X ω ^ (1 / 2 : ℝ))⁻¹)) := by ring
              _ ≤ 2 * (X ω ^ (1 / 2 : ℝ) * (X ω ^ (1 / 2 : ℝ))⁻¹) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hlog_le hhalf_pos.le) (by norm_num)
              _ = 2 := by rw [mul_inv_cancel₀ hhalf_pos.ne', mul_one]
          exact ((mul_le_mul_of_nonneg_right hrpow_le (by linarith)).trans hprod_le).trans
            (le_max_left _ _)
        · have hrpow_le : X ω ^ ξ ≤ B' :=
            (Real.rpow_le_rpow_of_exponent_le hx1.le hξ.2.le).trans
              (by simpa [Real.rpow_one] using hXB' ω)
          have hlog_nn : 0 ≤ Real.log (X ω) := Real.log_nonneg hx1.le
          have hlog_le : Real.log (X ω) ≤ Real.log B' := Real.log_le_log hxpos (hXB' ω)
          rw [abs_of_nonneg hlog_nn]
          exact (mul_le_mul hrpow_le hlog_le hlog_nn hB'pos.le).trans (le_max_right _ _)
    · refine ae_of_all _ fun ω => ?_
      by_cases hx0 : X ω = 0
      · have hev : ∀ᶠ m in 𝓝[<] (1 : ℝ), (X ω ^ m - X ω) / (m - 1) = 0 := by
          filter_upwards [hmem] with m hm
          simp [hx0, Real.zero_rpow (lt_trans (by norm_num) hm.1).ne']
        simpa [hx0, Real.log_zero] using tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · have hxpos : 0 < X ω := lt_of_le_of_ne (hX0 ω) (Ne.symm hx0)
        have hd : HasDerivAt (fun r : ℝ => X ω ^ r) (X ω * Real.log (X ω)) 1 := by
          simpa [mul_comm] using (hasDerivAt_id (1 : ℝ)).const_rpow hxpos
        have hst := (hasDerivWithinAt_iff_tendsto_slope'
          (show (1 : ℝ) ∉ Set.Iio 1 from lt_irrefl 1)).mp (hd.hasDerivWithinAt (s := Set.Iio 1))
        exact hst.congr fun m => by simp [slope_def_field]
  -- Step 2: Chain rule for `m ↦ (1 / m) * log (∫ X ^ m)` at `m = 1`.
  have hF1 : (∫ ω, X ω ^ (1 : ℝ) ∂P) = 1 := by simpa using hX1
  have hlog : HasDerivWithinAt (fun m : ℝ => Real.log (∫ ω, X ω ^ m ∂P))
      (∫ ω, X ω * Real.log (X ω) ∂P) (Set.Iio 1) 1 := by
    have h1 := hF.log (by rw [hF1]; exact one_ne_zero)
    rwa [hF1, div_one] at h1
  have hinv : HasDerivWithinAt (fun m : ℝ => (1 : ℝ) / m) (-1) (Set.Iio 1) 1 := by
    simpa [one_div] using (hasDerivAt_inv (one_ne_zero (α := ℝ))).hasDerivWithinAt (s := Set.Iio 1)
  have hmul : HasDerivWithinAt (fun m : ℝ => ((1 : ℝ) / m) * Real.log (∫ ω, X ω ^ m ∂P))
      ((-1) * Real.log (∫ ω, X ω ^ (1 : ℝ) ∂P) +
        ((1 : ℝ) / 1) * (∫ ω, X ω * Real.log (X ω) ∂P)) (Set.Iio 1) 1 :=
    hinv.mul hlog
  simpa [hX1, Real.log_one] using hmul

/-- If `H` has a strictly positive left derivative at `1`, then `H m < H 1` for some
`m ∈ (0, 1)`. -/
theorem exists_lt_of_hasDerivWithinAt_Iio_pos {H : ℝ → ℝ} {L : ℝ}
    (hH : HasDerivWithinAt H L (Set.Iio 1) 1) (hL : 0 < L) :
    ∃ m ∈ Set.Ioo (0 : ℝ) 1, H m < H 1 := by
  have hst := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (1 : ℝ))).mp hH
  have hev := (hst.eventually (lt_mem_nhds hL)).and (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨m, hm_pos, hm_Ioo⟩ := hev.exists
  refine ⟨m, hm_Ioo, ?_⟩
  rw [slope_def_field] at hm_pos
  have hneg : m - 1 < 0 := sub_neg.mpr hm_Ioo.2
  have hmul : H m - H 1 < 0 := by
    have := mul_neg_of_pos_of_neg hm_pos hneg
    rwa [div_mul_cancel₀ _ hneg.ne] at this
  linarith

/-- Pushforward commutes with finite product measures `Measure.pi`. -/
private theorem pi_map_eq_map_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (k : ℕ) (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    Measure.pi (fun _ : Fin k => μ.map f) =
      (Measure.pi (fun _ : Fin k => μ)).map (fun x i => f (x i)) := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine (Measure.pi_eq (μ := fun _ : Fin k => μ.map f) fun s hs => ?_)
  have hpi : Measurable (fun (x : Fin k → α) (i : Fin k) => f (x i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  rw [Measure.map_apply hpi (.univ_pi hs)]
  have hpre : (fun (x : Fin k → α) (i : Fin k) => f (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => f ⁻¹' s i) := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply hf (hs i)).symm

private lemma lintegral_fin_prod {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : ∀ {k : ℕ} (f : Fin k → α → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin k → α, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin k => μ) =
      ∏ i, ∫⁻ x, f i x ∂μ
  | 0, _, _ => by simp
  | k + 1, f, hf => by
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ,
        cast_eq]
      exact (lintegral_prod_mul (f := f 0) (g := fun y : Fin k → α => ∏ j, f j.succ (y j))
        (hf 0).aemeasurable
        (Finset.measurable_prod _ fun j _ =>
          (hf j.succ).comp (measurable_pi_apply j)).aemeasurable).trans
        (congrArg _ (lintegral_fin_prod μ (fun j => f j.succ) (fun j => hf j.succ)))

/-- Density weighting commutes with finite product measures `Measure.pi`. -/
private theorem pi_withDensity_eq_withDensity_pi {α : Type*} [MeasurableSpace α]
    (k : ℕ) (μ : Measure α) [IsProbabilityMeasure μ] {w : α → ℝ≥0∞} (hw : Measurable w)
    (hw1 : ∫⁻ x, w x ∂μ = 1) :
    Measure.pi (fun _ : Fin k => μ.withDensity w) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity (fun x => ∏ i : Fin k, w (x i)) := by
  have : IsProbabilityMeasure (μ.withDensity w) :=
    ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ, hw1]⟩
  refine (Measure.pi_eq (μ := fun _ : Fin k => μ.withDensity w) fun s hs => ?_)
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have hfun : (Set.univ.pi s).indicator (fun x : Fin k → α => ∏ i : Fin k, w (x i)) =
      fun x => ∏ i : Fin k, (s i).indicator w (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact (Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hfun, lintegral_fin_prod μ (fun i x => (s i).indicator w x) (fun i => hw.indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ => by
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]

/-- Density weighting commutes with binary product measures `Measure.prod`. -/
private theorem prod_withDensity_eq_withDensity_prod {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {w : α → ℝ≥0∞} (hw : Measurable w)
    (hw1 : ∫⁻ x, w x ∂μ = 1) :
    (μ.withDensity w).prod (μ.withDensity w) =
      (μ.prod μ).withDensity (fun p => w p.1 * w p.2) := by
  have : IsProbabilityMeasure (μ.withDensity w) :=
    ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ, hw1]⟩
  refine (Measure.prod_eq (μ := μ.withDensity w) (ν := μ.withDensity w) fun s t hs ht => ?_)
  rw [withDensity_apply _ (hs.prod ht), ← lintegral_indicator (hs.prod ht)]
  have hfun : (s ×ˢ t).indicator (fun p : α × α => w p.1 * w p.2) =
      fun p => s.indicator w p.1 * t.indicator w p.2 := by
    funext p
    by_cases hp1 : p.1 ∈ s <;> by_cases hp2 : p.2 ∈ t <;> simp [hp1, hp2]
  rw [hfun, lintegral_prod_mul (hw.indicator hs).aemeasurable (hw.indicator ht).aemeasurable,
    lintegral_indicator hs, lintegral_indicator ht, ← withDensity_apply _ hs,
    ← withDensity_apply _ ht]

/-- Explicit `L¹` Gaussian-tail constant `∑'_{j ≥ 0} (j + 1) · 2 exp(-c j²)` depending
only on `c`. -/
@[expose] noncomputable def gaussianL1Const (c : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2))

theorem gaussianL1Const_nonneg (c : ℝ) : 0 ≤ gaussianL1Const c :=
  tsum_nonneg fun _ => by positivity

/-- A finite-space random variable with Gaussian tail `ℙ(|X - 𝔼 X| ≥ u) ≤ 2 exp(-c u² / n)` has
`L¹` deviation `𝔼|X - 𝔼 X| ≤ gaussianL1Const c · √n`, so conditioning on any event `A` of
positive probability shifts its mean by at most `(gaussianL1Const c / ℙ(A)) √n`. -/
theorem abs_integral_cond_sub_le_of_gaussian_tail {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure α} [IsProbabilityMeasure P] {X : α → ℝ}
    {c : ℝ} {n : ℕ} (hc : 0 < c) (hn : 1 ≤ n)
    (htail : ∀ u ≥ 0, P.real {g | u ≤ |X g - ∫ τ, X τ ∂P|} ≤ 2 * Real.exp (-c * u ^ 2 / (n : ℝ)))
    {A : Set α} (hA : 0 < P.real A) :
    |∫ g, X g ∂(P[|A]) - ∫ τ, X τ ∂P| ≤ (gaussianL1Const c / P.real A) * Real.sqrt (n : ℝ) := by
  classical
  have := Fintype.ofFinite α
  have ha_pos : 0 < c / 2 := half_pos hc
  have hsum_f : Summable (fun j : ℕ => ((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos))).mul_left
        (2 * Real.exp (c / 2) / (c / 2)))
    have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast (show j ≤ j ^ 2 by nlinarith)
    have hexp_sq : Real.exp (-c * (j : ℝ) ^ 2) ≤ Real.exp (-c * (j : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hlin : (c / 2) * ((j : ℝ) + 1) ≤ Real.exp ((c / 2) * ((j : ℝ) + 1)) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have hmul : (c / 2) * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ))) ≤
        Real.exp (c / 2) * (Real.exp (-(c / 2))) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add,
        show c / 2 + (j : ℝ) * -(c / 2) = (c / 2) * ((j : ℝ) + 1) + -c * (j : ℝ) by ring,
        Real.exp_add]
      calc (c / 2) * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ)))
          = ((c / 2) * ((j : ℝ) + 1)) * Real.exp (-c * (j : ℝ)) := by ring
        _ ≤ Real.exp ((c / 2) * ((j : ℝ) + 1)) * Real.exp (-c * (j : ℝ)) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]
    calc ((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2)) * (c / 2)
        = 2 * ((c / 2) * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ) ^ 2))) := by ring
      _ ≤ 2 * ((c / 2) * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_sq (by positivity)) ha_pos.le) (by norm_num)
      _ ≤ 2 * (Real.exp (c / 2) * (Real.exp (-(c / 2))) ^ j) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 2 * Real.exp (c / 2) * Real.exp (-(c / 2)) ^ j := by ring
  let E : ℝ := ∫ τ, X τ ∂P
  let s : ℝ := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hL1 : ∫ g, |X g - E| ∂P ≤ gaussianL1Const c * s := by
    let k : α → ℕ := fun g => Nat.floor (|X g - E| / s)
    let M : ℕ := Finset.univ.sup k + 1
    have hk_lt : ∀ g : α, k g ∈ Finset.range M := fun g =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ g)))
    rw [integral_fintype Integrable.of_finite,
      ← Finset.sum_fiberwise_of_maps_to (fun g _ => hk_lt g)]
    have hbucket : ∀ j ∈ Finset.range M,
        ∑ g ∈ Finset.univ.filter (fun g => k g = j), P.real {g} • |X g - E| ≤
          s * (((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2))) := fun j _ => by
      have hsum_p : ∑ g ∈ Finset.univ.filter (fun g => k g = j), P.real {g} =
          P.real {g | k g = j} := by
        rw [show ({g : α | k g = j} : Set α) =
            ⋃ g ∈ Finset.univ.filter (fun g => k g = j), ({g} : Set α) by ext g; simp,
          measureReal_biUnion_finset (fun _ _ _ _ hne => Set.disjoint_singleton.mpr hne)
            (fun g _ => measurableSet_singleton g)]
      have hsub : {g : α | k g = j} ⊆ {g : α | (j : ℝ) * s ≤ |X g - E|} := fun g hg =>
        (le_div_iff₀ hs_pos).mp (hg ▸ Nat.floor_le (div_nonneg (abs_nonneg _) hs_pos.le))
      have htail_j := htail ((j : ℝ) * s) (mul_nonneg (Nat.cast_nonneg j) hs_pos.le)
      rw [show -c * ((j : ℝ) * s) ^ 2 / (n : ℝ) = -c * (j : ℝ) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']] at htail_j
      calc ∑ g ∈ Finset.univ.filter (fun g => k g = j), P.real {g} • |X g - E|
          ≤ ∑ g ∈ Finset.univ.filter (fun g => k g = j), (((j : ℝ) + 1) * s) * P.real {g} :=
            Finset.sum_le_sum fun g hg => by
              have hle : |X g - E| ≤ ((j : ℝ) + 1) * s := ((div_lt_iff₀ hs_pos).mp
                ((Finset.mem_filter.mp hg).2 ▸ Nat.lt_floor_add_one _)).le
              rw [smul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hle measureReal_nonneg
        _ = (((j : ℝ) + 1) * s) * P.real {g | k g = j} := by rw [← Finset.mul_sum, hsum_p]
        _ ≤ (((j : ℝ) + 1) * s) * (2 * Real.exp (-c * (j : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans htail_j) (by positivity)
        _ = s * (((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2))) := by ring
    calc ∑ j ∈ Finset.range M, ∑ g ∈ Finset.univ.filter (fun g => k g = j), P.real {g} • |X g - E|
        ≤ s * ∑ j ∈ Finset.range M, ((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hbucket
      _ ≤ s * gaussianL1Const c := mul_le_mul_of_nonneg_left
          (hsum_f.sum_le_tsum (Finset.range M) fun _ _ => by positivity) hs_pos.le
      _ = gaussianL1Const c * s := mul_comm s _
  have hPA_ne : P A ≠ 0 := fun h0 => hA.ne' (by rw [Measure.real, h0, ENNReal.toReal_zero])
  have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hPA_ne
  have hsub_eq : ∫ g, X g ∂(P[|A]) - E = (P.real A)⁻¹ * ∫ g in A, (X g - E) ∂P := by
    have h1 : ∫ g, X g ∂(P[|A]) - E = ∫ g, (X g - E) ∂(P[|A]) := by
      rw [integral_sub Integrable.of_finite (integrable_const E), integral_const,
        probReal_univ, one_smul]
    rw [h1, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; rfl
  rw [hsub_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hA.le)]
  calc (P.real A)⁻¹ * |∫ g in A, (X g - E) ∂P|
      ≤ (P.real A)⁻¹ * ∫ g in A, |X g - E| ∂P :=
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun g => X g - E)) (inv_nonneg.mpr hA.le)
    _ ≤ (P.real A)⁻¹ * ∫ g, |X g - E| ∂P :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral Integrable.of_finite (ae_of_all _ fun _ => abs_nonneg _))
          (inv_nonneg.mpr hA.le)
    _ ≤ (P.real A)⁻¹ * (gaussianL1Const c * s) :=
        mul_le_mul_of_nonneg_left hL1 (inv_nonneg.mpr hA.le)
    _ = (gaussianL1Const c / P.real A) * s := by ring

/-- Expectation of a simple-graph functional `Y` under `rrgMeasure d n` equals the conditional
expectation of any pairing-level lift `X` under `cmMeasure d n` given `IsSimplePairing`. -/
theorem integral_rrg_eq_integral_cond_simple {d n : ℕ}
    {X : RegPairing d n → ℝ} {Y : SimpleGraph (Fin n) → ℝ}
    (hXY : ∀ g : RegPairing d n, SimpleGraph.IsSimplePairing g →
      X g = Y (SimpleGraph.pairingToSimpleGraph g)) :
    ∫ G, Y G ∂rrgMeasure d n =
      ∫ g, X g ∂((cmMeasure d n)[|{σ : RegPairing d n | SimpleGraph.IsSimplePairing σ}]) := by
  classical
  have hYmeas : Measurable Y := fun s _ => (Set.toFinite (Y ⁻¹' s)).measurableSet
  rw [← map_cond_isSimplePairing_cmMeasure d n,
    integral_map (measurable_of_countable _).aemeasurable hYmeas.aestronglyMeasurable]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ g ∂((cmMeasure d n)[|{σ : RegPairing d n | SimpleGraph.IsSimplePairing σ}]),
      SimpleGraph.IsSimplePairing g := by
    rw [ae_iff, ProbabilityTheory.cond, smul_apply,
      Measure.restrict_apply MeasurableSet.of_discrete,
      show ({g : RegPairing d n | ¬ SimpleGraph.IsSimplePairing g} ∩
        {σ : RegPairing d n | SimpleGraph.IsSimplePairing σ}) = ∅ by ext g; simp,
      measure_empty, smul_zero]
  exact h1.mono fun g hg => (hXY g hg).symm

private lemma isProbabilityMeasure_rrgMeasure_eventually {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n in admissibleFilter d, IsProbabilityMeasure (rrgMeasure d n) := by
  obtain ⟨p₀, hp₀, hsimp⟩ := simplicity_prob_lower hd
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
    Filter.mem_inf_of_left hsimp] with n hadm hsp
  have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
  have hPA_ne : (cmMeasure d n) {σ | SimpleGraph.IsSimplePairing σ} ≠ 0 := fun h0 =>
    (lt_of_lt_of_le hp₀ (hsp hadm)).ne' (by rw [Measure.real, h0, ENNReal.toReal_zero])
  have : IsProbabilityMeasure
      ((cmMeasure d n)[|{σ : RegPairing d n | SimpleGraph.IsSimplePairing σ}]) :=
    cond_isProbabilityMeasure hPA_ne
  rw [← map_cond_isSimplePairing_cmMeasure d n]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- Under Gaussian concentration on `CM_{n,d}` for a pairing-level functional `X_n` agreeing with
a simple-graph functional `Y_n` on simple pairings, an asymptotic upper bound
`(1/n) 𝔼_{𝒢_{n,d}}[Y_n] ≤ L - 2ε` implies `ℙ_{𝒢_{n,d}}(Y_n / n ≤ L - ε) → 1`. -/
theorem tendsto_rrg_le_of_expected_gap {d : ℕ} (hd : 3 ≤ d)
    {X : ∀ n, RegPairing d n → ℝ} {Y : ∀ n, SimpleGraph (Fin n) → ℝ}
    (hXY : ∀ n (g : RegPairing d n), SimpleGraph.IsSimplePairing g →
      X n g = Y n (SimpleGraph.pairingToSimpleGraph g))
    {c : ℝ} (hc : 0 < c)
    (htail : ∀ n ≥ 1, ∀ u ≥ 0,
      (cmMeasure d n).real {g | u ≤ |X n g - ∫ τ, X n τ ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ)))
    {L ε : ℝ} (hε : 0 < ε)
    (hexp : ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, Y n G ∂rrgMeasure d n ≤ L - 2 * ε) :
    Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) | Y n G / (n : ℝ) ≤ L - ε})
      (admissibleFilter d) (𝓝 1) := by
  classical
  obtain ⟨p₀, hp₀, hsimp⟩ := simplicity_prob_lower hd
  have hbad_zero : Tendsto (fun n =>
      (rrgMeasure d n).real {G : SimpleGraph (Fin n) | L - ε < Y n G / (n : ℝ)})
      (admissibleFilter d) (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ =>
        (2 / p₀) * Real.exp (-(c * (ε / 2) ^ 2) * (n : ℝ))) (admissibleFilter d) (𝓝 0) := by
      have ha : 0 < c * (ε / 2) ^ 2 := by positivity
      have hexp0 : Tendsto (fun n : ℕ => Real.exp (-(c * (ε / 2) ^ 2) * (n : ℝ)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <| by
          simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
            (neg_lt_zero.mpr ha)
      have h1 : Tendsto (fun n : ℕ => (2 / p₀) * Real.exp (-(c * (ε / 2) ^ 2) * (n : ℝ)))
          atTop (𝓝 0) := by simpa using hexp0.const_mul (2 / p₀)
      exact h1.mono_left inf_le_left
    have hsqrt0 : Tendsto (fun n : ℕ => (gaussianL1Const c / p₀) / Real.sqrt (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hle_ev : ∀ᶠ n in admissibleFilter d,
        (rrgMeasure d n).real {G : SimpleGraph (Fin n) | L - ε < Y n G / (n : ℝ)} ≤
          (2 / p₀) * Real.exp (-(c * (ε / 2) ^ 2) * (n : ℝ)) := by
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
        Filter.mem_inf_of_left hsimp,
        Filter.mem_inf_of_left (hsqrt0.eventually (gt_mem_nhds (half_pos hε))),
        hexp] with n hadm hsp hsq hEn
      have hn1 : 1 ≤ n := by have := hadm.1; have := hadm.2.1; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
      let A : Set (RegPairing d n) := {σ | SimpleGraph.IsSimplePairing σ}
      have hPA : p₀ ≤ (cmMeasure d n).real A := hsp hadm
      have hdiff := abs_integral_cond_sub_le_of_gaussian_tail hc hn1 (htail n hn1)
        (lt_of_lt_of_le hp₀ hPA)
      rw [← integral_rrg_eq_integral_cond_simple (hXY n)] at hdiff
      have hmean_gap : |∫ G, Y n G ∂rrgMeasure d n - ∫ τ, X n τ ∂cmMeasure d n| ≤
          (ε / 2) * (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (gaussianL1Const_nonneg c) hp₀ hPA) hs_pos.le
        have h3 := (div_lt_iff₀ hs_pos).mp hsq
        have h4 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        exact hdiff.trans (h1.trans (by nlinarith))
      have hE_cm : ∫ τ, X n τ ∂cmMeasure d n ≤ (L - 3 * ε / 2) * (n : ℝ) := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos] at hEn
        linarith [(abs_le.mp hmean_gap).1]
      let B : Set (SimpleGraph (Fin n)) := {G | L - ε < Y n G / (n : ℝ)}
      have hmap_eq : (rrgMeasure d n).real B =
          ((cmMeasure d n)[|A]).real (SimpleGraph.pairingToSimpleGraph ⁻¹' B) := by
        rw [← map_cond_isSimplePairing_cmMeasure d n, Measure.real, Measure.real,
          Measure.map_apply (measurable_of_countable _) (Set.toFinite B).measurableSet]
      rw [hmap_eq, Measure.real, ProbabilityTheory.cond, smul_apply,
        Measure.restrict_apply MeasurableSet.of_discrete, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv]
      change ((cmMeasure d n).real A)⁻¹ *
          (cmMeasure d n).real (SimpleGraph.pairingToSimpleGraph ⁻¹' B ∩ A) ≤ _
      have hsub : SimpleGraph.pairingToSimpleGraph ⁻¹' B ∩ A ⊆
          {g : RegPairing d n | ((ε / 2) * (n : ℝ)) ≤ |X n g - ∫ τ, X n τ ∂cmMeasure d n|} := by
        intro g ⟨hgB, hgA⟩
        have hXg : (L - ε) * (n : ℝ) < X n g := by
          rw [hXY n g hgA]; exact (lt_div_iff₀ hn_pos).mp hgB
        exact (show (ε / 2) * (n : ℝ) ≤ X n g - ∫ τ, X n τ ∂cmMeasure d n by linarith).trans
          (le_abs_self _)
      have htail_n := htail n hn1 ((ε / 2) * (n : ℝ)) (by positivity)
      rw [show -c * ((ε / 2) * (n : ℝ)) ^ 2 / (n : ℝ) = -(c * (ε / 2) ^ 2) * (n : ℝ) by
        field_simp [hn_pos.ne']] at htail_n
      calc ((cmMeasure d n).real A)⁻¹ *
            (cmMeasure d n).real (SimpleGraph.pairingToSimpleGraph ⁻¹' B ∩ A)
          ≤ p₀⁻¹ * (2 * Real.exp (-(c * (ε / 2) ^ 2) * (n : ℝ))) :=
            mul_le_mul (inv_anti₀ hp₀ hPA) ((measureReal_mono hsub).trans htail_n)
              measureReal_nonneg (inv_nonneg.mpr hp₀.le)
        _ = (2 / p₀) * Real.exp (-(c * (ε / 2) ^ 2) * (n : ℝ)) := by ring
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hle_ev hupper
  have h1sub : Tendsto (fun n =>
      1 - (rrgMeasure d n).real {G : SimpleGraph (Fin n) | L - ε < Y n G / (n : ℝ)})
      (admissibleFilter d) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero
  refine h1sub.congr' ?_
  filter_upwards [isProbabilityMeasure_rrgMeasure_eventually hd] with n _
  rw [show {G : SimpleGraph (Fin n) | Y n G / (n : ℝ) ≤ L - ε} =
      {G : SimpleGraph (Fin n) | L - ε < Y n G / (n : ℝ)}ᶜ by ext G; simp [not_lt],
    probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]

/-- A high-probability strict upper gap on `log Z_G / n` (treating `Z_G = 0` as `log 0 = -∞`)
contradicts `IsThermoRS`. -/
theorem not_isThermoRS_of_rrg_gap {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    {d : ℕ} (hd : 3 ≤ d) {t : ℝ} {Z : ∀ n, SimpleGraph (Fin n) → ℂ}
    (hcanon : ∀ n, AdmissibleN d n →
      ∀ G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d),
        Z n G = canonicalPartitionFn bk G (t : ℂ))
    {ε : ℝ} (hε : 0 < ε)
    (hgap : Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
      (Z n G).re = 0 ∨ Real.log (Z n G).re / (n : ℝ) ≤ (bk.φ (t : ℂ)).re - ε})
      (admissibleFilter d) (𝓝 1)) :
    ¬ IsThermoRS bk d t := by
  intro hRS
  have hbad := hRS (ε / 2) (half_pos hε)
  have hle_ev : ∀ᶠ n in admissibleFilter d,
      (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
        (Z n G).re = 0 ∨ Real.log (Z n G).re / (n : ℝ) ≤ (bk.φ (t : ℂ)).re - ε} ≤
      (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
        ¬ (0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
          |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) -
            (bk.φ (t : ℂ)).re| < ε / 2)} := by
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
      isProbabilityMeasure_rrgMeasure_eventually hd] with n hadm _
    let Dset : Set (SimpleGraph (Fin n)) := SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d)
    have hDcompl : (rrgMeasure d n).real Dsetᶜ = 0 := by
      rw [Measure.real, rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def,
        ProbabilityTheory.uniformOn, ProbabilityTheory.cond, smul_apply,
        Measure.restrict_apply (Set.toFinite _).measurableSet, Set.compl_inter_self, measure_empty,
        smul_zero, ENNReal.toReal_zero]
    have hsub : {G : SimpleGraph (Fin n) |
        (Z n G).re = 0 ∨ Real.log (Z n G).re / (n : ℝ) ≤ (bk.φ (t : ℂ)).re - ε} ⊆
      {G : SimpleGraph (Fin n) |
        ¬ (0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
          |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) -
            (bk.φ (t : ℂ)).re| < ε / 2)} ∪ Dsetᶜ := by
      intro G hG
      by_cases hGD : G ∈ Dset
      · left; intro ⟨hpos, hlt⟩
        have hEq := hcanon n hadm G hGD
        rcases hG with h0 | hle
        · rw [hEq] at h0; linarith
        · rw [hEq] at hle; linarith [(abs_lt.mp hlt).1]
      · exact Or.inr hGD
    calc (rrgMeasure d n).real _ ≤ (rrgMeasure d n).real (_ ∪ Dsetᶜ) := measureReal_mono hsub
      _ ≤ (rrgMeasure d n).real _ + (rrgMeasure d n).real Dsetᶜ := measureReal_union_le _ _
      _ = (rrgMeasure d n).real _ := by rw [hDcompl, add_zero]
  have : (admissibleFilter d).NeBot := neBot_admissibleFilter hd
  linarith [le_of_tendsto_of_tendsto hgap hbad hle_ev]

/-- Pushforward commutes with binary product measures `Measure.prod`. -/
private theorem prod_map_eq_map_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    (μ.map f).prod (μ.map f) = (μ.prod μ).map (Prod.map f f) := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine Measure.prod_eq (μ := μ.map f) (ν := μ.map f) fun s t hs ht => ?_
  rw [Measure.map_apply (hf.prodMap hf) (hs.prod ht),
    show Prod.map f f ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (f ⁻¹' t) by ext ⟨x, y⟩; simp,
    Measure.prod_prod, Measure.map_apply hf hs, Measure.map_apply hf ht]

/-- If `0 ≤ X ≤ B` and `∫ X = 1`, then `∫ X^m > 0` for all `m ∈ (0, 1]`. -/
theorem integral_rpow_pos_of_integral_eq_one {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X : α → ℝ} {B m : ℝ}
    (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXB : ∀ ω, X ω ≤ B)
    (hX1 : ∫ ω, X ω ∂P = 1) (hm0 : 0 < m) (hm1 : m ≤ 1) :
    0 < ∫ ω, X ω ^ m ∂P := by
  let B' : ℝ := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hIntX : Integrable X P := Integrable.of_bound hXm.aestronglyMeasurable B'
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX0 ω)]; exact (hXB ω).trans (le_max_left B 1))
  have hIntXm : Integrable (fun ω => X ω ^ m) P :=
    Integrable.of_bound (hXm.pow_const m).aestronglyMeasurable (B' ^ m)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hX0 ω) m)]
        exact Real.rpow_le_rpow (hX0 ω) ((hXB ω).trans (le_max_left B 1)) hm0.le)
  have hpt : ∀ ω, B' ^ (m - 1) * X ω ≤ X ω ^ m := fun ω => by
    by_cases h0 : X ω = 0
    · simp [h0, Real.zero_rpow hm0.ne']
    · have hx : 0 < X ω := lt_of_le_of_ne (hX0 ω) (Ne.symm h0)
      have hdiv : (X ω / B') ^ (1 : ℝ) ≤ (X ω / B') ^ m :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hx hB')
          (div_le_one_of_le₀ ((hXB ω).trans (le_max_left B 1)) hB'.le) hm1
      rw [Real.rpow_one, Real.div_rpow hx.le hB'.le,
        div_le_div_iff₀ hB' (Real.rpow_pos_of_pos hB' m)] at hdiv
      have h1 : B' ^ (m - 1) * X ω * B' ≤ X ω ^ m * B' := by
        calc B' ^ (m - 1) * X ω * B' = X ω * (B' ^ (m - 1) * B') := by ring
          _ = X ω * B' ^ m := by rw [← Real.rpow_add_one hB'.ne', sub_add_cancel]
          _ ≤ X ω ^ m * B' := hdiv
      exact le_of_mul_le_mul_right h1 hB'
  have hle := integral_mono (hIntX.const_mul _) hIntXm hpt
  rw [integral_const_mul, hX1, mul_one] at hle
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hB' _) hle

/-- Monotone widening of a high-probability event under `rrgMeasure d n`. -/
theorem tendsto_rrg_of_subset {d : ℕ} (hd : 3 ≤ d)
    {A B : ∀ n, Set (SimpleGraph (Fin n))} (hsub : ∀ n, A n ⊆ B n)
    (hA : Tendsto (fun n => (rrgMeasure d n).real (A n)) (admissibleFilter d) (𝓝 1)) :
    Tendsto (fun n => (rrgMeasure d n).real (B n)) (admissibleFilter d) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds ?_ ?_
  · filter_upwards [isProbabilityMeasure_rrgMeasure_eventually hd] with n _
    exact measureReal_mono (hsub n)
  · filter_upwards [isProbabilityMeasure_rrgMeasure_eventually hd] with n _
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end SharedHelpers

/-! ### 2. Hardcore Fractional-Moment Bridge (Prop. 4.15, Lemma 4.5, Lemma 4.13(i), Cor. 4.14) -/

section HardcoreBridge

/-- A probability law `η` on `ℝ` is compactly supported in `[0, 1)` if there exists `δ > 0`
such that `0 ≤ q ≤ 1 - δ` holds `η`-almost surely. -/
@[expose] def IsCompactlySupportedInUnitHalfOpen (η : ProbabilityMeasure ℝ) : Prop :=
  ∃ δ > 0, ∀ᵐ q ∂(η : Measure ℝ), 0 ≤ q ∧ q ≤ 1 - δ

/-- Hardcore BP vertex factor `V^BP(q) = 1 + λ(α) ∏_i (1 - q_i)` (Section 4.1). -/
@[expose] noncomputable def hardcoreBPVertex (d : ℕ) (α : ℝ) (q : Fin d → ℝ) : ℝ :=
  1 + (hardcoreFugacity d (α : ℂ)).re * ∏ i : Fin d, (1 - q i)

/-- Hardcore BP edge factor `E^BP(q₁, q₂) = 1 - q₁ q₂` (Section 4.1). -/
@[expose] noncomputable def hardcoreBPEdge (q₁ q₂ : ℝ) : ℝ := 1 - q₁ * q₂

/-- Hardcore fractional-moment Bethe functional `ℱ_m(η)` (Section 4.1, Eq. 23). -/
@[expose] noncomputable def hardcoreFracFunctional (d : ℕ) (α m : ℝ)
    (η : ProbabilityMeasure ℝ) : ℝ :=
  (1 / m) * Real.log (∫ q : Fin d → ℝ, (hardcoreBPVertex d α q) ^ m
      ∂Measure.pi (fun _ : Fin d => (η : Measure ℝ))) -
    ((d : ℝ) / (2 * m)) * Real.log (∫ p : ℝ × ℝ, (hardcoreBPEdge p.1 p.2) ^ m
      ∂((η : Measure ℝ).prod (η : Measure ℝ)))

private noncomputable def hcA (α u : ℝ) : ℝ :=
  1 - α / (1 - α) + (α / (1 - α)) * u

private lemma hcA_bounds {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - 2 * α) / (1 - α) ≤ hcA α u ∧ hcA α u ≤ 1 := by
  have h1α : 0 < 1 - α := by linarith
  have hθ : 0 < α / (1 - α) := div_pos hα h1α
  have heq : 1 - α / (1 - α) = (1 - 2 * α) / (1 - α) := by field_simp [h1α.ne']; ring
  unfold hcA
  constructor
  · rw [heq]; nlinarith
  · nlinarith

private lemma hcA_pos {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (μ : Simplex Bool) :
    0 < hcA α (μ.1 true) :=
  lt_of_lt_of_le (div_pos (by linarith) (by linarith))
    (hcA_bounds hα hα2 (μ.2.1 true) (simplex_coord_le_one' μ true)).1

private lemma continuous_hcA (α : ℝ) : Continuous (fun μ : Simplex Bool => hcA α (μ.1 true)) :=
  continuous_const.add (continuous_const.mul (continuous_simplex_coord' true))

private lemma hcZ_pos_and_lintegral_one {α m : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hm : 0 < m)
    (ν : ProbabilityMeasure (Simplex Bool)) :
    let Z : ℝ := ∫ μ : Simplex Bool, (hcA α (μ.1 true)) ^ m ∂(ν : Measure (Simplex Bool))
    0 < Z ∧ ∫⁻ μ : Simplex Bool, ENNReal.ofReal ((hcA α (μ.1 true)) ^ m / Z)
      ∂(ν : Measure (Simplex Bool)) = 1 := by
  intro Z
  let c : ℝ := (1 - 2 * α) / (1 - α)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have hInt : Integrable (fun μ : Simplex Bool => (hcA α (μ.1 true)) ^ m)
      (ν : Measure (Simplex Bool)) :=
    Integrable.of_bound
      ((continuous_hcA α).rpow_const fun _ => Or.inr hm.le).aestronglyMeasurable 1
      (ae_of_all _ fun μ => by
        have hb := hcA_bounds hα hα2 (μ.2.1 true) (simplex_coord_le_one' μ true)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hcA_pos hα hα2 μ).le m)]
        exact Real.rpow_le_one (hcA_pos hα hα2 μ).le hb.2 hm.le)
  have hZ : 0 < Z := by
    have hle := integral_mono (integrable_const (c ^ m)) hInt fun μ =>
      Real.rpow_le_rpow hc.le
        (hcA_bounds hα hα2 (μ.2.1 true) (simplex_coord_le_one' μ true)).1 hm.le
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hc m) hle
  refine ⟨hZ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.div_const Z)
    (ae_of_all _ fun μ => div_nonneg (Real.rpow_nonneg (hcA_pos hα hα2 μ).le m) hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- Tilted BP message law `η_m` associated with `ν ∈ 𝒫_{π_α}`: the law of `Q = u / a(u)` under
`ν_m(du) ∝ a(u)^m ν(du)` where `a(u) = 1 - θ + θ u` and `θ = α / (1 - α)` (Section 4.2). -/
@[expose] noncomputable def hardcoreTiltLaw (α m : ℝ)
    (ν : ProbabilityMeasure (Simplex Bool)) : ProbabilityMeasure ℝ :=
  if h : 0 < α ∧ α < 1 / 2 ∧ 0 < m then
    let a : Simplex Bool → ℝ := fun μ => 1 - α / (1 - α) + (α / (1 - α)) * μ.1 true
    let Z : ℝ := ∫ μ : Simplex Bool, (a μ) ^ m ∂(ν : Measure (Simplex Bool))
    let w : Simplex Bool → ℝ≥0∞ := fun μ => ENNReal.ofReal ((a μ) ^ m / Z)
    let Q : Simplex Bool → ℝ := fun μ => μ.1 true / a μ
    let νm : Measure (Simplex Bool) := (ν : Measure (Simplex Bool)).withDensity w
    have hcoord : Continuous (fun μ : Simplex Bool => μ.1 true) :=
      (continuous_apply true).comp continuous_subtype_val
    have ha_cont : Continuous a := continuous_const.add (continuous_const.mul hcoord)
    have h1α : 0 < 1 - α := by linarith [h.2.1]
    have hc : 0 < (1 - 2 * α) / (1 - α) := div_pos (by linarith [h.2.1]) h1α
    have hab : ∀ μ : Simplex Bool, (1 - 2 * α) / (1 - α) ≤ a μ ∧ a μ ≤ 1 := fun μ => by
      have hu0 : 0 ≤ μ.1 true := μ.2.1 true
      have hu1 : μ.1 true ≤ 1 := by
        have := μ.2.2; rw [Fintype.sum_bool] at this; linarith [μ.2.1 false]
      have hθ : 0 < α / (1 - α) := div_pos h.1 h1α
      have heq : 1 - α / (1 - α) = (1 - 2 * α) / (1 - α) := by field_simp [h1α.ne']; ring
      exact ⟨by dsimp only [a]; rw [heq]; nlinarith, by dsimp only [a]; nlinarith⟩
    have hInt : Integrable (fun μ : Simplex Bool => (a μ) ^ m) (ν : Measure (Simplex Bool)) :=
      Integrable.of_bound (ha_cont.rpow_const fun _ => Or.inr h.2.2.le).aestronglyMeasurable 1
        (ae_of_all _ fun μ => by
          have hap : 0 < a μ := lt_of_lt_of_le hc (hab μ).1
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hap.le m)]
          exact Real.rpow_le_one hap.le (hab μ).2 h.2.2.le)
    have hZ : 0 < Z := by
      have hle := integral_mono (integrable_const (((1 - 2 * α) / (1 - α)) ^ m)) hInt fun μ =>
        Real.rpow_le_rpow hc.le (hab μ).1 h.2.2.le
      rw [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hc m) hle
    have hνm : IsProbabilityMeasure νm := by
      refine ⟨?_⟩
      rw [withDensity_apply _ .univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hInt.div_const Z) (ae_of_all _ fun μ =>
          div_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hc (hab μ).1).le m) hZ.le),
        integral_div, div_self hZ.ne', ENNReal.ofReal_one]
    have hQm : Measurable Q := hcoord.measurable.div ha_cont.measurable
    ⟨νm.map Q, (Measure.isProbabilityMeasure_map_iff hQm.aemeasurable).mpr hνm⟩
  else
    ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩

/-- **External literature hypothesis (Lemma 4.5, adapting Lelarge–Oulamara 2018)**:
for `d ≥ 3`, `α ∈ (0, 1/2)`, `m ∈ (0, 1)`, and any probability law `η` compactly supported in
`[0, 1)`, `limsup_{n → ∞} n⁻¹ 𝔼_{𝒢_{n,d}}[log Z_G(α)] ≤ ℱ_m(η)`. -/
@[expose] def LelargeOulamara2018Hyp : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (α : ℝ), 0 < α → α < 1 / 2 →
    ∀ (η : ProbabilityMeasure ℝ), IsCompactlySupportedInUnitHalfOpen η →
    ∀ (m : ℝ), 0 < m → m < 1 →
    ∀ ε > 0, ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n ≤
        hardcoreFracFunctional d α m η + ε

private lemma hardcoreFugacity_re {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    (hardcoreFugacity d (α : ℂ)).re = α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d ∧
      (hardcoreFugacity d (α : ℂ)).re = (α / (1 - α)) / (1 - α / (1 - α)) ^ d := by
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 1 - 2 * α := by linarith
  have hC : hardcoreFugacity d (α : ℂ) =
      ((α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d : ℝ) : ℂ) := by
    simp [hardcoreFugacity]
  have hre : (hardcoreFugacity d (α : ℂ)).re = α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d := by
    rw [hC, Complex.ofReal_re]
  refine ⟨hre, hre.trans ?_⟩
  have h1mθ : 1 - α / (1 - α) = (1 - 2 * α) / (1 - α) := by field_simp [h1α.ne']; ring
  rw [h1mθ, div_pow, show (1 - α) ^ d = (1 - α) ^ (d - 1) * (1 - α) by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]]
  field_simp [h1α.ne', h2α.ne']

private lemma hardcorePhi_re (d : ℕ) {α : ℝ} (hα2 : α < 1 / 2) :
    (hardcorePhi d (α : ℂ)).re =
      ((d : ℝ) - 1) * Real.log (1 - α) - (d : ℝ) / 2 * Real.log (1 - 2 * α) := by
  have h1α : (0 : ℝ) ≤ 1 - α := by linarith
  have h2α : (0 : ℝ) ≤ 1 - 2 * α := by linarith
  have hC : hardcorePhi d (α : ℂ) =
      ((((d : ℝ) - 1) * Real.log (1 - α) - (d : ℝ) / 2 * Real.log (1 - 2 * α) : ℝ) : ℂ) := by
    simp only [hardcorePhi, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h1α,
      show (1 : ℂ) - 2 * (α : ℂ) = ((1 - 2 * α : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log h2α]
  rw [hC, Complex.ofReal_re]

private lemma hardcoreKernel_M_re (d : ℕ) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    ((hardcoreKernel d).M (α : ℂ) false false).re = (1 - 2 * α) / (1 - α) ^ 2 ∧
    ((hardcoreKernel d).M (α : ℂ) false true).re = 1 / (1 - α) ∧
    ((hardcoreKernel d).M (α : ℂ) true false).re = 1 / (1 - α) ∧
    ((hardcoreKernel d).M (α : ℂ) true true).re = 0 := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1αC : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) - α ≠ 0 by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hC : (hardcoreKernel d).M (α : ℂ) false false =
        (((1 - 2 * α) / (1 - α) ^ 2 : ℝ) : ℂ) := by
      rw [BetheKernel.M, hardcoreKernel_π_false]; change (1 - 2 * (α : ℂ)) / ((1 - α) * (1 - α)) = _
      push_cast; field_simp [h1αC]
    rw [hC, Complex.ofReal_re]
  · have hC : (hardcoreKernel d).M (α : ℂ) false true = ((1 / (1 - α) : ℝ) : ℂ) := by
      rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
      change (α : ℂ) / ((1 - α) * α) = _; push_cast; field_simp [hαC, h1αC]
    rw [hC, Complex.ofReal_re]
  · have hC : (hardcoreKernel d).M (α : ℂ) true false = ((1 / (1 - α) : ℝ) : ℂ) := by
      rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
      change (α : ℂ) / (α * (1 - α)) = _; push_cast; field_simp [hαC, h1αC]
    rw [hC, Complex.ofReal_re]
  · simp [BetheKernel.M, hardcoreKernel]

private lemma hardcore_cavity_pointwise {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) (hα2 : α < 1 / 2) :
    (∀ μ : Fin d → Simplex Bool,
      0 ≤ cavityVertexFactor (hardcoreKernel d) d α μ ∧
      cavityVertexFactor (hardcoreKernel d) d α μ ≤ 2 / (1 - α) ^ (d - 1) ∧
      hardcoreBPVertex d α (fun i => (μ i).1 true / hcA α ((μ i).1 true)) =
        (1 - α) ^ (d - 1) * cavityVertexFactor (hardcoreKernel d) d α μ /
          ∏ i : Fin d, hcA α ((μ i).1 true)) ∧
    (∀ μ₁ μ₂ : Simplex Bool,
      0 ≤ cavityEdgeFactor (hardcoreKernel d) α μ₁ μ₂ ∧
      cavityEdgeFactor (hardcoreKernel d) α μ₁ μ₂ ≤ 2 / (1 - α) ^ 2 ∧
      hardcoreBPEdge (μ₁.1 true / hcA α (μ₁.1 true)) (μ₂.1 true / hcA α (μ₂.1 true)) =
        (1 - 2 * α) * cavityEdgeFactor (hardcoreKernel d) α μ₁ μ₂ /
          (hcA α (μ₁.1 true) * hcA α (μ₂.1 true))) := by
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 1 - 2 * α := by linarith
  have hθ1 : 0 < 1 - α / (1 - α) := by
    rw [show 1 - α / (1 - α) = (1 - 2 * α) / (1 - α) by field_simp [h1α.ne']; ring]
    exact div_pos h2α h1α
  obtain ⟨hMff, hMft, hMtf, hMtt⟩ := hardcoreKernel_M_re d hα hα2
  have hfalse : ∀ μ : Simplex Bool, μ.1 false = 1 - μ.1 true := fun μ => by
    have := μ.2.2; rw [Fintype.sum_bool] at this; linarith
  have hrowF : ∀ μ : Simplex Bool,
      ∑ b : Bool, ((hardcoreKernel d).M (α : ℂ) false b).re * μ.1 b =
        hcA α (μ.1 true) / (1 - α) := fun μ => by
    rw [Fintype.sum_bool, hMft, hMff, hfalse μ]; unfold hcA
    field_simp [h1α.ne']; ring
  have hrowT : ∀ μ : Simplex Bool,
      ∑ b : Bool, ((hardcoreKernel d).M (α : ℂ) true b).re * μ.1 b =
        (1 - μ.1 true) / (1 - α) := fun μ => by
    rw [Fintype.sum_bool, hMtt, hMtf, hfalse μ]; ring
  constructor
  · intro μ
    have hVeq : cavityVertexFactor (hardcoreKernel d) d α μ =
        ((∏ i : Fin d, hcA α ((μ i).1 true)) +
          (α / (1 - α)) * ∏ i : Fin d, (1 - (μ i).1 true)) / (1 - α) ^ (d - 1) := by
      rw [cavityVertexFactor, Fintype.sum_bool, hardcoreKernel_π_true, hardcoreKernel_π_false]
      simp_rw [hrowT, hrowF, Complex.ofReal_re, show ((1 : ℂ) - (α : ℂ)).re = 1 - α by simp,
        Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
      rw [show (1 - α) ^ d = (1 - α) ^ (d - 1) * (1 - α) by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]]
      field_simp [h1α.ne']; ring
    have hpA_pos : 0 < ∏ i : Fin d, hcA α ((μ i).1 true) :=
      Finset.prod_pos fun i _ => hcA_pos hα hα2 (μ i)
    have hpA_le : ∏ i : Fin d, hcA α ((μ i).1 true) ≤ 1 := by
      simpa using Finset.prod_le_prod₀ (fun i _ => (hcA_pos hα hα2 (μ i)).le)
        (fun i _ => (hcA_bounds hα hα2 ((μ i).2.1 true) (simplex_coord_le_one' (μ i) true)).2)
    have hpU_nn : 0 ≤ ∏ i : Fin d, (1 - (μ i).1 true) :=
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr (simplex_coord_le_one' (μ i) true)
    have hpU_le : ∏ i : Fin d, (1 - (μ i).1 true) ≤ 1 := by
      simpa using Finset.prod_le_prod₀
        (fun i _ => sub_nonneg.mpr (simplex_coord_le_one' (μ i) true))
        (fun i _ => sub_le_self _ ((μ i).2.1 true))
    refine ⟨?_, ?_, ?_⟩
    · rw [hVeq]; exact div_nonneg (add_nonneg hpA_pos.le (mul_nonneg (div_nonneg hα.le h1α.le)
        hpU_nn)) (pow_nonneg h1α.le _)
    · rw [hVeq]; refine div_le_div_of_nonneg_right ?_ (pow_nonneg h1α.le _)
      have hθle : α / (1 - α) ≤ 1 := (div_le_one h1α).mpr (by linarith)
      nlinarith
    · rw [hardcoreBPVertex, (hardcoreFugacity_re hd hα hα2).2, hVeq]
      have hfac : ∀ i : Fin d, 1 - (μ i).1 true / hcA α ((μ i).1 true) =
          (1 - α / (1 - α)) * (1 - (μ i).1 true) / hcA α ((μ i).1 true) := fun i => by
        have ha := (hcA_pos hα hα2 (μ i)).ne'
        rw [eq_div_iff ha, sub_mul, div_mul_cancel₀ _ ha]; unfold hcA; ring
      simp_rw [hfac, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
      have hθd : (1 - α / (1 - α)) ^ d ≠ 0 := pow_ne_zero d hθ1.ne'
      have hcancel : (α / (1 - α)) / (1 - α / (1 - α)) ^ d *
          ((1 - α / (1 - α)) ^ d * (∏ i : Fin d, (1 - (μ i).1 true)) /
            ∏ i : Fin d, hcA α ((μ i).1 true)) =
          (α / (1 - α)) * (∏ i : Fin d, (1 - (μ i).1 true)) /
            ∏ i : Fin d, hcA α ((μ i).1 true) := by
        rw [div_mul_div_comm, mul_left_comm, mul_div_mul_left _ _ hθd]
      rw [hcancel]
      field_simp [hpA_pos.ne', h1α.ne']
  · intro μ₁ μ₂
    have ha1 := hcA_pos hα hα2 μ₁; have ha2 := hcA_pos hα hα2 μ₂
    have hu10 := μ₁.2.1 true; have hu11 := simplex_coord_le_one' μ₁ true
    have hu20 := μ₂.2.1 true; have hu21 := simplex_coord_le_one' μ₂ true
    have hEeq : cavityEdgeFactor (hardcoreKernel d) α μ₁ μ₂ =
        (hcA α (μ₁.1 true) * hcA α (μ₂.1 true) - μ₁.1 true * μ₂.1 true) / (1 - 2 * α) := by
      simp only [cavityEdgeFactor, Fintype.sum_bool, hMff, hMft, hMtf, hMtt,
        hfalse μ₁, hfalse μ₂]
      unfold hcA
      have h2α' : (1 : ℝ) - α * 2 ≠ 0 := by linarith
      field_simp [h1α.ne', h2α.ne', h2α']; ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [cavityEdgeFactor, Fintype.sum_bool, hMff, hMft, hMtf, hMtt,
        hfalse μ₁, hfalse μ₂]
      have h1 : 0 ≤ (1 - 2 * α) / (1 - α) ^ 2 := div_nonneg h2α.le (sq_nonneg _)
      have h2 : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one h1α.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hu11) (sub_nonneg.mpr hu21),
        mul_nonneg hu10 (sub_nonneg.mpr hu21), mul_nonneg (sub_nonneg.mpr hu11) hu20]
    · simp only [cavityEdgeFactor, Fintype.sum_bool, hMff, hMft, hMtf, hMtt,
        hfalse μ₁, hfalse μ₂]
      have hnum : (1 - μ₁.1 true) * (1 - 2 * α) * (1 - μ₂.1 true) +
          (1 - α) * (μ₁.1 true * (1 - μ₂.1 true) + (1 - μ₁.1 true) * μ₂.1 true) ≤ 2 := by
        nlinarith [mul_nonneg hu10 hu20, mul_nonneg (sub_nonneg.mpr hu11) (sub_nonneg.mpr hu21)]
      have hrew : μ₁.1 true * 0 * μ₂.1 true + μ₁.1 true * (1 / (1 - α)) * (1 - μ₂.1 true) +
          ((1 - μ₁.1 true) * (1 / (1 - α)) * μ₂.1 true +
            (1 - μ₁.1 true) * ((1 - 2 * α) / (1 - α) ^ 2) * (1 - μ₂.1 true)) =
          ((1 - μ₁.1 true) * (1 - 2 * α) * (1 - μ₂.1 true) +
            (1 - α) * (μ₁.1 true * (1 - μ₂.1 true) + (1 - μ₁.1 true) * μ₂.1 true)) /
            (1 - α) ^ 2 := by field_simp [h1α.ne']; ring
      rw [hrew]; exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    · rw [hardcoreBPEdge, hEeq]; field_simp [ha1.ne', ha2.ne', h2α.ne']

private lemma continuous_hcVertex (d : ℕ) (α : ℝ) :
    Continuous (cavityVertexFactor (hardcoreKernel d) d α) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
    continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((continuous_simplex_coord' b).comp (continuous_apply i)))

private lemma continuous_hcEdge (d : ℕ) (α : ℝ) :
    Continuous (fun p : Simplex Bool × Simplex Bool =>
      cavityEdgeFactor (hardcoreKernel d) α p.1 p.2) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (((continuous_simplex_coord' a).comp continuous_fst).mul continuous_const).mul
      ((continuous_simplex_coord' b).comp continuous_snd)

private lemma hcKernel_props (d : ℕ) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    (∀ a b : Bool, ((hardcoreKernel d).P (α : ℂ) a b).im = 0) ∧
    (∀ a : Bool, 0 < ((hardcoreKernel d).π (α : ℂ) a).re) ∧
    ∑ a : Bool, ((hardcoreKernel d).π (α : ℂ) a).re = 1 :=
  ⟨fun a b => by cases a <;> cases b <;> simp [hardcoreKernel],
    fun a => by cases a <;> simp [hardcoreKernel_π_false, hardcoreKernel_π_true, hα,
      (by linarith : (0 : ℝ) < 1 - α)],
    by rw [Fintype.sum_bool, hardcoreKernel_π_false, hardcoreKernel_π_true]; simp⟩

/-- **Proposition 4.15 (Eq. 23)**: for every `d ≥ 1`, `α ∈ (0, 1/2)`, `m ∈ (0, 1]`, and
`ν ∈ 𝒫_{π_α}`, the fractional-moment functional at the tilted law `η_m` equals
`φ_d(α) + (1/m) log 𝔼[V_{d,α}^m] - (d/(2m)) log 𝔼[E_α^m]`. -/
theorem hardcore_nu_eta_fractional_correspondence {d : ℕ} (hd : 1 ≤ d) {α m : ℝ}
    (hα : 0 < α) (hα2 : α < 1 / 2) (hm0 : 0 < m) (hm1 : m ≤ 1)
    {ν : ProbabilityMeasure (Simplex Bool)}
    (hν : ν ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α : ℂ) a).re)) :
    hardcoreFracFunctional d α m (hardcoreTiltLaw α m ν) =
      (hardcorePhi d (α : ℂ)).re +
        (1 / m) * Real.log (∫ μ : Fin d → Simplex Bool,
          (cavityVertexFactor (hardcoreKernel d) d α μ) ^ m
          ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex Bool)))) -
        ((d : ℝ) / (2 * m)) * Real.log (∫ p : Simplex Bool × Simplex Bool,
          (cavityEdgeFactor (hardcoreKernel d) α p.1 p.2) ^ m
          ∂((ν : Measure (Simplex Bool)).prod (ν : Measure (Simplex Bool)))) := by
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 1 - 2 * α := by linarith
  obtain ⟨hPreal, hπpos, hπsum⟩ := hcKernel_props d hα hα2
  obtain ⟨hVpt, hEpt⟩ := hardcore_cavity_pointwise hd hα hα2
  let νm₀ : Measure (Simplex Bool) := (ν : Measure (Simplex Bool))
  let Z : ℝ := ∫ μ : Simplex Bool, (hcA α (μ.1 true)) ^ m ∂νm₀
  have hZ : 0 < Z := (hcZ_pos_and_lintegral_one hα hα2 hm0 ν).1
  let w : Simplex Bool → ℝ≥0∞ := fun μ => ENNReal.ofReal ((hcA α (μ.1 true)) ^ m / Z)
  let Q : Simplex Bool → ℝ := fun μ => μ.1 true / hcA α (μ.1 true)
  have hw_meas : Measurable w :=
    (((continuous_hcA α).rpow_const fun _ => Or.inr hm0.le).div_const Z).measurable.ennreal_ofReal
  have hw1 : ∫⁻ μ, w μ ∂νm₀ = 1 := (hcZ_pos_and_lintegral_one hα hα2 hm0 ν).2
  have hQm : Measurable Q :=
    (continuous_simplex_coord' true).measurable.div (continuous_hcA α).measurable
  have hη : ((hardcoreTiltLaw α m ν : ProbabilityMeasure ℝ) : Measure ℝ) =
      (νm₀.withDensity w).map Q := by
    simp only [hardcoreTiltLaw, hα, hα2, hm0, and_self, ↓reduceDIte]; rfl
  have : IsProbabilityMeasure (νm₀.withDensity w) :=
    ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ]; exact hw1⟩
  -- Vertex moment identity
  have hV_int : ∫ q : Fin d → ℝ, (hardcoreBPVertex d α q) ^ m
      ∂Measure.pi (fun _ : Fin d => ((hardcoreTiltLaw α m ν : ProbabilityMeasure ℝ) : Measure ℝ)) =
      ((1 - α) ^ (m * ((d : ℝ) - 1)) / Z ^ d) * ∫ μ : Fin d → Simplex Bool,
        (cavityVertexFactor (hardcoreKernel d) d α μ) ^ m ∂Measure.pi (fun _ : Fin d => νm₀) := by
    have hVcont : Continuous (fun q : Fin d → ℝ => (hardcoreBPVertex d α q) ^ m) :=
      (continuous_const.add (continuous_const.mul (continuous_finsetProd _ fun i _ =>
        continuous_const.sub (continuous_apply i)))).rpow_const fun _ => Or.inr hm0.le
    have hQpi : Measurable (fun (μ : Fin d → Simplex Bool) (i : Fin d) => Q (μ i)) :=
      Measurable.of_eval fun i => hQm.comp (measurable_pi_apply i)
    have hwp : Measurable (fun x : Fin d → Simplex Bool => ∏ i : Fin d, w (x i)) :=
      Finset.measurable_prod _ fun i _ => hw_meas.comp (measurable_pi_apply i)
    rw [hη, pi_map_eq_map_pi d (νm₀.withDensity w) hQm,
      integral_map hQpi.aemeasurable hVcont.aestronglyMeasurable,
      pi_withDensity_eq_withDensity_pi d νm₀ hw_meas hw1,
      integral_withDensity_eq_integral_toReal_smul hwp
        (ae_of_all _ fun _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_prod, w]
    have hprod_w : (∏ i : Fin d, (ENNReal.ofReal ((hcA α ((μ i).1 true)) ^ m / Z)).toReal) =
        (∏ i : Fin d, (hcA α ((μ i).1 true)) ^ m) / Z ^ d := by
      rw [Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal
          (div_nonneg (Real.rpow_nonneg (hcA_pos hα hα2 (μ i)).le m) hZ.le),
        Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    rw [hprod_w, (hVpt μ).2.2]
    have hpA : 0 < ∏ i : Fin d, hcA α ((μ i).1 true) :=
      Finset.prod_pos fun i _ => hcA_pos hα hα2 (μ i)
    have hpowA : ∀ s : Finset (Fin d), (∏ i ∈ s, hcA α ((μ i).1 true)) ^ m =
        ∏ i ∈ s, (hcA α ((μ i).1 true)) ^ m := fun s => by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hcA_pos hα hα2 (μ a)).le
            (Finset.prod_nonneg fun i _ => (hcA_pos hα hα2 (μ i)).le), ih]
    rw [Real.div_rpow (mul_nonneg (pow_nonneg h1α.le _) (hVpt μ).1) hpA.le,
      Real.mul_rpow (pow_nonneg h1α.le _) (hVpt μ).1, hpowA Finset.univ,
      ← Real.rpow_natCast (1 - α) (d - 1), ← Real.rpow_mul h1α.le,
      Nat.cast_sub hd, Nat.cast_one, mul_comm ((d : ℝ) - 1) m]
    have hApow_pos : 0 < ∏ i : Fin d, (hcA α ((μ i).1 true)) ^ m :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hcA_pos hα hα2 (μ i)) m
    field_simp [hApow_pos.ne', hZ.ne']
  -- Edge moment identity
  have hE_int : ∫ p : ℝ × ℝ, (hardcoreBPEdge p.1 p.2) ^ m
      ∂(((hardcoreTiltLaw α m ν : ProbabilityMeasure ℝ) : Measure ℝ).prod
        ((hardcoreTiltLaw α m ν : ProbabilityMeasure ℝ) : Measure ℝ)) =
      ((1 - 2 * α) ^ m / Z ^ 2) * ∫ p : Simplex Bool × Simplex Bool,
        (cavityEdgeFactor (hardcoreKernel d) α p.1 p.2) ^ m ∂(νm₀.prod νm₀) := by
    have hEcont : Continuous (fun p : ℝ × ℝ => (hardcoreBPEdge p.1 p.2) ^ m) :=
      (continuous_const.sub (continuous_fst.mul continuous_snd)).rpow_const fun _ => Or.inr hm0.le
    have hwp2 : Measurable (fun p : Simplex Bool × Simplex Bool => w p.1 * w p.2) :=
      (hw_meas.comp measurable_fst).mul (hw_meas.comp measurable_snd)
    rw [hη, prod_map_eq_map_prod (νm₀.withDensity w) hQm,
      integral_map (hQm.prodMap hQm).aemeasurable hEcont.aestronglyMeasurable,
      prod_withDensity_eq_withDensity_prod νm₀ hw_meas hw1,
      integral_withDensity_eq_integral_toReal_smul hwp2
        (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_mul, w,
      ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (hcA_pos hα hα2 p.1).le m) hZ.le),
      ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (hcA_pos hα hα2 p.2).le m) hZ.le)]
    dsimp only [Prod.map, Q]
    rw [(hEpt p.1 p.2).2.2]
    have ha1 := hcA_pos hα hα2 p.1; have ha2 := hcA_pos hα hα2 p.2
    rw [Real.div_rpow (mul_nonneg h2α.le (hEpt p.1 p.2).1) (mul_pos ha1 ha2).le,
      Real.mul_rpow h2α.le (hEpt p.1 p.2).1, Real.mul_rpow ha1.le ha2.le]
    have ha1m := (Real.rpow_pos_of_pos ha1 m).ne'; have ha2m := (Real.rpow_pos_of_pos ha2 m).ne'
    field_simp [ha1m, ha2m, hZ.ne']
  -- Combine via logarithms
  have hV_pos := integral_rpow_pos_of_integral_eq_one (continuous_hcVertex d α).measurable
    (fun μ => (hVpt μ).1) (fun μ => (hVpt μ).2.1)
    (integral_cavityVertexFactor_eq_one (hardcoreKernel d) d hPreal hπpos hπsum hν) hm0 hm1
  have hE_pos := integral_rpow_pos_of_integral_eq_one (continuous_hcEdge d α).measurable
    (fun p => (hEpt p.1 p.2).1) (fun p => (hEpt p.1 p.2).2.1)
    (integral_cavityEdgeFactor_eq_one (hardcoreKernel d) hPreal hπpos hπsum hν) hm0 hm1
  rw [hardcoreFracFunctional, hV_int, hE_int, hardcorePhi_re d hα2,
    Real.log_mul (div_pos (Real.rpow_pos_of_pos h1α _) (pow_pos hZ d)).ne' hV_pos.ne',
    Real.log_div (Real.rpow_pos_of_pos h1α _).ne' (pow_pos hZ d).ne',
    Real.log_rpow h1α, Real.log_pow,
    Real.log_mul (div_pos (Real.rpow_pos_of_pos h2α _) (pow_pos hZ 2)).ne' hE_pos.ne',
    Real.log_div (Real.rpow_pos_of_pos h2α _).ne' (pow_pos hZ 2).ne',
    Real.log_rpow h2α, Real.log_pow]
  push_cast
  field_simp [hm0.ne']; ring

/-- Left derivative at `m = 1` of the hardcore fractional-moment functional along the tilted
family `η_m` equals `ℬ_{d,α}(ν)`, and its value at `m = 1` is `φ_d(α)` (Prop. 4.15, Eq. 24). -/
theorem hasDerivWithinAt_hardcoreFracFunctional_tilt {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) (hα2 : α < 1 / 2) {ν : ProbabilityMeasure (Simplex Bool)}
    (hν : ν ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α : ℂ) a).re)) :
    hardcoreFracFunctional d α 1 (hardcoreTiltLaw α 1 ν) = (hardcorePhi d (α : ℂ)).re ∧
    HasDerivWithinAt (fun m : ℝ => hardcoreFracFunctional d α m (hardcoreTiltLaw α m ν))
      (betheFunctionalInt (hardcoreKernel d) d α ν) (Set.Iio 1) 1 := by
  obtain ⟨hPreal, hπpos, hπsum⟩ := hcKernel_props d hα hα2
  obtain ⟨hVpt, hEpt⟩ := hardcore_cavity_pointwise hd hα hα2
  have hV1 := integral_cavityVertexFactor_eq_one (hardcoreKernel d) d hPreal hπpos hπsum hν
  have hE1 := integral_cavityEdgeFactor_eq_one (hardcoreKernel d) hPreal hπpos hπsum hν
  have hval1 : hardcoreFracFunctional d α 1 (hardcoreTiltLaw α 1 ν) =
      (hardcorePhi d (α : ℂ)).re := by
    rw [hardcore_nu_eta_fractional_correspondence hd hα hα2 zero_lt_one le_rfl hν]
    simp [hV1, hE1]
  refine ⟨hval1, ?_⟩
  have hdV := hasDerivWithinAt_inv_mul_log_integral_rpow (continuous_hcVertex d α).measurable
    (fun μ => (hVpt μ).1) (fun μ => (hVpt μ).2.1) hV1
  have hdE := hasDerivWithinAt_inv_mul_log_integral_rpow (continuous_hcEdge d α).measurable
    (fun p => (hEpt p.1 p.2).1) (fun p => (hEpt p.1 p.2).2.1) hE1
  have hdRHS : HasDerivWithinAt (fun m : ℝ => (hardcorePhi d (α : ℂ)).re +
      (1 / m) * Real.log (∫ μ, (cavityVertexFactor (hardcoreKernel d) d α μ) ^ m
        ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex Bool)))) -
      ((d : ℝ) / (2 * m)) * Real.log (∫ p : Simplex Bool × Simplex Bool,
        (cavityEdgeFactor (hardcoreKernel d) α p.1 p.2) ^ m
        ∂((ν : Measure (Simplex Bool)).prod (ν : Measure (Simplex Bool)))))
      (betheFunctionalInt (hardcoreKernel d) d α ν) (Set.Iio 1) 1 := by
    have hcomb := ((hasDerivWithinAt_const (1 : ℝ) (Set.Iio 1) (hardcorePhi d (α : ℂ)).re).add
      hdV).sub (hdE.const_mul ((d : ℝ) / 2))
    rw [zero_add] at hcomb
    exact hcomb.congr
      (fun m _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      (by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  have heq : (fun m : ℝ => hardcoreFracFunctional d α m (hardcoreTiltLaw α m ν)) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun m : ℝ => (hardcorePhi d (α : ℂ)).re +
        (1 / m) * Real.log (∫ μ, (cavityVertexFactor (hardcoreKernel d) d α μ) ^ m
          ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex Bool)))) -
        ((d : ℝ) / (2 * m)) * Real.log (∫ p : Simplex Bool × Simplex Bool,
          (cavityEdgeFactor (hardcoreKernel d) α p.1 p.2) ^ m
          ∂((ν : Measure (Simplex Bool)).prod (ν : Measure (Simplex Bool))))) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with m hm
    exact hardcore_nu_eta_fractional_correspondence hd hα hα2 hm.1 hm.2.le hν
  exact hdRHS.congr_of_eventuallyEq heq (by rw [hval1]; simp [hV1, hE1])

private noncomputable def hcShrink (α δ : ℝ) (μ : Simplex Bool) : Simplex Bool :=
  if h : 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ δ ∧ δ ≤ 1 then
    ⟨fun a => (1 - δ) * μ.1 a + δ * (if a then α else 1 - α),
      fun a => by
        cases a <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          exact add_nonneg (mul_nonneg (by linarith) (μ.2.1 _)) (mul_nonneg h.2.2.1 (by linarith)),
      by rw [Fintype.sum_bool]; have := μ.2.2; rw [Fintype.sum_bool] at this; dsimp; nlinarith⟩
  else μ

private lemma continuous_hcShrink (α δ : ℝ) : Continuous (hcShrink α δ) := by
  by_cases h : 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ δ ∧ δ ≤ 1
  · have heq : hcShrink α δ = fun μ : Simplex Bool =>
        ⟨fun a => (1 - δ) * μ.1 a + δ * (if a then α else 1 - α),
          fun a => by
            cases a <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
              exact add_nonneg (mul_nonneg (by linarith) (μ.2.1 _))
                (mul_nonneg h.2.2.1 (by linarith)),
          by rw [Fintype.sum_bool]; have := μ.2.2; rw [Fintype.sum_bool] at this; dsimp;
             nlinarith⟩ := by funext μ; simp only [hcShrink, h, and_self, ↓reduceDIte]
    rw [heq]
    exact Continuous.subtype_mk (continuous_pi fun a =>
      (continuous_const.mul (continuous_simplex_coord' a)).add continuous_const) _
  · have heq : hcShrink α δ = id := by funext μ; simp only [hcShrink, h, ↓reduceDIte, id]
    rw [heq]; exact continuous_id

private noncomputable def hcShrinkLaw (α δ : ℝ) (ν : ProbabilityMeasure (Simplex Bool)) :
    ProbabilityMeasure (Simplex Bool) :=
  ⟨(ν : Measure (Simplex Bool)).map (hcShrink α δ),
    (Measure.isProbabilityMeasure_map_iff (continuous_hcShrink α δ).measurable.aemeasurable).mpr
      inferInstance⟩

private lemma hcShrink_tendsto {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (μ : Simplex Bool) :
    Tendsto (fun δ => hcShrink α δ μ) (𝓝[>] (0 : ℝ)) (𝓝 μ) := by
  have h1 : Tendsto (fun δ : ℝ => fun a : Bool =>
      (1 - δ) * μ.1 a + δ * (if a then α else 1 - α)) (𝓝[>] (0 : ℝ)) (𝓝 μ.1) := by
    rw [tendsto_pi_nhds]; intro a
    have hc : Continuous (fun δ : ℝ => (1 - δ) * μ.1 a + δ * (if a then α else 1 - α)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rw [tendsto_subtype_rng]
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  funext a; simp only [hcShrink, hα.le, (by linarith : α ≤ 1), hδ.1.le, hδ.2.le, and_self,
    ↓reduceDIte]

private lemma tendsto_integral_pi_map {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α] (d : ℕ) (ν : ProbabilityMeasure α)
    {S : ℝ → α → α} (hSc : ∀ δ, Continuous (S δ))
    (hSt : ∀ x, Tendsto (fun δ => S δ x) (𝓝[>] (0 : ℝ)) (𝓝 x))
    {F : (Fin d → α) → ℝ} (hFc : Continuous F) {C : ℝ} (hFB : ∀ x, ‖F x‖ ≤ C) :
    Tendsto (fun δ => ∫ x, F x ∂Measure.pi (fun _ : Fin d => (ν : Measure α).map (S δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, F x ∂Measure.pi (fun _ : Fin d => (ν : Measure α)))) := by
  have hrew : ∀ δ, (∫ x, F x ∂Measure.pi (fun _ : Fin d => (ν : Measure α).map (S δ))) =
      ∫ x, F (fun i => S δ (x i)) ∂Measure.pi (fun _ : Fin d => (ν : Measure α)) := fun δ => by
    have hSpi : Measurable (fun (x : Fin d → α) (i : Fin d) => S δ (x i)) :=
      Measurable.of_eval fun i => (hSc δ).measurable.comp (measurable_pi_apply i)
    rw [pi_map_eq_map_pi d (ν : Measure α) (hSc δ).measurable,
      integral_map hSpi.aemeasurable hFc.aestronglyMeasurable]
  simp_rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun δ => (hFc.comp (continuous_pi fun i =>
      (hSc δ).comp (continuous_apply i))).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => hFB _)
    (integrable_const C) (ae_of_all _ fun x =>
      hFc.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i => hSt (x i)))

private lemma tendsto_integral_prod_map {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α] (ν : ProbabilityMeasure α)
    {S : ℝ → α → α} (hSc : ∀ δ, Continuous (S δ))
    (hSt : ∀ x, Tendsto (fun δ => S δ x) (𝓝[>] (0 : ℝ)) (𝓝 x))
    {F : α × α → ℝ} (hFc : Continuous F) {C : ℝ} (hFB : ∀ p, ‖F p‖ ≤ C) :
    Tendsto (fun δ => ∫ p, F p ∂(((ν : Measure α).map (S δ)).prod ((ν : Measure α).map (S δ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, F p ∂((ν : Measure α).prod (ν : Measure α)))) := by
  have hrew : ∀ δ, (∫ p, F p ∂(((ν : Measure α).map (S δ)).prod ((ν : Measure α).map (S δ)))) =
      ∫ p, F (Prod.map (S δ) (S δ) p) ∂((ν : Measure α).prod (ν : Measure α)) := fun δ => by
    rw [prod_map_eq_map_prod (ν : Measure α) (hSc δ).measurable,
      integral_map ((hSc δ).measurable.prodMap (hSc δ).measurable).aemeasurable
        hFc.aestronglyMeasurable]
  simp_rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun δ => (hFc.comp ((hSc δ).prodMap (hSc δ))).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => hFB _)
    (integrable_const C) (ae_of_all _ fun p =>
      (hFc.continuousAt (x := p)).tendsto.comp ((hSt p.1).prodMk_nhds (hSt p.2)))

private lemma hcShrinkLaw_bethe_tendsto {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (ν : ProbabilityMeasure (Simplex Bool)) :
    Tendsto (fun δ => betheFunctionalInt (hardcoreKernel d) d α (hcShrinkLaw α δ ν))
      (𝓝[>] (0 : ℝ)) (𝓝 (betheFunctionalInt (hardcoreKernel d) d α ν)) := by
  obtain ⟨hVpt, hEpt⟩ := hardcore_cavity_pointwise hd hα hα2
  have hKV : IsCompact (Set.Icc (0 : ℝ) (max (2 / (1 - α) ^ (d - 1)) 1)) := isCompact_Icc
  have hKE : IsCompact (Set.Icc (0 : ℝ) (max (2 / (1 - α) ^ 2) 1)) := isCompact_Icc
  obtain ⟨CV, hCV⟩ := hKV.exists_bound_of_continuousOn Real.continuous_mul_log.continuousOn
  obtain ⟨CE, hCE⟩ := hKE.exists_bound_of_continuousOn Real.continuous_mul_log.continuousOn
  have hVt := tendsto_integral_pi_map d ν (continuous_hcShrink α) (hcShrink_tendsto hα hα2)
    (Real.continuous_mul_log.comp (continuous_hcVertex d α))
    (fun μ => hCV _ ⟨(hVpt μ).1, (hVpt μ).2.1.trans (le_max_left _ _)⟩)
  have hEt := tendsto_integral_prod_map ν (continuous_hcShrink α) (hcShrink_tendsto hα hα2)
    (Real.continuous_mul_log.comp (continuous_hcEdge d α))
    (fun p => hCE _ ⟨(hEpt p.1 p.2).1, (hEpt p.1 p.2).2.1.trans (le_max_left _ _)⟩)
  exact hVt.sub (hEt.const_mul ((d : ℝ) / 2))

private lemma hcShrinkLaw_compact {α δ m : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m) (ν : ProbabilityMeasure (Simplex Bool)) :
    IsCompactlySupportedInUnitHalfOpen (hardcoreTiltLaw α m (hcShrinkLaw α δ ν)) := by
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 1 - 2 * α := by linarith
  let c : ℝ := δ * (1 - α)
  let θ : ℝ := α / (1 - α)
  have h1mθ : 0 < 1 - θ := by
    change 0 < 1 - α / (1 - α)
    rw [show 1 - α / (1 - α) = (1 - 2 * α) / (1 - α) by field_simp [h1α.ne']; ring]
    exact div_pos h2α h1α
  let δ' : ℝ := (1 - θ) * c / (1 - θ + θ * (1 - c))
  have hc1 : c < 1 := by dsimp only [c]; nlinarith [hδ.2]
  have hden' : 0 < 1 - θ + θ * (1 - c) := by
    have hθ0 : 0 < θ := div_pos hα h1α
    nlinarith
  refine ⟨δ', div_pos (mul_pos h1mθ (mul_pos hδ.1 h1α)) hden', ?_⟩
  let Z : ℝ := ∫ μ : Simplex Bool, (hcA α (μ.1 true)) ^ m
    ∂((hcShrinkLaw α δ ν : ProbabilityMeasure (Simplex Bool)) : Measure _)
  let w : Simplex Bool → ℝ≥0∞ := fun μ => ENNReal.ofReal ((hcA α (μ.1 true)) ^ m / Z)
  let Q : Simplex Bool → ℝ := fun μ => μ.1 true / hcA α (μ.1 true)
  have hQm : Measurable Q :=
    (continuous_simplex_coord' true).measurable.div (continuous_hcA α).measurable
  have hη : ((hardcoreTiltLaw α m (hcShrinkLaw α δ ν) : ProbabilityMeasure ℝ) : Measure ℝ) =
      (((hcShrinkLaw α δ ν : ProbabilityMeasure _) : Measure _).withDensity w).map Q := by
    simp only [hardcoreTiltLaw, hα, hα2, hm, and_self, ↓reduceDIte]; rfl
  rw [hη, ae_iff, show {q : ℝ | ¬ (0 ≤ q ∧ q ≤ 1 - δ')} = (Set.Icc (0 : ℝ) (1 - δ'))ᶜ from rfl,
    Measure.map_apply hQm measurableSet_Icc.compl,
    withDensity_apply _ (hQm measurableSet_Icc.compl)]
  have hnull : ((hcShrinkLaw α δ ν : ProbabilityMeasure _) : Measure _)
      (Q ⁻¹' (Set.Icc (0 : ℝ) (1 - δ'))ᶜ) = 0 := by
    change ((ν : Measure (Simplex Bool)).map (hcShrink α δ)) _ = 0
    rw [Measure.map_apply (continuous_hcShrink α δ).measurable (hQm measurableSet_Icc.compl)]
    have hempty : hcShrink α δ ⁻¹' (Q ⁻¹' (Set.Icc (0 : ℝ) (1 - δ'))ᶜ) = ∅ := by
      ext μ; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_not]
      have hu_le : (hcShrink α δ μ).1 true ≤ 1 - c := by
        have : (hcShrink α δ μ).1 true = (1 - δ) * μ.1 true + δ * α := by
          simp only [hcShrink, hα.le, (by linarith : α ≤ 1), hδ.1.le, hδ.2.le, and_self,
            ↓reduceDIte, ↓reduceIte]
        rw [this]; nlinarith [simplex_coord_le_one' μ true, hδ.2]
      have ha_pos : 0 < 1 - θ + θ * (hcShrink α δ μ).1 true := hcA_pos hα hα2 (hcShrink α δ μ)
      refine ⟨div_nonneg ((hcShrink α δ μ).2.1 true) ha_pos.le, ?_⟩
      rw [show 1 - δ' = (1 - c) / (1 - θ + θ * (1 - c)) by
        dsimp only [δ']; field_simp [hden'.ne']; ring]
      change (hcShrink α δ μ).1 true / (1 - θ + θ * (hcShrink α δ μ).1 true) ≤ _
      rw [div_le_div_iff₀ ha_pos hden']; nlinarith [h1mθ]
    rw [hempty, measure_empty]
  rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]

private lemma hardcore_shrink_exists {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {ν : ProbabilityMeasure (Simplex Bool)}
    (hν : ν ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α : ℂ) a).re))
    (hpos : 0 < betheFunctionalInt (hardcoreKernel d) d α ν) :
    ∃ ν' : ProbabilityMeasure (Simplex Bool),
      ν' ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α : ℂ) a).re) ∧
      0 < betheFunctionalInt (hardcoreKernel d) d α ν' ∧
      ∀ m > 0, IsCompactlySupportedInUnitHalfOpen (hardcoreTiltLaw α m ν') := by
  have hIoo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨δ, hδ_Ioo, hBδ_pos⟩ := (hIoo.and
    ((hcShrinkLaw_bethe_tendsto hd hα hα2 ν).eventually (lt_mem_nhds hpos))).exists
  refine ⟨hcShrinkLaw α δ ν, fun a => ?_, hBδ_pos,
    fun m hm => hcShrinkLaw_compact hα hα2 hδ_Ioo hm ν⟩
  change ∫ μ : Simplex Bool, μ.1 a ∂((ν : Measure (Simplex Bool)).map (hcShrink α δ)) = _
  rw [integral_map (continuous_hcShrink α δ).measurable.aemeasurable
    (continuous_simplex_coord' a).aestronglyMeasurable]
  have hcoord : Integrable (fun μ : Simplex Bool => μ.1 a) (ν : Measure (Simplex Bool)) :=
    Integrable.of_bound (continuous_simplex_coord' a).aestronglyMeasurable 1
      (ae_of_all _ fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (μ.2.1 a)]; exact simplex_coord_le_one' μ a)
  have hpt : (fun μ : Simplex Bool => (hcShrink α δ μ).1 a) =
      fun μ => (1 - δ) * μ.1 a + δ * (if a then α else 1 - α) := by
    funext μ; simp only [hcShrink, hα.le, (by linarith : α ≤ 1), hδ_Ioo.1.le, hδ_Ioo.2.le,
      and_self, ↓reduceDIte]
  rw [hpt, integral_add (hcoord.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, hν a]
  cases a <;> simp [hardcoreKernel_π_false, hardcoreKernel_π_true] <;> ring

/-- **Lemma 4.13(i) (Strict free-energy gap, hardcore)**: if `ℬ_{d,α}(ν) > 0` for some
`ν ∈ 𝒫_{π_α}`, then under `LelargeOulamara2018Hyp` there exists `ε > 0` such that both
`ℙ_{𝒢_{n,d}}(n⁻¹ log Z_G(α) ≤ φ_d(α) - ε) → 1` and `n⁻¹ 𝔼[log Z_G(α)] ≤ φ_d(α) - ε`
eventually. -/
theorem strict_free_energy_gap_hardcore (hLO : LelargeOulamara2018Hyp) {d : ℕ} (hd : 3 ≤ d)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) {ν : ProbabilityMeasure (Simplex Bool)}
    (hν : ν ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α : ℂ) a).re))
    (hpos : 0 < betheFunctionalInt (hardcoreKernel d) d α ν) :
    ∃ ε > 0,
      Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
        Real.log (hardcoreZ d G (α : ℂ)).re / (n : ℝ) ≤ (hardcorePhi d (α : ℂ)).re - ε})
        (admissibleFilter d) (𝓝 1) ∧
      ∀ᶠ (n : ℕ) in admissibleFilter d,
        (1 / (n : ℝ)) * ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n ≤
          (hardcorePhi d (α : ℂ)).re - ε := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨ν', hν', hBpos', hsupp⟩ := hardcore_shrink_exists hd1 hα hα2 hν hpos
  obtain ⟨hval1, hd1_tilt⟩ := hasDerivWithinAt_hardcoreFracFunctional_tilt hd1 hα hα2 hν'
  obtain ⟨m, hm_Ioo, hFm_lt⟩ := exists_lt_of_hasDerivWithinAt_Iio_pos hd1_tilt hBpos'
  rw [hval1] at hFm_lt
  let η := hardcoreTiltLaw α m ν'
  let ε : ℝ := ((hardcorePhi d (α : ℂ)).re - hardcoreFracFunctional d α m η) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hexp2 : ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n ≤
        (hardcorePhi d (α : ℂ)).re - 2 * ε := by
    filter_upwards [hLO d hd α hα hα2 η (hsupp m hm_Ioo.1) m hm_Ioo.1 hm_Ioo.2 ε hε] with n hn
    dsimp [ε] at hn ⊢; linarith
  let lam : ℝ := (hardcoreFugacity d (α : ℂ)).re
  have hlam_pos : 0 < lam := by
    rw [show lam = α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d from (hardcoreFugacity_re hd1 hα hα2).1]
    have : 0 < 1 - α := by linarith
    have : 0 < 1 - 2 * α := by linarith
    positivity
  have hlamC : hardcoreFugacity d (α : ℂ) = (lam : ℂ) := by
    rw [show lam = α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d from (hardcoreFugacity_re hd1 hα hα2).1]
    simp [hardcoreFugacity]
  obtain ⟨c, hc, htail⟩ :=
    (regular_logz_concentration hd1 (q := 2) (by omega) hlam_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≠ 1)).1
  have hXY : ∀ n (g : RegPairing d n), SimpleGraph.IsSimplePairing g →
      Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re =
        Real.log (hardcoreZ d (SimpleGraph.pairingToSimpleGraph g) (α : ℂ)).re := fun n g hg => by
    rw [hardcoreZ, hlamC, hardcorePartitionFnPairing_eq_of_isSimplePairing hg]
  refine ⟨ε, hε,
    tendsto_rrg_le_of_expected_gap hd hXY hc htail hε hexp2,
    hexp2.mono fun _ hn => by linarith⟩

/-- **Corollary 4.14 (Hardcore)**: thermodynamic replica symmetry implies variational replica
symmetry at every `α ∈ (0, 1/2)` (assuming `LelargeOulamara2018Hyp`). -/
theorem thermodynamic_implies_variational_hardcore (hLO : LelargeOulamara2018Hyp)
    {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hTRS : IsThermoRS (hardcoreKernel d) d α) :
    IsVariationalRS (hardcoreKernel d) (d : ℝ) α := by
  intro ν hν
  rw [betheFunctional_natCast]
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hε, hgap, _⟩ := strict_free_energy_gap_hardcore hLO hd hα hα2 hν hlt
  have hgap' := tendsto_rrg_of_subset hd
    (B := fun n => {G : SimpleGraph (Fin n) | (hardcoreZ d G (α : ℂ)).re = 0 ∨
      Real.log (hardcoreZ d G (α : ℂ)).re / (n : ℝ) ≤ (hardcorePhi d (α : ℂ)).re - ε})
    (fun _ _ hG => Or.inr hG) hgap
  have hcanon : ∀ n, AdmissibleN d n →
      ∀ G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d),
        hardcoreZ d G (α : ℂ) = canonicalPartitionFn (hardcoreKernel d) G (α : ℂ) :=
    fun _ _ _ hG => hardcoreZ_eq_canonical (by omega) hG
      (Complex.ofReal_ne_zero.mpr hα.ne')
      (by exact_mod_cast (show (1 : ℝ) - α ≠ 0 by linarith))
      (by exact_mod_cast (show (1 : ℝ) - 2 * α ≠ 0 by linarith))
  exact not_isThermoRS_of_rrg_gap (hardcoreKernel d) hd hcanon hε hgap' hTRS

end HardcoreBridge

end Papers.arxiv_2610_40510

