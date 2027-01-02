/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteredContrastPosterior
public import Papers.arxiv_2612_50207.CenteredOracleContrastFit
public import Papers.arxiv_2612_50207.OracleContrastTransport
import Mathlib.Tactic

/-! # Posterior regret of the sample-centered oracle fit -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable (m p q : ℕ) (ρ : ℝ)
local notation "D" => SphericalSample (m+1) p q
local notation "Θ" => SphericalParameters p q
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "C" => (sphericalAnalysisSample (n := m+1) (p := p) (q := q) true)
local notation "P" => sphericalDataLaw (m+1) p q ρ
local notation "Q" => sphericalDataLaw m p q ρ
local notation "K" => Measure.condKernel (sphericalCenteredJointLaw m p q ρ)
local notation "A" => sphericalOracleUnitAction (m+1) p q ρ

/-- Posterior regret given the centered observations. Both the fit and the oracle
penalties use the original sample size `m+1` as divisor. -/
noncomputable def sphericalCenteredOracleRegret (d : D) : ℝ :=
  let z := C d
  let a := A z
  posteriorOptimalUtility (K z) U V - posteriorUtility (K z) U V a.1.val a.2.val

private theorem centered_regret_bounds (d : D) : sphericalCenteredOracleRegret m p q ρ d ∈ Icc 0 1 := by
  let := sphericalActions_nonempty p q
  let μ := K (C d)
  let a := A (C d)
  have hlo := posteriorUtility_le_optimal μ U V
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property)
    a.1.val a.2.val (mem_sphere_zero_iff_norm.mp a.1.property) (mem_sphere_zero_iff_norm.mp a.2.property)
  have hhi : posteriorOptimalUtility μ U V ≤ 1 := ciSup_le (sphericalUtility_le_one p q μ)
  have hpos : 0 ≤ posteriorUtility μ U V a.1.val a.2.val :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨sub_nonneg.mpr hlo, (sub_le_self _ hpos).trans hhi⟩

/-- The conditional regret is integrable under the original sampling law. -/
theorem integrable_sphericalCenteredOracleRegret (hρ : |ρ| ≤ 1) :
    Integrable (sphericalCenteredOracleRegret m p q ρ) P := by
  obtain ⟨O,hO⟩ := exists_centeringContrast m
  let T := (contrastRows O : D → SphericalSample m p q)
  have hT : Measurable T := measurable_sphericalContrastRows O
  let f (z : D) (θ : Θ) := ⟪(A z).1.val, U θ⟫^2 * ⟪(A z).2.val, V θ⟫^2
  have ha := measurable_sphericalOracleUnitAction (m+1) p q ρ
  have hf : Measurable (Function.uncurry f) := by
    dsimp only [Function.uncurry, f]
    fun_prop
  have hU : Measurable (fun z : D ↦ posteriorUtility (K z) U V (A z).1.val (A z).2.val) :=
    (hf.stronglyMeasurable.integral_kernel_prod_right (κ := K)).measurable
  have hR := ((measurable_sphericalOptimalUtility m p q ρ).comp hT).sub
    (hU.comp (measurable_sphericalAnalysisSample (m+1) p q true))
  have hmeas : AEMeasurable (sphericalCenteredOracleRegret m p q ρ) P := by
    apply hR.aemeasurable.congr
    filter_upwards [hO.spherical_centered_condKernel_ae (p := p) (q := q) hρ] with d hd
    simp only [sphericalCenteredOracleRegret, hd, Function.comp_apply, T, Pi.sub_apply]
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  exact .of_forall fun d ↦ by
    have hb := centered_regret_bounds m p q ρ d
    simpa only [Real.norm_of_nonneg hb.1] using hb.2

/-- Off ties in the leading contrast root, the two conditional regrets agree almost surely. -/
theorem IsCenteringContrast.spherical_centered_regret_eq_of_gap
    {m p q : ℕ} {ρ : ℝ} {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O)
    (hm : 0 < m) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∀ᵐ d ∂sphericalDataLaw (m+1) p q ρ, 0 < sphericalOracleFitGap m p q ρ (contrastRows O d) →
      sphericalCenteredOracleRegret m p q ρ d = sphericalOracleUnitRegret m p q ρ (contrastRows O d) := by
  have ha : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact hρ₁.le
  filter_upwards [hO.spherical_centered_condKernel_ae (p := p) (q := q) ha] with d hd
  intro hg
  unfold sphericalCenteredOracleRegret sphericalOracleUnitRegret
  simp only [hd]
  exact congrArg (_ - ·) (hO.spherical_oracle_utility_centered_of_gap d _ hm hρ hρ₁ hg)

/-- In finite samples the probability of a tied contrast root controls the difference
between the two experiments, for tail probabilities and mean posterior regret. -/
theorem spherical_centered_regret_comparison (hm : 0 < m) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    let E := {z | sphericalOracleFitGap m p q ρ z ≤ 0}
    (∀ t : ℝ, P {d | t ≤ |sphericalCenteredOracleRegret m p q ρ d|} ≤
      Q {z | t ≤ |sphericalOracleUnitRegret m p q ρ z|} + Q E) ∧
    (∫ d, sphericalCenteredOracleRegret m p q ρ d ∂P) ≤
      (∫ z, sphericalOracleUnitRegret m p q ρ z ∂Q) + Measure.real Q E := by
  intro E
  obtain ⟨O,hO⟩ := exists_centeringContrast m
  have habs : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact hρ₁.le
  have hT := hO.spherical_data_contrasts (p := p) (q := q) habs
  have heq : ∀ᵐ d ∂P, contrastRows O d ∉ E → sphericalCenteredOracleRegret m p q ρ d =
      sphericalOracleUnitRegret m p q ρ (contrastRows O d) := by
    filter_upwards [hO.spherical_centered_regret_eq_of_gap (p := p) (q := q) hm hρ hρ₁] with d hd
    exact fun h ↦ hd (lt_of_not_ge h)
  exact ⟨contrast_regret_tail_le hT heq, contrast_regret_mean_le hT
    (integrable_sphericalCenteredOracleRegret m p q ρ habs)
    (fun d ↦ (centered_regret_bounds m p q ρ d).2) (measurable_sphericalOracleUnitRegret m p q ρ)
    (fun z ↦ (sphericalOracleUnitRegret_bounds m p q ρ z).1)
    (fun z ↦ (sphericalOracleUnitRegret_bounds m p q ρ z).2.trans
      (sphericalOracleRegret_mem_Icc m p q ρ z).2) heq⟩

/-- The centered posterior regret is nonnegative for every observation. -/
theorem sphericalCenteredOracleRegret_nonneg (d : D) : 0 ≤ sphericalCenteredOracleRegret m p q ρ d :=
  (centered_regret_bounds m p q ρ d).1

end Papers.arxiv_2612_50207
