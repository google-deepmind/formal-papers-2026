/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteredContrastPosterior
public import Papers.arxiv_2612_50207.OracleContrastTransport
public import Papers.arxiv_2612_50207.OracleRidgeScaling
public import Papers.arxiv_2612_50207.SphericalOracleFitGap
import Mathlib.Tactic

/-! # Centered oracle regret with ordinary block normalization -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory ProbabilityTheory NormedSpace WithLp Set
open scoped RealInnerProductSpace Topology

section Finite

variable (m p q : ℕ) (ρ : ℝ)
local notation "D" => SphericalSample (m+1) p q
local notation "Θ" => SphericalParameters p q
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "C" => (sphericalAnalysisSample (n := m+1) (p := p) (q := q) true)
local notation "P" => sphericalDataLaw (m+1) p q ρ
local notation "Q" => sphericalDataLaw m p q ρ
local notation "K" => (Measure.condKernel (sphericalCenteredJointLaw m p q ρ))

/-- Conditional regret of the centered oracle fit when normalization maps a zero block to zero. -/
noncomputable def sphericalCenteredNormalizedOracleRegret (d : D) : ℝ :=
  let z := C d
  let w := sphericalOracleDirection (m+1) p q ρ z
  posteriorOptimalUtility (K z) U V - posteriorUtility (K z) U V
    (normalize (toLp 2 (w ∘ Sum.inl))) (normalize (toLp 2 (w ∘ Sum.inr)))

private theorem centered_normalized_regret_bounds (d : D) :
    sphericalCenteredNormalizedOracleRegret m p q ρ d ∈ Icc 0 1 := by
  let μ := K (C d)
  let w := sphericalOracleDirection (m+1) p q ρ (C d)
  let x := toLp 2 (w ∘ Sum.inl)
  let y := toLp 2 (w ∘ Sum.inr)
  let a := sphericalOracleUnitAction (m+1) p q ρ (C d)
  have hopt (b c) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) := posteriorUtility_le_optimal μ U V
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property) b c hb hc
  have hpos (b c) : 0 ≤ posteriorUtility μ U V b c :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hopt₀ := (hpos a.1.val a.2.val).trans (hopt _ _
    (mem_sphere_zero_iff_norm.mp a.1.property) (mem_sphere_zero_iff_norm.mp a.2.property))
  let := sphericalActions_nonempty p q
  have hopt₁ : posteriorOptimalUtility μ U V ≤ 1 := ciSup_le (sphericalUtility_le_one p q μ)
  change posteriorOptimalUtility μ U V - posteriorUtility μ U V (normalize x) (normalize y) ∈ _
  refine ⟨sub_nonneg.mpr ?_, (sub_le_self _ (hpos _ _)).trans hopt₁⟩
  by_cases hx : x = 0
  · simpa [hx, posteriorUtility] using hopt₀
  by_cases hy : y = 0
  · simpa [hy, posteriorUtility] using hopt₀
  exact hopt _ _ (norm_normalize hx) (norm_normalize hy)

/-- The posterior regret for ordinary normalization is integrable on the original sample space. -/
theorem integrable_sphericalCenteredNormalizedOracleRegret (hρ : |ρ| ≤ 1) :
    Integrable (sphericalCenteredNormalizedOracleRegret m p q ρ) P := by
  obtain ⟨O,hO⟩ := exists_centeringContrast m
  let w := sphericalOracleDirection (m+1) p q ρ
  have hS : Continuous (fun z : D ↦ empiricalGram (fun i ↦ (z i).ofLp)) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun z : D ↦ ((m+1 : ℕ) : ℝ)⁻¹ * ∑ k, (z k).ofLp a * (z k).ofLp b)
    fun_prop
  have hw : Measurable w := (measurable_selectedRidgeDirection _ _ _).comp hS.measurable
  have block {j : ℕ} (f : Fin j → Fin (p+1) ⊕ Fin (q+1)) :
      Measurable (fun z : D ↦ normalize (toLp 2 (w z ∘ f))) := by
    have hb : Measurable (fun z : D ↦ toLp 2 (w z ∘ f)) :=
      (MeasurableEquiv.toLp 2 (Fin j → ℝ)).measurable.comp
        (.of_eval fun i ↦ (measurable_pi_apply (f i)).comp hw)
    exact hb.norm.inv.smul hb
  let a := fun z : D ↦ normalize (toLp 2 (w z ∘ Sum.inl))
  let b := fun z : D ↦ normalize (toLp 2 (w z ∘ Sum.inr))
  have ha : Measurable a := block Sum.inl
  have hb : Measurable b := block Sum.inr
  let f := fun (z : D) (θ : Θ) ↦ ⟪a z, U θ⟫^2 * ⟪b z, V θ⟫^2
  have hf : Measurable (Function.uncurry f) := by dsimp only [Function.uncurry, f]; fun_prop
  have hu : Measurable (fun z : D ↦ posteriorUtility (K z) U V (a z) (b z)) :=
    (hf.stronglyMeasurable.integral_kernel_prod_right (κ := K)).measurable
  have hm := ((measurable_sphericalOptimalUtility m p q ρ).comp
    (measurable_sphericalContrastRows O)).sub (hu.comp (measurable_sphericalAnalysisSample _ _ _ true))
  have hmeas : AEMeasurable (sphericalCenteredNormalizedOracleRegret m p q ρ) P := by
    apply hm.aemeasurable.congr
    filter_upwards [hO.spherical_centered_condKernel_ae (p := p) (q := q) hρ] with z hz
    simp only [sphericalCenteredNormalizedOracleRegret, hz, Function.comp_apply, Pi.sub_apply]
    rfl
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  exact .of_forall fun z ↦ by
    have h := centered_normalized_regret_bounds m p q ρ z
    simpa only [Real.norm_of_nonneg h.1] using h.2

private theorem normalize_inner_sq_smul {j : ℕ} (x u : EuclideanSpace ℝ (Fin j))
    {s : ℝ} (hs : s ≠ 0) : ⟪normalize (s • x), u⟫^2 = ⟪normalize x, u⟫^2 := by
  rcases lt_or_gt_of_ne hs with h | h
  · simp [normalize_smul_of_neg h]
  · rw [normalize_smul_of_pos h]

/-- On a simple leading contrast root, the centered and ordinary normalized-block
regrets agree almost everywhere. -/
theorem IsCenteringContrast.spherical_centered_normalized_regret_eq_of_gap
    {m p q : ℕ} {ρ : ℝ} {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O)
    (hm : 0 < m) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∀ᵐ d ∂sphericalDataLaw (m+1) p q ρ, 0 < sphericalOracleFitGap m p q ρ (contrastRows O d) →
      sphericalCenteredNormalizedOracleRegret m p q ρ d = sphericalOracleRegret m p q ρ (contrastRows O d) := by
  have ha : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact hρ₁.le
  filter_upwards [hO.spherical_centered_condKernel_ae (p := p) (q := q) ha] with d hd
  intro hg
  obtain ⟨s,hs,he⟩ := hO.spherical_oracle_direction_centered_of_gap d hm hρ hρ₁ hg
  have hs₀ : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hc : 0 < (m : ℝ)/(m+1 : ℕ) := div_pos (Nat.cast_pos.mpr hm) (by positivity)
  have hscale := mul_ne_zero hs₀ (inv_ne_zero (Real.sqrt_pos.mpr hc).ne')
  simp only [sphericalCenteredNormalizedOracleRegret, sphericalOracleRegret, hd, he]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun θ ↦ ?_
  let w := sphericalOracleDirection m p q ρ (contrastRows O d)
  exact congrArg₂ (· * ·) (normalize_inner_sq_smul (toLp 2 (w ∘ Sum.inl)) θ.1.val hscale)
    (normalize_inner_sq_smul (toLp 2 (w ∘ Sum.inr)) θ.2.val hscale)

end Finite

/-- Above threshold the centered oracle fit also has vanishing regret under the convention
that a zero block remains zero on normalization. The divisor and penalties use m+1. -/
theorem spherical_prior_supercritical_centered_normalized_oracle_regret
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hthr : g*k < (ρ^2)^2) :
    let P := fun m ↦ sphericalDataLaw (m+1) (p (m+1)) (q (m+1)) ρ
    let R := fun m ↦ sphericalCenteredNormalizedOracleRegret m (p (m+1)) (q (m+1)) ρ
    TendsToZeroInProbability P R ∧ Tendsto (fun m ↦ ∫ d, R m d ∂P m) atTop (𝓝 0) := by
  intro P R
  let u := fun m ↦ p (m+1)
  let v := fun m ↦ q (m+1)
  let Q := fun m ↦ sphericalDataLaw m (u m) (v m) ρ
  let E := fun m ↦ {z | sphericalOracleFitGap m (u m) (v m) ρ z ≤ 0}
  have hu := aspect_ratio_contrast_count p hp
  have hv := aspect_ratio_contrast_count q hq
  have habs : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact hρ₁.le
  obtain ⟨hprob,hmean⟩ :=
    spherical_prior_supercritical_expected_oracle_regret hFSW u v hρ hρ₁ hg hk hu hv hthr
  have hgap : Tendsto (fun m ↦ Q m (E m)) atTop (𝓝 0) :=
    spherical_prior_supercritical_fit_gap hFSW u v hρ hρ₁ hg hk hu hv hthr
  apply contrast_regret_tendsto_of_bounds P Q R _ E
    (fun m d ↦ (centered_normalized_regret_bounds m (u m) (v m) ρ d).1) hprob hmean hgap
  intro m hm
  obtain ⟨O,hO⟩ := exists_centeringContrast m
  have hT := hO.spherical_data_contrasts (p := u m) (q := v m) habs
  have heq : ∀ᵐ d ∂P m, contrastRows O d ∉ E m → R m d =
      sphericalOracleRegret m (u m) (v m) ρ (contrastRows O d) := by
    filter_upwards [hO.spherical_centered_normalized_regret_eq_of_gap
      (p := u m) (q := v m) hm hρ hρ₁] with d hd
    exact fun h ↦ hd (lt_of_not_ge h)
  exact ⟨contrast_regret_tail_le hT heq, contrast_regret_mean_le hT
    (integrable_sphericalCenteredNormalizedOracleRegret m (u m) (v m) ρ habs)
    (fun d ↦ (centered_normalized_regret_bounds m (u m) (v m) ρ d).2)
    (measurable_sphericalOracleRegret m (u m) (v m) ρ)
    (fun z ↦ (sphericalOracleRegret_mem_Icc m (u m) (v m) ρ z).1)
    (fun z ↦ (sphericalOracleRegret_mem_Icc m (u m) (v m) ρ z).2) heq⟩

/-- The result also holds for Gaussian observations with arbitrary deterministic
row means. At each sample size the same mean is added to all rows. -/
theorem spherical_prior_supercritical_centered_normalized_regret_add_mean
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hthr : g*k < (ρ^2)^2)
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1))) :
    let P := fun m ↦ sphericalDataLaw (m+1) (p (m+1)) (q (m+1)) ρ
    let R := fun m (d : SphericalSample (m+1) (p (m+1)) (q (m+1))) ↦
      sphericalCenteredNormalizedOracleRegret m (p (m+1)) (q (m+1)) ρ (fun i ↦ d i + μ (m+1))
    TendsToZeroInProbability P R ∧ Tendsto (fun m ↦ ∫ d, R m d ∂P m) atTop (𝓝 0) := by
  intro P R
  have heq : R = fun m ↦ sphericalCenteredNormalizedOracleRegret m (p (m+1)) (q (m+1)) ρ := by
    funext m d
    dsimp only [R, sphericalCenteredNormalizedOracleRegret]
    rw [spherical_centering_add_mean]
  rw [heq]
  exact spherical_prior_supercritical_centered_normalized_oracle_regret hFSW p q hρ hρ₁ hg hk hp hq hthr

end Papers.arxiv_2612_50207
