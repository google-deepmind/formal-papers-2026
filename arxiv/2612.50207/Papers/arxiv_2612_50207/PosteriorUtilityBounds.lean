/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Posterior utility on two unit spheres -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]

/-- Expected product of squared alignments under the conditional law of the directions. -/
noncomputable def posteriorUtility (μ : Measure Ω)
    (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)
    (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) : ℝ :=
  ∫ ω, ⟪a, U ω⟫ ^ 2 * ⟪b, V ω⟫ ^ 2 ∂μ

/-- Supremum of the posterior utility over all pairs of unit directions. -/
noncomputable def posteriorOptimalUtility (μ : Measure Ω)
    (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ) : ℝ :=
  ⨆ z : {a : EuclideanSpace ℝ ι // ‖a‖ = 1} × {b : EuclideanSpace ℝ κ // ‖b‖ = 1},
    posteriorUtility μ U V z.1.val z.2.val

private theorem inner_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) : |⟪x,y⟫| ≤ 1 := by
  exact (abs_real_inner_le_norm x y).trans (by simpa [hy] using hx)

private theorem projection_remainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x e : E} (hx : ‖x‖ = 1) (he : ‖e‖ = 1) :
    ⟪x - ⟪x,e⟫ • e,e⟫ = 0 ∧ ‖x - ⟪x,e⟫ • e‖ ≤ 1 := by
  constructor
  · simp [inner_sub_left, real_inner_smul_left, he]
  · have h := norm_sub_sq_real x (⟪x,e⟫ • e)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, he, hx, mul_one, sq_abs] at h
    nlinarith [sq_nonneg ⟪x,e⟫, norm_nonneg (x - ⟪x,e⟫ • e)]

private theorem product_square_diff {x y u v : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |x^2*y^2-u^2*v^2| ≤ 2*(|x-u|+|y-v|) := by
  have hb (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hd : |x*y-u*v| ≤ |x-u|+|y-v| := by
    calc
      |x*y-u*v| = |(x-u)*y+u*(y-v)| := by ring_nf
      _ ≤ |(x-u)*y|+|u*(y-v)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy)
          (mul_le_of_le_one_left (abs_nonneg _) hu)
  have hs : |x*y+u*v| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [hb x y hx hy, hb u v hu hv])
  calc
    |x^2*y^2-u^2*v^2| = |(x*y+u*v)*(x*y-u*v)| := by ring_nf
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul hs hd (abs_nonneg _) (by norm_num)

private theorem measurable_projection {W : Ω → EuclideanSpace ℝ ι} (hW : Measurable W)
    (a : EuclideanSpace ℝ ι) : Measurable (fun ω ↦ ⟪a, W ω⟫) :=
  (continuous_const.inner continuous_id).measurable.comp hW

private theorem abs_projection_mean {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → EuclideanSpace ℝ ι} (hW : Measurable W) (hw : ∀ᵐ ω ∂μ, ‖W ω‖ = 1)
    (a : EuclideanSpace ℝ ι) (ha : ‖a‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hm : (∫ ω, ⟪a, W ω⟫^2 ∂μ) ≤ r) :
    Integrable (fun ω ↦ |⟪a, W ω⟫|) μ ∧ (∫ ω, |⟪a, W ω⟫| ∂μ) ≤ Real.sqrt r := by
  have hmLp : MemLp (fun ω ↦ |⟪a, W ω⟫|) 2 μ := by
    apply MemLp.of_bound (continuous_abs.measurable.comp (measurable_projection hW a)).aestronglyMeasurable 1
    filter_upwards [hw] with ω hω
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_abs] using inner_le_one ha hω
  have h := variance_nonneg (fun ω ↦ |⟪a, W ω⟫|) μ
  rw [variance_eq_sub hmLp] at h
  simp only [Pi.pow_apply, sq_abs] at h
  exact ⟨hmLp.integrable (by norm_num), by nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg r]⟩

private theorem score_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
    (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)
    {a : EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ κ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    Integrable (fun ω ↦ ⟪a, U ω⟫^2 * ⟪b, V ω⟫^2) μ := by
  refine (integrable_const (1:ℝ)).mono'
    (((measurable_projection hU a).pow_const 2).mul ((measurable_projection hV b).pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [hu,hv] with ω huω hvω
  have hx := inner_le_one ha huω
  have hy := inner_le_one hb hvω
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (mul_le_mul ((sq_le_one_iff_abs_le_one _).mpr hx) ((sq_le_one_iff_abs_le_one _).mpr hy)
    (sq_nonneg _) zero_le_one).trans_eq (by norm_num)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)
    (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)

include hU hV hu hv

/-- Every unit pair has posterior utility at most the supremum over unit pairs. -/
theorem posteriorUtility_le_optimal
    (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    posteriorUtility μ U V a b ≤ posteriorOptimalUtility μ U V := by
  unfold posteriorOptimalUtility
  apply le_ciSup (f := fun z : {a : EuclideanSpace ℝ ι // ‖a‖ = 1} ×
    {b : EuclideanSpace ℝ κ // ‖b‖ = 1} ↦ posteriorUtility μ U V z.1.val z.2.val) _
    (⟨⟨a,ha⟩,⟨b,hb⟩⟩ : {a : EuclideanSpace ℝ ι // ‖a‖ = 1} ×
      {b : EuclideanSpace ℝ κ // ‖b‖ = 1})
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,rfl⟩
  unfold posteriorUtility
  calc
    _ ≤ ∫ _, (1:ℝ) ∂μ := by
      apply integral_mono_ae (score_integrable μ hU hV hu hv hx.le hy.le) (integrable_const _)
      filter_upwards [hu,hv] with ω huω hvω
      apply (mul_le_mul ((sq_le_one_iff_abs_le_one _).mpr (inner_le_one hx.le huω))
        ((sq_le_one_iff_abs_le_one _).mpr (inner_le_one hy.le hvω)) (sq_nonneg _) zero_le_one).trans_eq
      norm_num
    _ = _ := by simp

/-- The posterior utility is close to that of the projections onto the two fixed directions,
with both squared projection coefficients retained. -/
theorem posteriorUtility_projection_bound
    (a₀ : EuclideanSpace ℝ ι) (b₀ : EuclideanSpace ℝ κ) (ha₀ : ‖a₀‖ = 1) (hb₀ : ‖b₀‖ = 1)
    {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ x : EuclideanSpace ℝ ι, ⟪x,a₀⟫ = 0 → ‖x‖ ≤ 1 → (∫ ω, ⟪x,U ω⟫^2 ∂μ) ≤ r)
    (hy : ∀ y : EuclideanSpace ℝ κ, ⟪y,b₀⟫ = 0 → ‖y‖ ≤ 1 → (∫ ω, ⟪y,V ω⟫^2 ∂μ) ≤ r)
    (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |posteriorUtility μ U V a b -
        ⟪a,a₀⟫^2 * ⟪b,b₀⟫^2 * posteriorUtility μ U V a₀ b₀| ≤ 4*Real.sqrt r := by
  let A := ⟪a,a₀⟫ • a₀
  let B := ⟪b,b₀⟫ • b₀
  have hA : ‖A‖ ≤ 1 := by simpa [A,norm_smul,ha₀,Real.norm_eq_abs] using inner_le_one ha.le ha₀
  have hB : ‖B‖ ≤ 1 := by simpa [B,norm_smul,hb₀,Real.norm_eq_abs] using inner_le_one hb.le hb₀
  obtain ⟨hxo,hxn⟩ := projection_remainder ha ha₀
  obtain ⟨hyo,hyn⟩ := projection_remainder hb hb₀
  obtain ⟨hi, hm⟩ := abs_projection_mean hU hu (a-A) hxn hr (hx _ hxo hxn)
  obtain ⟨hj, hn⟩ := abs_projection_mean hV hv (b-B) hyn hr (hy _ hyo hyn)
  have hscale : posteriorUtility μ U V A B =
      ⟪a,a₀⟫^2 * ⟪b,b₀⟫^2 * posteriorUtility μ U V a₀ b₀ := by
    unfold posteriorUtility
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [A,B,real_inner_smul_left]
    ring
  rw [← hscale]
  unfold posteriorUtility
  have hf := score_integrable μ hU hV hu hv ha.le hb.le
  have hg := score_integrable μ hU hV hu hv hA hB
  rw [← integral_sub hf hg]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ ω, 2*(|⟪a-A,U ω⟫|+|⟪b-B,V ω⟫|) ∂μ := by
      apply integral_mono_ae (hf.sub hg).abs ((hi.add hj).const_mul 2)
      filter_upwards [hu,hv] with ω huω hvω
      simpa only [Pi.sub_apply, Pi.add_apply, inner_sub_left] using product_square_diff (inner_le_one ha.le huω)
        (inner_le_one hb.le hvω) (inner_le_one hA huω) (inner_le_one hB hvω)
    _ ≤ _ := by rw [integral_const_mul, integral_add hi hj]; linarith

/-- Utility regret given second moment bounds in directions perpendicular to the two blocks. -/
theorem posteriorUtility_distinguished_bound
    (a₀ : EuclideanSpace ℝ ι) (b₀ : EuclideanSpace ℝ κ) (ha₀ : ‖a₀‖ = 1) (hb₀ : ‖b₀‖ = 1)
    {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ x : EuclideanSpace ℝ ι, ⟪x,a₀⟫ = 0 → ‖x‖ ≤ 1 → (∫ ω, ⟪x,U ω⟫^2 ∂μ) ≤ r)
    (hy : ∀ y : EuclideanSpace ℝ κ, ⟪y,b₀⟫ = 0 → ‖y‖ ≤ 1 → (∫ ω, ⟪y,V ω⟫^2 ∂μ) ≤ r) :
    0 ≤ posteriorOptimalUtility μ U V - posteriorUtility μ U V a₀ b₀ ∧
      posteriorOptimalUtility μ U V - posteriorUtility μ U V a₀ b₀ ≤ 4*Real.sqrt r := by
  refine ⟨sub_nonneg.mpr (posteriorUtility_le_optimal μ U V hU hV hu hv a₀ b₀ ha₀ hb₀), ?_⟩
  let : Nonempty ({a : EuclideanSpace ℝ ι // ‖a‖=1} × {b : EuclideanSpace ℝ κ // ‖b‖=1}) :=
    ⟨⟨⟨a₀,ha₀⟩,⟨b₀,hb₀⟩⟩⟩
  apply sub_le_iff_le_add.mpr
  apply ciSup_le
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have h := (abs_le.mp (posteriorUtility_projection_bound μ U V hU hV hu hv a₀ b₀
    ha₀ hb₀ hr hx hy a b ha hb)).2
  have hF : 0 ≤ posteriorUtility μ U V a₀ b₀ :=
    integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hc := mul_le_mul ((sq_le_one_iff_abs_le_one _).mpr (inner_le_one ha.le ha₀))
    ((sq_le_one_iff_abs_le_one _).mpr (inner_le_one hb.le hb₀)) (sq_nonneg _) zero_le_one
  have hc' := mul_le_mul_of_nonneg_right hc hF
  dsimp only
  linarith

/-- If every unit direction in the first view has posterior second moment at most r,
then even the best pair of unit directions has posterior utility at most r. -/
theorem posteriorUtility_all_separated_bound {r : ℝ}
    (hx : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → (∫ ω, ⟪x,U ω⟫^2 ∂μ) ≤ r) :
    posteriorOptimalUtility μ U V ≤ r := by
  obtain ⟨ω,hωu,hωv⟩ := (hu.and hv).exists
  let : Nonempty ({a : EuclideanSpace ℝ ι // ‖a‖=1} × {b : EuclideanSpace ℝ κ // ‖b‖=1}) :=
    ⟨⟨⟨U ω,hωu⟩,⟨V ω,hωv⟩⟩⟩
  apply ciSup_le
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  apply le_trans _ (hx a ha)
  apply integral_mono_ae (score_integrable μ hU hV hu hv ha.le hb.le)
  · refine (integrable_const (1:ℝ)).mono' ((measurable_projection hU a).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hu] with ω huω
    simpa only [Real.norm_eq_abs, abs_sq] using
      (sq_le_one_iff_abs_le_one _).mpr (inner_le_one ha.le huω)
  · filter_upwards [hv] with ω hvω
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (inner_le_one hb.le hvω))

end Papers.arxiv_2612_50207
