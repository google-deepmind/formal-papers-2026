/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalBayesUtility
import Mathlib.Tactic

/-! # The oracle ridge rule as a measurable pair of unit directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp NormedSpace MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

variable (n p q : ℕ) (ρ : ℝ)
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "Post" => Measure.condKernel (dataParameterLaw (sphericalDirectionPrior p q)
  (sphericalSamplingKernel n p q ρ))

/-- Unit direction from one coefficient block, with a fallback at zero. -/
noncomputable def unitBlock {j : ℕ} (x : EuclideanSpace ℝ (Fin (j+1))) :
    EuclideanSpace ℝ (Fin (j+1)) := open Classical in
  if x = 0 then EuclideanSpace.single 0 1 else normalize x

theorem norm_unitBlock {j : ℕ} (x : EuclideanSpace ℝ (Fin (j+1))) :
    ‖unitBlock x‖ = 1 := by
  by_cases h : x = 0
  · simp [unitBlock, h]
  · simp [unitBlock, h, norm_normalize h]

theorem measurable_unitBlock (j : ℕ) :
    Measurable (unitBlock (j := j)) := by
  unfold unitBlock
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.norm.inv.smul measurable_id)

/-- Normalize each coefficient block, using the first coordinate vector if the block is zero. -/
noncomputable def sphericalOracleUnitAction (d : D) : Θ :=
  let v := sphericalOracleDirection n p q ρ d
  let x := toLp 2 (v ∘ Sum.inl)
  let y := toLp 2 (v ∘ Sum.inr)
  (⟨unitBlock x, mem_sphere_zero_iff_norm.mpr (norm_unitBlock x)⟩,
   ⟨unitBlock y, mem_sphere_zero_iff_norm.mpr (norm_unitBlock y)⟩)

theorem unitBlock_inner_sq_smul {j : ℕ} (x u : EuclideanSpace ℝ (Fin (j+1)))
    {a : ℝ} (ha : a ≠ 0) : ⟪unitBlock (a • x), u⟫ ^ 2 = ⟪unitBlock x, u⟫ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [unitBlock, ite_eq_right hx, ite_eq_right (smul_ne_zero ha hx)]
  rcases lt_or_gt_of_ne ha with h | h
  · simp [normalize_smul_of_neg h]
  · rw [normalize_smul_of_pos h]

/-- A nonzero rescaling of the selected direction preserves the product of squared
alignments, including on samples for which a coefficient block vanishes. -/
theorem sphericalOracleUnitAction_utility_eq_of_smul {m n p q : ℕ} {ρ a : ℝ}
    (d : SphericalSample n p q) (z : SphericalSample m p q) (μ : Measure (SphericalParameters p q))
    (ha : a ≠ 0) (hv : sphericalOracleDirection n p q ρ d = a • sphericalOracleDirection m p q ρ z) :
    let x := sphericalOracleUnitAction n p q ρ d
    let y := sphericalOracleUnitAction m p q ρ z
    let u := fun θ : SphericalParameters p q ↦ θ.1.val
    let v := fun θ : SphericalParameters p q ↦ θ.2.val
    posteriorUtility μ u v x.1.val x.2.val = posteriorUtility μ u v y.1.val y.2.val := by
  dsimp only [posteriorUtility, sphericalOracleUnitAction]
  rw [hv]
  apply integral_congr_ae
  refine .of_forall fun θ ↦ ?_
  let w := sphericalOracleDirection m p q ρ z
  exact congrArg₂ (· * ·) (unitBlock_inner_sq_smul (toLp 2 (w ∘ Sum.inl)) θ.1.val ha)
    (unitBlock_inner_sq_smul (toLp 2 (w ∘ Sum.inr)) θ.2.val ha)

/-- The completed oracle fit is a measurable decision rule. -/
theorem measurable_sphericalOracleUnitAction : Measurable (sphericalOracleUnitAction n p q ρ) := by
  have hS : Continuous (fun d : D ↦ empiricalGram (fun i ↦ (d i).ofLp)) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun d : D ↦ (n : ℝ)⁻¹ * ∑ i, d i a * d i b)
    fun_prop
  have hv : Measurable (sphericalOracleDirection n p q ρ) :=
    (measurable_selectedRidgeDirection _ _ _).comp hS.measurable
  have block {j : ℕ} (f : Fin (j+1) → Fin (p+1) ⊕ Fin (q+1)) :
      Measurable (fun d : D ↦ unitBlock (toLp 2 (sphericalOracleDirection n p q ρ d ∘ f))) :=
    (measurable_unitBlock j).comp ((MeasurableEquiv.toLp 2 (Fin (j+1) → ℝ)).measurable.comp
      (.of_eval fun i ↦ (measurable_pi_apply (f i)).comp hv))
  exact (block Sum.inl).subtype_mk.prodMk (block Sum.inr).subtype_mk

/-- Posterior regret for the everywhere unit-valued oracle rule. -/
noncomputable def sphericalOracleUnitRegret (d : D) : ℝ :=
  let a := sphericalOracleUnitAction n p q ρ d
  sphericalOptimalUtility n p q ρ d - posteriorUtility (Post d) U V a.1.val a.2.val

theorem measurable_sphericalOracleUnitRegret : Measurable (sphericalOracleUnitRegret n p q ρ) := by
  let a := sphericalOracleUnitAction n p q ρ
  have ha : Measurable a := measurable_sphericalOracleUnitAction n p q ρ
  let f (d : D) (θ : Θ) : ℝ := ⟪(a d).1.val, U θ⟫ ^ 2 * ⟪(a d).2.val, V θ⟫ ^ 2
  have hf : Measurable (Function.uncurry f) := by
    dsimp only [Function.uncurry, f]
    fun_prop
  exact (measurable_sphericalOptimalUtility n p q ρ).sub
    (hf.stronglyMeasurable.integral_kernel_prod_right (κ := Post)).measurable

/-- A zero coefficient block gives zero alignment utility before completion. Completing
it can only increase utility. On samples where both blocks are nonzero the rules agree. -/
theorem sphericalOracleUnitRegret_bounds (d : D) : 0 ≤ sphericalOracleUnitRegret n p q ρ d ∧
    sphericalOracleUnitRegret n p q ρ d ≤ sphericalOracleRegret n p q ρ d := by
  let v := sphericalOracleDirection n p q ρ d
  let x := toLp 2 (v ∘ Sum.inl)
  let y := toLp 2 (v ∘ Sum.inr)
  have hup := posteriorUtility_le_optimal (Post d) U V
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property)
    _ _ (norm_unitBlock x) (norm_unitBlock y)
  refine ⟨sub_nonneg.mpr hup, sub_le_sub_left ?_ _⟩
  change posteriorUtility (Post d) U V (normalize x) (normalize y) ≤
    posteriorUtility (Post d) U V (unitBlock x) (unitBlock y)
  have h₀ : 0 ≤ posteriorUtility (Post d) U V (unitBlock x) (unitBlock y) :=
    integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases hx : x = 0
  · simpa [hx, posteriorUtility] using h₀
  by_cases hy : y = 0
  · simpa [hy, posteriorUtility] using h₀
  simp [unitBlock, hx, hy]

/-- Convergence of the canonical posterior regret in probability carries over to the unit rule. -/
theorem sphericalOracleUnitRegret_prob_tendsto_of_oracleRegret (p q : ℕ → ℕ) (ρ : ℝ)
    (h : TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
      (fun n ↦ sphericalOracleRegret n (p n) (q n) ρ)) :
    TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
      (fun n ↦ sphericalOracleUnitRegret n (p n) (q n) ρ) := by
  intro s hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h s hs)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  intro d hd
  have hb := sphericalOracleUnitRegret_bounds n (p n) (q n) ρ d
  change s ≤ |sphericalOracleUnitRegret n (p n) (q n) ρ d| at hd
  change s ≤ |sphericalOracleRegret n (p n) (q n) ρ d|
  rw [abs_of_nonneg hb.1] at hd
  exact (hd.trans hb.2).trans (le_abs_self _)

/-- Vanishing expected posterior regret persists for the oracle fit taking values in
the product of the two unit spheres on every sample. -/
theorem sphericalOracleUnitRegret_mean_tendsto_of_oracleRegret (p q : ℕ → ℕ) (ρ : ℝ)
    (h : Tendsto (fun n ↦ ∫ d, sphericalOracleRegret n (p n) (q n) ρ d
      ∂sphericalDataLaw n (p n) (q n) ρ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ d, sphericalOracleUnitRegret n (p n) (q n) ρ d
      ∂sphericalDataLaw n (p n) (q n) ρ) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ integral_nonneg fun d ↦
    (sphericalOracleUnitRegret_bounds n (p n) (q n) ρ d).1) (fun n ↦ ?_) h
  have hi : Integrable (sphericalOracleRegret n (p n) (q n) ρ)
      (sphericalDataLaw n (p n) (q n) ρ) := by
    apply Integrable.of_bound (measurable_sphericalOracleRegret n (p n) (q n) ρ).aestronglyMeasurable 1
    exact .of_forall fun d ↦ by
      have hb := sphericalOracleRegret_mem_Icc n (p n) (q n) ρ d
      simpa only [Real.norm_of_nonneg hb.1] using hb.2
  exact integral_mono_of_nonneg (.of_forall fun d ↦ (sphericalOracleUnitRegret_bounds _ _ _ _ d).1)
    hi (.of_forall fun d ↦ (sphericalOracleUnitRegret_bounds _ _ _ _ d).2)

end Papers.arxiv_2612_50207
