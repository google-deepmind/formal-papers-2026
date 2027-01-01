/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_07837.CoercivityCompactness
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

/-!
# Section 5.1 (Part 1): Weak-* Convergence & Vector-Measure Variation Helpers

Formalizes Lemma 5.1, Proposition 5.2, Corollary 5.3, and Theorem 5.4 of
`arXiv:2611.07837v2`:

* `WeakStarConverges`: weak-* convergence `μ_n ⇀* μ` in `𝓜(Ω; ℝ²)` against all `C₀(Ω, ℝ)` test
  functions (continuous functions on `Ω` vanishing along `cocompact Ω`).
* `lemma_5_1_relaxed_dense_closedness` (Lemma 5.1, `lem:relaxed_dense_closedness`).
* `proposition_5_2_compactness` (Proposition 5.2, `prop:relaxed_dense_compactness`).
* `corollary_5_3_sublevels` (Corollary 5.3, `cor:relaxed_sublevels`).
* `theorem_5_4_existence` (Theorem 5.4, `thm:relaxed_dense_existence`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped CompactlySupported ContDiff Distributions ENNReal InnerProductSpace NNReal Real
  Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Weak-* Convergence in `𝓜(Ω; ℝ²)` and Signed-Measure Helpers -/

theorem exists_cc_one_of_isCompact {Ω : Opens R2} {K : Set Ω} (hK : IsCompact K) :
    ∃ f : C_c(Ω, ℝ), (∀ x ∈ K, f x = 1) ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
  have hK' : IsCompact ((Subtype.val : Ω → R2) '' K) := hK.image continuous_subtype_val
  have hsub : ((Subtype.val : Ω → R2) '' K) ⊆ (Ω : Set R2) := by rintro _ ⟨x, _, rfl⟩; exact x.2
  obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) hK' hsub
  refine ⟨⟨⟨fun x : Ω ↦ χ x, χ.continuous.comp continuous_subtype_val⟩,
    HasCompactSupport.of_support_subset_isCompact
      (Topology.IsInducing.subtypeVal.isCompact_preimage' χ.hasCompactSupport
        (by simpa [Subtype.range_coe_subtype] using χ.tsupport_subset))
      fun x hx ↦ subset_tsupport _ hx⟩,
    fun x hx ↦ mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ1 x.1 ⟨x, hx, rfl⟩),
    fun x ↦ hχ01 x.1⟩

/-- Weak-* convergence `μ_n ⇀* μ` in `𝓜(Ω; ℝ²)` against all `f ∈ C₀(Ω, ℝ)`. -/
def WeakStarConverges (Ω : Opens R2) (μn : ℕ → VectorMeasure Ω R2)
    (μ : VectorMeasure Ω R2) : Prop :=
  (∀ n, VectorMeasure.HasBoundedVariation (μn n)) ∧
  VectorMeasure.HasBoundedVariation μ ∧
  ∀ f : C(Ω, ℝ), Tendsto f (cocompact Ω) (𝓝 0) →
    ∀ i : Fin 2,
      Tendsto (fun n ↦ ∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (μn n) i])
        atTop (𝓝 (∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i]))

theorem weakStarConverges_iff {Ω : Opens R2} {μn : ℕ → VectorMeasure Ω R2}
    {μ : VectorMeasure Ω R2} :
    WeakStarConverges Ω μn μ ↔
      (∀ n, VectorMeasure.HasBoundedVariation (μn n)) ∧
      VectorMeasure.HasBoundedVariation μ ∧
      ∀ f : C(Ω, ℝ), Tendsto f (cocompact Ω) (𝓝 0) →
        ∀ i : Fin 2,
          Tendsto
            (fun n ↦ ∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (μn n) i])
            atTop (𝓝 (∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])) :=
  Iff.rfl

/-- Coordinate signed measure variation is bounded by vector measure variation. -/
theorem variation_coordSignedMeasure_le {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X R2) (i : Fin 2) :
    (coordSignedMeasure μ i).variation ≤ μ.variation :=
  Measure.le_iff.mpr fun E hE ↦
    VectorMeasure.variation_apply_le_of_forall_eNorm_le hE fun A hA hAE ↦ by
      have h1 : ‖μ A i‖ ≤ ‖μ A‖ := PiLp.norm_apply_le _ i
      calc ‖coordSignedMeasure μ i A‖ₑ = ‖μ A i‖ₑ := by rw [coordSignedMeasure_apply]
        _ ≤ ‖μ A‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal h1
        _ ≤ μ.variation A := VectorMeasure.eNorm_measure_le_variation _ A

/-- Sup-norm bound for integration against a coordinate signed measure. -/
theorem abs_integral_coord_le_mul_variation {Ω : Opens R2} (μ : VectorMeasure Ω R2)
    [hfin : IsFiniteMeasure μ.variation] (i : Fin 2) {f : Ω → ℝ}
    (hf_m : AEStronglyMeasurable f μ.variation) {B : ℝ} (hB : 0 ≤ B)
    (hf_bd : ∀ x : Ω, |f x| ≤ B) :
    |∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i]| ≤
      B * (μ.variation Set.univ).toReal := by
  let σ := coordSignedMeasure μ i
  have hle : σ.variation ≤ μ.variation := variation_coordSignedMeasure_le μ i
  have hfinσ : IsFiniteMeasure σ.variation := isFiniteMeasure_of_le _ hle
  have hpos_le : σ.toJordanDecomposition.posPart ≤ σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; exact Measure.le_add_right le_rfl
  have hneg_le : σ.toJordanDecomposition.negPart ≤ σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; exact Measure.le_add_left le_rfl
  have hf_int : σ.Integrable f :=
    (integrable_const B).mono' (hf_m.mono_measure hle)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd x)
  rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hf_int]
  calc |∫ x : Ω, f x ∂σ.toJordanDecomposition.posPart -
          ∫ x : Ω, f x ∂σ.toJordanDecomposition.negPart|
      ≤ |∫ x : Ω, f x ∂σ.toJordanDecomposition.posPart| +
        |∫ x : Ω, f x ∂σ.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ (∫ x : Ω, ‖f x‖ ∂σ.toJordanDecomposition.posPart) +
        (∫ x : Ω, ‖f x‖ ∂σ.toJordanDecomposition.negPart) :=
        add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
    _ ≤ (∫ _ : Ω, B ∂σ.toJordanDecomposition.posPart) +
        (∫ _ : Ω, B ∂σ.toJordanDecomposition.negPart) :=
        add_le_add
          (integral_mono (hf_int.norm.mono_measure hpos_le) (integrable_const B)
            fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd x)
          (integral_mono (hf_int.norm.mono_measure hneg_le) (integrable_const B)
            fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd x)
    _ = B * (σ.variation Set.univ).toReal := by
        simp only [integral_const, smul_eq_mul, Measure.real]
        rw [← add_mul, mul_comm, ← ENNReal.toReal_add (measure_lt_top _ _).ne
          (measure_lt_top _ _).ne, ← add_apply,
          show σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart = σ.variation from
            SignedMeasure.totalVariation_eq_variation σ]
    _ ≤ B * (μ.variation Set.univ).toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_lt_top _ _).ne (hle Set.univ)) hB

/-- Euclidean pairing bound: `|∫ Φ₀ dμ₀ + ∫ Φ₁ dμ₁| ≤ B |μ|(Ω)` when `‖Φ‖ ≤ B`. -/
theorem exists_rnDeriv_unit {Ω : Opens R2} (μ : VectorMeasure Ω R2)
    [hfin : IsFiniteMeasure μ.variation] :
    ∃ h : Ω → R2,
      Integrable h μ.variation ∧
      (∀ᵐ x ∂μ.variation, ‖h x‖ = 1) ∧
      ∀ (Φ : Ω → R2), AEStronglyMeasurable Φ μ.variation → (∃ B, ∀ x, ‖Φ x‖ ≤ B) →
        (∫ᵛ x : Ω, Φ x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
          (∫ᵛ x : Ω, Φ x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1]) =
          ∫ x : Ω, ⟪Φ x, h x⟫_ℝ ∂μ.variation := by
  let ν : Measure Ω := μ.variation
  have hle : ∀ i : Fin 2, (coordSignedMeasure μ i).variation ≤ ν :=
    fun i ↦ variation_coordSignedMeasure_le μ i
  have hfinσ : ∀ i : Fin 2, IsFiniteMeasure (coordSignedMeasure μ i).variation :=
    fun i ↦ isFiniteMeasure_of_le _ (hle i)
  have hpos_ac : ∀ i : Fin 2, (coordSignedMeasure μ i).toJordanDecomposition.posPart ≪ ν :=
    fun i ↦ Measure.absolutelyContinuous_of_le <|
      (show (coordSignedMeasure μ i).toJordanDecomposition.posPart ≤
          (coordSignedMeasure μ i).variation by
        rw [← SignedMeasure.totalVariation_eq_variation]; exact Measure.le_add_right le_rfl).trans
      (hle i)
  have hneg_ac : ∀ i : Fin 2, (coordSignedMeasure μ i).toJordanDecomposition.negPart ≪ ν :=
    fun i ↦ Measure.absolutelyContinuous_of_le <|
      (show (coordSignedMeasure μ i).toJordanDecomposition.negPart ≤
          (coordSignedMeasure μ i).variation by
        rw [← SignedMeasure.totalVariation_eq_variation]; exact Measure.le_add_left le_rfl).trans
      (hle i)
  let hi : Fin 2 → Ω → ℝ := fun i x ↦
    ((coordSignedMeasure μ i).toJordanDecomposition.posPart.rnDeriv ν x).toReal -
    ((coordSignedMeasure μ i).toJordanDecomposition.negPart.rnDeriv ν x).toReal
  let h : Ω → R2 := fun x ↦ mkR2 (hi 0 x) (hi 1 x)
  have hhi_int : ∀ i : Fin 2, Integrable (hi i) ν := fun i ↦
    (Measure.integrable_toReal_rnDeriv (μ := (coordSignedMeasure μ i).toJordanDecomposition.posPart)
      (ν := ν)).sub
    (Measure.integrable_toReal_rnDeriv (μ := (coordSignedMeasure μ i).toJordanDecomposition.negPart)
      (ν := ν))
  have hh_int : Integrable h ν := by
    have heq : h = fun x ↦ hi 0 x • EuclideanSpace.single 0 (1 : ℝ) +
        hi 1 x • EuclideanSpace.single 1 (1 : ℝ) := by
      funext x; ext i; fin_cases i <;> simp [h]
    rw [heq]; exact ((hhi_int 0).smul_const _).add ((hhi_int 1).smul_const _)
  have hμ_eq_int : ∀ (E : Set Ω), MeasurableSet E → μ E = ∫ x in E, h x ∂ν := fun E hE ↦ by
    ext i
    have hproj : (∫ x in E, h x ∂ν) i = ∫ x in E, h x i ∂ν :=
      (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i)
        hh_int.integrableOn).symm
    rw [hproj, show (fun x ↦ h x i) = hi i from funext fun x ↦ by fin_cases i <;> simp [h]]
    dsimp only [hi]
    have hp_int : IntegrableOn
        (fun x ↦ ((coordSignedMeasure μ i).toJordanDecomposition.posPart.rnDeriv ν x).toReal)
        E ν :=
      (Measure.integrable_toReal_rnDeriv
        (μ := (coordSignedMeasure μ i).toJordanDecomposition.posPart) (ν := ν)).integrableOn
    have hn_int : IntegrableOn
        (fun x ↦ ((coordSignedMeasure μ i).toJordanDecomposition.negPart.rnDeriv ν x).toReal)
        E ν :=
      (Measure.integrable_toReal_rnDeriv
        (μ := (coordSignedMeasure μ i).toJordanDecomposition.negPart) (ν := ν)).integrableOn
    rw [integral_sub hp_int hn_int,
      Measure.setIntegral_toReal_rnDeriv (hpos_ac i),
      Measure.setIntegral_toReal_rnDeriv (hneg_ac i),
      ← Measure.toSignedMeasure_apply_measurable hE,
      ← Measure.toSignedMeasure_apply_measurable hE,
      ← sub_apply, ← JordanDecomposition.toSignedMeasure,
      SignedMeasure.toSignedMeasure_toJordanDecomposition, coordSignedMeasure_apply]
  have hh_norm_le : ∀ᵐ x ∂ν, ‖h x‖ ≤ 1 := by
    let h' : Ω → R2 := hh_int.aestronglyMeasurable.mk h
    have hh'_m : Measurable h' := hh_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hh'_ae : h =ᵐ[ν] h' := hh_int.aestronglyMeasurable.ae_eq_mk
    have hhalf : ∀ (q : R2), ‖q‖ ≤ 1 → ∀ᵐ x ∂ν, ⟪h' x, q⟫_ℝ ≤ 1 := fun q hq ↦ by
      rw [ae_iff]; push Not
      let S : ℕ → Set Ω := fun k ↦ {x | 1 + (1 : ℝ) / ((k : ℝ) + 1) ≤ ⟪h' x, q⟫_ℝ}
      have hsub : {x | 1 < ⟪h' x, q⟫_ℝ} ⊆ ⋃ k : ℕ, S k := fun x hx ↦ by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact Set.mem_iUnion.mpr ⟨k, by
          change 1 + 1 / ((k : ℝ) + 1) ≤ ⟪h' x, q⟫_ℝ
          linarith⟩
      refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
      have hE_m : MeasurableSet (S k) :=
        measurableSet_le measurable_const
          ((continuous_id.inner continuous_const).measurable.comp hh'_m)
      have hinner_eq : ∫ x in S k, ⟪h x, q⟫_ℝ ∂ν = ⟪μ (S k), q⟫_ℝ := by
        rw [hμ_eq_int (S k) hE_m]
        have := ContinuousLinearMap.integral_comp_comm (innerSL ℝ q)
          (hh_int.integrableOn (s := S k))
        simpa [real_inner_comm] using this
      have hint_hq : IntegrableOn (fun x ↦ ⟪h x, q⟫_ℝ) (S k) ν :=
        IntegrableOn.congr_fun ((innerSL ℝ q).integrable_comp hh_int.integrableOn)
          (fun x _ ↦ by simp [real_inner_comm]) hE_m
      have hlow : (1 + (1 : ℝ) / ((k : ℝ) + 1)) * (ν (S k)).toReal ≤ ∫ x in S k, ⟪h x, q⟫_ℝ ∂ν := by
        calc (1 + (1 : ℝ) / ((k : ℝ) + 1)) * (ν (S k)).toReal
            = ∫ _ in S k, (1 + (1 : ℝ) / ((k : ℝ) + 1)) ∂ν := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ x in S k, ⟪h x, q⟫_ℝ ∂ν := by
              refine integral_mono_ae (integrableOn_const (measure_lt_top ν (S k)).ne) hint_hq ?_
              filter_upwards [ae_restrict_of_ae hh'_ae, ae_restrict_mem hE_m] with x hxeq hxmem
              rw [hxeq]; exact hxmem
      have hup : ⟪μ (S k), q⟫_ℝ ≤ (ν (S k)).toReal := by
        calc ⟪μ (S k), q⟫_ℝ ≤ ‖μ (S k)‖ * ‖q‖ := real_inner_le_norm _ _
          _ ≤ ‖μ (S k)‖ * 1 := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
          _ = ‖μ (S k)‖ := mul_one _
          _ ≤ (ν (S k)).toReal := by
              have h1 := VectorMeasure.eNorm_measure_le_variation μ (S k)
              rw [← ofReal_norm] at h1
              exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
                (by simpa [ENNReal.ofReal_toReal (measure_lt_top ν (S k)).ne] using h1)
      have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hzero_real : (ν (S k)).toReal = 0 := by
        have hnn : 0 ≤ (ν (S k)).toReal := ENNReal.toReal_nonneg
        nlinarith
      exact (ENNReal.toReal_eq_zero_iff (ν (S k))).mp hzero_real |>.resolve_right
        (measure_lt_top ν (S k)).ne
    let Q : Set R2 := {q : R2 | ∃ a b : ℚ, q = mkR2 (a : ℝ) (b : ℝ) ∧ ‖q‖ ≤ 1}
    have hQ_cnt : Q.Countable := by
      have : Q ⊆ Set.range fun p : ℚ × ℚ ↦ mkR2 (p.1 : ℝ) (p.2 : ℝ) := by
        rintro q ⟨a, b, rfl, _⟩; exact ⟨(a, b), rfl⟩
      exact (Set.countable_range _).mono this
    have hall : ∀ᵐ x ∂ν, ∀ q ∈ Q, ⟪h' x, q⟫_ℝ ≤ 1 := by
      refine (ae_ball_iff hQ_cnt).mpr fun q hq ↦ ?_
      have hq_le : ‖q‖ ≤ 1 := by obtain ⟨_, _, _, hle⟩ := hq; exact hle
      exact hhalf q hq_le
    filter_upwards [hall, hh'_ae] with x hx hxeq
    rw [hxeq]
    by_contra hgt; push Not at hgt
    have hpos : 0 < ‖h' x‖ := lt_trans zero_lt_one hgt
    let u : R2 := (‖h' x‖⁻¹) • h' x
    have hu_n : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    let δ : ℝ := (1 - ‖h' x‖⁻¹) / 4
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; have : ‖h' x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt; linarith
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show u 0 * (1 - δ) - δ / 2 < u 0 * (1 - δ) by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show u 1 * (1 - δ) - δ / 2 < u 1 * (1 - δ) by linarith)
    have hq_err : ‖mkR2 (a : ℝ) (b : ℝ) - (1 - δ) • u‖ ≤ δ := by
      have h0 : |((a : ℝ) - (1 - δ) * u 0)| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : |((b : ℝ) - (1 - δ) * u 1)| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sq_le_sq₀ (norm_nonneg _) hδ_pos.le, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
      nlinarith [abs_le.mp h0, abs_le.mp h1]
    have hq_norm : ‖mkR2 (a : ℝ) (b : ℝ)‖ ≤ 1 := by
      calc ‖mkR2 (a : ℝ) (b : ℝ)‖
          ≤ ‖mkR2 (a : ℝ) (b : ℝ) - (1 - δ) • u‖ + ‖(1 - δ) • u‖ := by
            simpa [sub_add_cancel] using
              norm_add_le (mkR2 (a : ℝ) (b : ℝ) - (1 - δ) • u) ((1 - δ) • u)
        _ ≤ δ + (1 - δ) * 1 := by
            refine add_le_add hq_err ?_
            rw [norm_smul, Real.norm_of_nonneg (by
              dsimp only [δ]; have := inv_pos.mpr hpos; linarith), hu_n]
        _ = 1 := by ring
    have hbad := hx (mkR2 (a : ℝ) (b : ℝ)) ⟨a, b, rfl, hq_norm⟩
    have hinner_u : ⟪h' x, u⟫_ℝ = ‖h' x‖ := by
      simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    have hlow : ⟪h' x, mkR2 (a : ℝ) (b : ℝ)⟫_ℝ ≥ (1 - 2 * δ) * ‖h' x‖ := by
      have hdiff : |⟪h' x, mkR2 (a : ℝ) (b : ℝ) - (1 - δ) • u⟫_ℝ| ≤ δ * ‖h' x‖ := by
        calc |⟪h' x, mkR2 (a : ℝ) (b : ℝ) - (1 - δ) • u⟫_ℝ|
            ≤ ‖h' x‖ * ‖mkR2 (a : ℝ) (b : ℝ) - (1 - δ) • u‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖h' x‖ * δ := mul_le_mul_of_nonneg_left hq_err hpos.le
          _ = δ * ‖h' x‖ := mul_comm _ _
      have hsub := inner_sub_right (𝕜 := ℝ) (h' x) (mkR2 (a : ℝ) (b : ℝ)) ((1 - δ) • u)
      rw [real_inner_smul_right, hinner_u] at hsub
      linarith [(abs_le.mp hdiff).1]
    have hgt1 : 1 < (1 - 2 * δ) * ‖h' x‖ := by
      dsimp only [δ]
      have : ‖h' x‖⁻¹ * ‖h' x‖ = 1 := inv_mul_cancel₀ hpos.ne'
      nlinarith
    linarith
  have hh_norm_ge : ∀ᵐ x ∂ν, 1 ≤ ‖h x‖ := by
    have hvar_le : ν ≤ ν.withDensity (fun x ↦ ‖h x‖ₑ) :=
      Measure.le_iff.mpr fun E hE ↦
        VectorMeasure.variation_apply_le_of_forall_eNorm_le hE fun A hA _ ↦ by
          rw [hμ_eq_int A hA, withDensity_apply _ hA]
          exact eNorm_integral_le_lintegral_eNorm _
    have hlint_eq : ∫⁻ x : Ω, ‖h x‖ₑ ∂ν = ν Set.univ := by
      refine le_antisymm ?_ ?_
      · calc ∫⁻ x : Ω, ‖h x‖ₑ ∂ν ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂ν :=
              lintegral_mono_ae (by
                filter_upwards [hh_norm_le] with x hx
                rw [← ofReal_norm]; simpa using ENNReal.ofReal_le_ofReal hx)
          _ = ν Set.univ := by rw [lintegral_const, one_mul]
      · simpa [withDensity_apply _ MeasurableSet.univ] using hvar_le Set.univ
    have hdiff_zero : ∫⁻ x : Ω, (1 - ‖h x‖ₑ) ∂ν = 0 := by
      have h1 : ∫⁻ x : Ω, ‖h x‖ₑ ∂ν + ∫⁻ x : Ω, (1 - ‖h x‖ₑ) ∂ν = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂ν := by
        rw [← lintegral_add_left' hh_int.aestronglyMeasurable.eNorm]
        refine lintegral_congr_ae ?_
        filter_upwards [hh_norm_le] with x hx
        exact add_tsub_cancel_of_le (by
          rw [← ofReal_norm]; simpa using ENNReal.ofReal_le_ofReal hx)
      rw [hlint_eq, lintegral_const, one_mul] at h1
      rw [← add_zero (ν Set.univ)] at h1
      exact (ENNReal.add_right_inj (measure_lt_top ν Set.univ).ne).mp (by
        simpa [add_zero] using h1)
    have hae := (lintegral_eq_zero_iff'
      (aemeasurable_const.sub hh_int.aestronglyMeasurable.eNorm)).mp
      hdiff_zero
    filter_upwards [hae] with x hx
    have hle : (1 : ℝ≥0∞) ≤ ‖h x‖ₑ := tsub_eq_zero_iff_le.mp hx
    simpa [← ofReal_norm] using hle
  refine ⟨h, hh_int, ?_, fun Φ hΦ_m ⟨B, hB⟩ ↦ ?_⟩
  · filter_upwards [hh_norm_le, hh_norm_ge] with x h1 h2; exact le_antisymm h1 h2
  · have hB_nn : 0 ≤ max B 0 := le_max_right B 0
    have hΦ_int : ∀ i : Fin 2, Integrable (fun x : Ω ↦ Φ x i) ν := fun i ↦
      (integrable_const (max B 0)).mono'
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hΦ_m)
        (ae_of_all _ fun x ↦ (PiLp.norm_apply_le _ i).trans ((hB x).trans (le_max_left B 0)))
    have hpair_i : ∀ i : Fin 2,
        ∫ᵛ x : Ω, Φ x i ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i] =
          ∫ x : Ω, Φ x i * hi i x ∂ν := fun i ↦ by
      let σ := coordSignedMeasure μ i
      have hfi : σ.Integrable (fun x ↦ Φ x i) := (hΦ_int i).mono_measure (hle i)
      rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hfi]
      have hp := integral_rnDeriv_smul (hpos_ac i) (f := fun x : Ω ↦ Φ x i)
      have hn := integral_rnDeriv_smul (hneg_ac i) (f := fun x : Ω ↦ Φ x i)
      simp only [smul_eq_mul] at hp hn
      rw [← hp, ← hn]
      have hp_rn := Measure.integrable_toReal_rnDeriv
        (μ := σ.toJordanDecomposition.posPart) (ν := ν)
      have hn_rn := Measure.integrable_toReal_rnDeriv
        (μ := σ.toJordanDecomposition.negPart) (ν := ν)
      have hint_p : Integrable (fun x : Ω ↦ (σ.toJordanDecomposition.posPart.rnDeriv ν x).toReal *
          Φ x i) ν :=
        (hp_rn.mul_const (max B 0)).mono'
          (hp_rn.aestronglyMeasurable.mul (hΦ_int i).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans
              ((hB x).trans (le_max_left B 0))) ENNReal.toReal_nonneg)
      have hint_n : Integrable (fun x : Ω ↦ (σ.toJordanDecomposition.negPart.rnDeriv ν x).toReal *
          Φ x i) ν :=
        (hn_rn.mul_const (max B 0)).mono'
          (hn_rn.aestronglyMeasurable.mul (hΦ_int i).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans
              ((hB x).trans (le_max_left B 0))) ENNReal.toReal_nonneg)
      rw [← integral_sub hint_p hint_n]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [hi]; ring)
    rw [hpair_i 0, hpair_i 1]
    have hint_prod : ∀ i : Fin 2, Integrable (fun x : Ω ↦ Φ x i * hi i x) ν := fun i ↦
      ((hhi_int i).norm.const_mul (max B 0)).mono'
        ((hΦ_int i).aestronglyMeasurable.mul (hhi_int i).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ i).trans
            ((hB x).trans (le_max_left B 0))) (norm_nonneg _))
    rw [← integral_add (hint_prod 0) (hint_prod 1)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, mkR2_apply_zero, mkR2_apply_one]; ring

/-- Euclidean pairing bound: `|∫ Φ₀ dμ₀ + ∫ Φ₁ dμ₁| ≤ B |μ|(Ω)` when `‖Φ‖ ≤ B`. -/
theorem abs_integral_pair_le_mul_variation {Ω : Opens R2} (μ : VectorMeasure Ω R2)
    [hfin : IsFiniteMeasure μ.variation] {Φ : Ω → R2}
    (hΦ_m : AEStronglyMeasurable Φ μ.variation) {B : ℝ} (hB : 0 ≤ B)
    (hΦ_bd : ∀ x : Ω, ‖Φ x‖ ≤ B) :
    |(∫ᵛ x : Ω, Φ x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
      (∫ᵛ x : Ω, Φ x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])| ≤
      B * (μ.variation Set.univ).toReal := by
  obtain ⟨h, hh_int, hh_unit, hpair⟩ := exists_rnDeriv_unit μ
  rw [hpair Φ hΦ_m ⟨B, hΦ_bd⟩]
  calc |∫ x : Ω, ⟪Φ x, h x⟫_ℝ ∂μ.variation|
      ≤ ∫ x : Ω, ‖⟪Φ x, h x⟫_ℝ‖ ∂μ.variation := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, B ∂μ.variation := by
        refine integral_mono_ae ((integrable_const B).mono'
          ((hΦ_m.inner hh_int.aestronglyMeasurable).norm)
          (by filter_upwards [hh_unit] with x hx
              rw [norm_norm, Real.norm_eq_abs]
              calc |⟪Φ x, h x⟫_ℝ| ≤ ‖Φ x‖ * ‖h x‖ := abs_real_inner_le_norm _ _
                _ ≤ B * 1 := mul_le_mul (hΦ_bd x) hx.le (norm_nonneg _) hB
                _ = B := mul_one B)) (integrable_const B) ?_
        filter_upwards [hh_unit] with x hx
        rw [Real.norm_eq_abs]
        calc |⟪Φ x, h x⟫_ℝ| ≤ ‖Φ x‖ * ‖h x‖ := abs_real_inner_le_norm _ _
          _ ≤ B * 1 := mul_le_mul (hΦ_bd x) hx.le (norm_nonneg _) hB
          _ = B := mul_one B
    _ = B * (μ.variation Set.univ).toReal := by
        rw [integral_const, smul_eq_mul, Measure.real, mul_comm]

private def radProj (v : R2) : R2 := (max 1 ‖v‖)⁻¹ • v

private lemma radProj_norm_le_one (v : R2) : ‖radProj v‖ ≤ 1 := by
  dsimp only [radProj]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 ‖v‖)))]
  have hpos : 0 < max 1 ‖v‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖v‖)
  rw [inv_mul_le_iff₀ hpos, mul_one]; exact le_max_right 1 ‖v‖

private lemma radProj_continuous : Continuous radProj :=
  ((continuous_const.max continuous_norm).inv₀
    (fun v ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖v‖)).ne')).smul continuous_id

private lemma radProj_norm_sub_le {x y : R2} (hx : ‖x‖ ≤ 1) :
    ‖radProj y - x‖ ≤ ‖y - x‖ := by
  by_cases hy : ‖y‖ ≤ 1
  · have : radProj y = y := by simp [radProj, max_eq_left hy]
    rw [this]
  · push Not at hy
    have hrad : radProj y = ‖y‖⁻¹ • y := by simp [radProj, max_eq_right hy.le]
    rw [hrad, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hy_pos : 0 < ‖y‖ := lt_trans zero_lt_one hy
    let u : R2 := ‖y‖⁻¹ • y
    have hu_n : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hy_pos.ne']
    have hy_eq : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
    have h1 : ‖u - x‖ ^ 2 = 1 - 2 * ⟪u, x⟫_ℝ + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, hu_n]; ring
    have h2 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ‖y‖ * ⟪u, x⟫_ℝ + ‖x‖ ^ 2 := by
      rw [hy_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hy_pos.le, hu_n, mul_one,
        real_inner_smul_left]; ring
    have hcs : ⟪u, x⟫_ℝ ≤ 1 := (real_inner_le_norm u x).trans (by rw [hu_n, one_mul]; exact hx)
    rw [show ‖y‖⁻¹ • y = u from rfl, h1, h2]
    nlinarith

/-- Sharp variational characterization of the total variation of a finite `ℝ²`-valued Radon
measure on an open set `Ω ⊆ ℝ²`. -/
theorem variation_univ_toReal_le_of_forall_cc_le {Ω : Opens R2} (μ : VectorMeasure Ω R2)
    [hfin : IsFiniteMeasure μ.variation] {L : ℝ} (_hL : 0 ≤ L)
    (hbound : ∀ Φ : Ω → R2, Continuous Φ → HasCompactSupport Φ → (∀ x, ‖Φ x‖ ≤ 1) →
      |(∫ᵛ x : Ω, Φ x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
        (∫ᵛ x : Ω, Φ x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])| ≤ L) :
    (μ.variation Set.univ).toReal ≤ L := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨h, hh_int, hh_unit, hpair⟩ := exists_rnDeriv_unit μ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hg_cpt, hg_dist, hg_cont, hg_int⟩ :=
    hh_int.exists_hasCompactSupport_integral_sub_le hε
  let Φ : Ω → R2 := fun x ↦ radProj (g x)
  have hΦ_cont : Continuous Φ := radProj_continuous.comp hg_cont
  have hΦ_cpt : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact hg_cpt fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [Φ, radProj, image_eq_zero_of_notMem_tsupport hnot])
  have hΦ_le : ∀ x : Ω, ‖Φ x‖ ≤ 1 := fun x ↦ radProj_norm_le_one (g x)
  have h1 := hbound Φ hΦ_cont hΦ_cpt hΦ_le
  rw [hpair Φ hΦ_cont.aestronglyMeasurable ⟨1, hΦ_le⟩] at h1
  have hnorm_eq : (μ.variation Set.univ).toReal = ∫ x : Ω, ⟪h x, h x⟫_ℝ ∂μ.variation := by
    calc (μ.variation Set.univ).toReal
        = ∫ _ : Ω, (1 : ℝ) ∂μ.variation := by
          rw [integral_const, smul_eq_mul, Measure.real, mul_one]
      _ = ∫ x : Ω, ⟪h x, h x⟫_ℝ ∂μ.variation :=
          integral_congr_ae (by
            filter_upwards [hh_unit] with x hx
            rw [real_inner_self_eq_norm_sq, hx]; norm_num)
  have hint_hh : Integrable (fun x : Ω ↦ ⟪h x, h x⟫_ℝ) μ.variation :=
    (integrable_const (1 : ℝ)).mono'
      (hh_int.aestronglyMeasurable.inner hh_int.aestronglyMeasurable)
      (by filter_upwards [hh_unit] with x hx; simp [hx])
  have hint_Φh : Integrable (fun x : Ω ↦ ⟪Φ x, h x⟫_ℝ) μ.variation :=
    (integrable_const (1 : ℝ)).mono'
      (hΦ_cont.aestronglyMeasurable.inner hh_int.aestronglyMeasurable)
      (by filter_upwards [hh_unit] with x hx
          exact (abs_real_inner_le_norm _ _).trans (by rw [hx, mul_one]; exact hΦ_le x))
  have hgap : (∫ x : Ω, ⟪h x, h x⟫_ℝ ∂μ.variation) - (∫ x : Ω, ⟪Φ x, h x⟫_ℝ ∂μ.variation) ≤ ε := by
    rw [← integral_sub hint_hh hint_Φh]
    calc ∫ x : Ω, (⟪h x, h x⟫_ℝ - ⟪Φ x, h x⟫_ℝ) ∂μ.variation
        = ∫ x : Ω, ⟪h x - Φ x, h x⟫_ℝ ∂μ.variation :=
          integral_congr_ae (ae_of_all _ fun x ↦ (inner_sub_left _ _ _).symm)
      _ ≤ ∫ x : Ω, ‖h x - g x‖ ∂μ.variation := by
          refine integral_mono_ae ?_ (hh_int.sub hg_int).norm ?_
          · exact (hh_int.sub hg_int).norm.mono'
              ((hh_int.aestronglyMeasurable.sub hΦ_cont.aestronglyMeasurable).inner
                hh_int.aestronglyMeasurable)
              (by filter_upwards [hh_unit] with x hx
                  rw [Real.norm_eq_abs]
                  calc |⟪h x - Φ x, h x⟫_ℝ| ≤ ‖h x - Φ x‖ * ‖h x‖ := abs_real_inner_le_norm _ _
                    _ = ‖Φ x - h x‖ := by rw [hx, mul_one, norm_sub_rev]
                    _ ≤ ‖g x - h x‖ := radProj_norm_sub_le hx.le
                    _ = ‖h x - g x‖ := norm_sub_rev _ _)
          · filter_upwards [hh_unit] with x hx
            calc ⟪h x - Φ x, h x⟫_ℝ ≤ ‖h x - Φ x‖ * ‖h x‖ := real_inner_le_norm _ _
              _ = ‖Φ x - h x‖ := by rw [hx, mul_one, norm_sub_rev]
              _ ≤ ‖g x - h x‖ := radProj_norm_sub_le hx.le
              _ = ‖h x - g x‖ := norm_sub_rev _ _
      _ ≤ ε := hg_dist
  linarith [(abs_le.mp h1).2]

private lemma integrableOn_value_mul_of_cont_cpt {Ω : Opens R2} (ψ : W1p volume Ω 1)
    {g : R2 → ℝ} (hg : Continuous g ∧ HasCompactSupport g) :
    IntegrableOn (fun x ↦ W1p.value ψ x * g x) (Ω : Set R2) volume := by
  obtain ⟨B, hB⟩ := hg.2.exists_bound_of_continuous hg.1
  exact ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value ψ))).norm.const_mul (max B 0)).mono'
    ((Lp.aestronglyMeasurable (W1p.value ψ)).mul hg.1.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg _))

theorem td2_functional_cont_ext {Ω : Opens R2} {ψ : W1p volume Ω 1}
    {M : ℝ} (hM : 0 ≤ M) (T : 𝓓(Ω, ℝ) → R2 → ℝ)
    (hT_lin : ∀ a b : ℝ, ∀ φ₁ φ₂ : 𝓓(Ω, ℝ), ∀ x, T (a • φ₁ + b • φ₂) x = a * T φ₁ x + b * T φ₂ x)
    (hT_cc : ∀ φ : 𝓓(Ω, ℝ), Continuous (T φ) ∧ HasCompactSupport (T φ))
    (hT_bd : ∀ φ : 𝓓(Ω, ℝ), ∀ B : ℝ, 0 ≤ B → (∀ x, |φ x| ≤ B) →
      |∫ x in (Ω : Set R2), W1p.value ψ x * T φ x| ≤ M * B) :
    ∃ (μp μn : Measure Ω), μp.Regular ∧ μn.Regular ∧
      μp Set.univ ≤ ENNReal.ofReal M ∧ μn Set.univ ≤ ENNReal.ofReal M ∧
      ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in (Ω : Set R2), W1p.value ψ x * T φ x =
          ∫ x : Ω, φ x ∂μp - ∫ x : Ω, φ x ∂μn := by
  -- Define `Λ : C_c(Ω, ℝ) →ₗ[ℝ] ℝ` via uniform approximation by `𝓓(Ω, ℝ)`.
  have hex_approx : ∀ (f : C_c(Ω, ℝ)) (ε : ℝ), 0 < ε →
      ∃ φ : 𝓓(Ω, ℝ), ∀ x : Ω, |φ x - f x| ≤ ε := fun f ε hε ↦ by
    classical
    let K : Set R2 := (Subtype.val : Ω → R2) '' tsupport (f : Ω → ℝ)
    have hK_cpt : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
    have hK_sub : K ⊆ (Ω : Set R2) := by rintro _ ⟨x, _, rfl⟩; exact x.2
    obtain ⟨δ, hδ_pos, hthick⟩ : ∃ δ : ℝ, 0 < δ ∧ cthickening δ K ⊆ (Ω : Set R2) := by
      have hc : IsClosed ((Ω : Set R2)ᶜ) := Ω.isOpen.isClosed_compl
      have hdisj : Disjoint K ((Ω : Set R2)ᶜ) := Set.disjoint_compl_right_iff_subset.mpr hK_sub
      by_cases hne : K.Nonempty
      · by_cases hce : ((Ω : Set R2)ᶜ).Nonempty
        · obtain ⟨δ, hδ, hsub⟩ := hK_cpt.exists_thickening_subset_open Ω.isOpen hK_sub
          exact ⟨δ / 2, by linarith, (cthickening_subset_thickening' hδ (by linarith) K).trans hsub⟩
        · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hce
          exact ⟨1, zero_lt_one, by rw [hce]; exact Set.subset_univ _⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, by rw [hne]; simp⟩
    let fe : R2 → ℝ := fun x ↦ if h : x ∈ (Ω : Set R2) then f ⟨x, h⟩ else 0
    have hfe_ts : tsupport fe ⊆ K := by
      refine closure_minimal (fun x hx ↦ ?_) hK_cpt.isClosed
      by_cases hmem : x ∈ (Ω : Set R2)
      · have hne : f ⟨x, hmem⟩ ≠ 0 := fun h0 ↦ hx (by
          dsimp only [fe]; rw [dite_eq_left hmem]; exact h0)
        exact ⟨⟨x, hmem⟩, subset_tsupport _ hne, rfl⟩
      · exact absurd (by dsimp only [fe]; rw [dite_eq_right hmem]) hx
    have hfe_cont : Continuous fe := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hmem : x ∈ (Ω : Set R2)
      · let g : R2 → Ω := fun y ↦ if hy : y ∈ (Ω : Set R2) then ⟨y, hy⟩ else ⟨x, hmem⟩
        have hg_cont : ContinuousAt g x := by
          have : ContinuousOn g (Ω : Set R2) :=
            continuousOn_iff_continuous_domRestrict.mpr (by
              have heq : (Ω : Set R2).domRestrict g = id := funext fun y ↦ by
                ext; dsimp only [Set.domRestrict, g, id]; rw [dite_eq_left y.2]
              rw [heq]; exact continuous_id)
          exact this.continuousAt (Ω.isOpen.mem_nhds hmem)
        refine ((f.continuous.continuousAt).comp hg_cont).congr_of_eventuallyEq ?_
        filter_upwards [Ω.isOpen.mem_nhds hmem] with y hy
        dsimp only [fe, g, Function.comp_apply]; rw [dite_eq_left hy, dite_eq_left hy]; rfl
      · have hnotK : x ∉ K := fun h ↦ hmem (hK_sub h)
        have hopen : IsOpen (Kᶜ) := hK_cpt.isClosed.isOpen_compl
        have hev : fe =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen.mem_nhds hnotK] with y hy
          by_contra hne; exact hy (hfe_ts (subset_tsupport _ hne))
        exact continuousAt_const.congr_of_eventuallyEq hev
    obtain ⟨φ, _, hdist⟩ := hfe_cont.exists_testFunction_dist_le hK_cpt hfe_ts hδ_pos hthick hε
    exact ⟨φ, fun x ↦ by simpa [Real.dist_eq, fe, x.2] using hdist x.1⟩
  have hval_uniq : ∀ (f : C_c(Ω, ℝ)),
      ∃! l : ℝ, ∀ ε > 0, ∃ φ : 𝓓(Ω, ℝ), (∀ x : Ω, |φ x - f x| ≤ ε) ∧
        |(∫ x in (Ω : Set R2), W1p.value ψ x * T φ x) - l| ≤ M * ε := by
    intro f
    choose φ hφ using fun n : ℕ ↦ hex_approx f (1 / ((n : ℝ) + 1)) (by positivity)
    let seq : ℕ → ℝ := fun n ↦ ∫ x in (Ω : Set R2), W1p.value ψ x * T (φ n) x
    have hcauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M + 1) / ε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hdiff_eq : seq m - seq n =
          ∫ x in (Ω : Set R2), W1p.value ψ x * T (φ m - φ n) x := by
        dsimp only [seq]
        rw [← integral_sub (integrableOn_value_mul_of_cont_cpt ψ (hT_cc (φ m)))
          (integrableOn_value_mul_of_cont_cpt ψ (hT_cc (φ n)))]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have := hT_lin 1 (-1) (φ m) (φ n) x
        simp only [one_smul, neg_smul, ← sub_eq_add_neg, one_mul, neg_mul] at this
        change W1p.value ψ x * T (φ m) x - W1p.value ψ x * T (φ n) x =
          W1p.value ψ x * T (φ m - φ n) x
        rw [this]; ring
      rw [hdiff_eq]
      have hbd_sub : ∀ x : R2, |(φ m - φ n) x| ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := fun x ↦ by
        by_cases hx : x ∈ (Ω : Set R2)
        · calc |φ m x - φ n x| = |(φ m x - f ⟨x, hx⟩) - (φ n x - f ⟨x, hx⟩)| := by ring_nf
            _ ≤ |φ m x - f ⟨x, hx⟩| + |φ n x - f ⟨x, hx⟩| := abs_sub _ _
            _ ≤ _ := add_le_add (hφ m ⟨x, hx⟩) (hφ n ⟨x, hx⟩)
        · have h0 : ∀ p : 𝓓(Ω, ℝ), p x = 0 := fun p ↦
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (p.tsupport_subset h)
          change |φ m x - φ n x| ≤ _
          rw [h0 (φ m), h0 (φ n), sub_self, abs_zero]; positivity
      have hbd := hT_bd (φ m - φ n) (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) (by positivity) hbd_sub
      have hsm : 1 / ((m : ℝ) + 1) < ε / (2 * (M + 1)) := by
        rw [one_div_lt (by positivity) (by positivity)]
        have : (N : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hm
        linarith [show 1 / (ε / (2 * (M + 1))) = 2 * (M + 1) / ε by field_simp]
      have hsn : 1 / ((n : ℝ) + 1) < ε / (2 * (M + 1)) := by
        rw [one_div_lt (by positivity) (by positivity)]
        have : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
        linarith [show 1 / (ε / (2 * (M + 1))) = 2 * (M + 1) / ε by field_simp]
      calc |∫ x in (Ω : Set R2), W1p.value ψ x * T (φ m - φ n) x|
          ≤ M * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := hbd
        _ ≤ M * (ε / (2 * (M + 1)) + ε / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_left (add_le_add hsm.le hsn.le) hM
        _ = ε * (M / (M + 1)) := by field_simp; ring
        _ < ε * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by linarith)).mpr (by linarith)) hε
        _ = ε := mul_one ε
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨l, ?_, ?_⟩
    · intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨φ N, fun x ↦ (hφ N x).trans hN.le, ?_⟩
      -- Pass to the limit in `|seq N - seq k| ≤ M * (1/(N+1) + 1/(k+1))`.
      have hbound_k : ∀ k : ℕ, |seq N - seq k| ≤ M * (1 / ((N : ℝ) + 1) + 1 / ((k : ℝ) + 1)) :=
        fun k ↦ by
          have hdiff_eq : seq N - seq k =
              ∫ x in (Ω : Set R2), W1p.value ψ x * T (φ N - φ k) x := by
            dsimp only [seq]
            rw [← integral_sub (integrableOn_value_mul_of_cont_cpt ψ (hT_cc (φ N)))
              (integrableOn_value_mul_of_cont_cpt ψ (hT_cc (φ k)))]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            have := hT_lin 1 (-1) (φ N) (φ k) x
            simp only [one_smul, neg_smul, ← sub_eq_add_neg, one_mul, neg_mul] at this
            change W1p.value ψ x * T (φ N) x - W1p.value ψ x * T (φ k) x =
              W1p.value ψ x * T (φ N - φ k) x
            rw [this]; ring
          rw [hdiff_eq]
          refine hT_bd (φ N - φ k) _ (by positivity) fun x ↦ ?_
          by_cases hx : x ∈ (Ω : Set R2)
          · calc |φ N x - φ k x| = |(φ N x - f ⟨x, hx⟩) - (φ k x - f ⟨x, hx⟩)| := by ring_nf
              _ ≤ |φ N x - f ⟨x, hx⟩| + |φ k x - f ⟨x, hx⟩| := abs_sub _ _
              _ ≤ _ := add_le_add (hφ N ⟨x, hx⟩) (hφ k ⟨x, hx⟩)
          · have h0 : ∀ p : 𝓓(Ω, ℝ), p x = 0 := fun p ↦
              image_eq_zero_of_notMem_tsupport fun h ↦ hx (p.tsupport_subset h)
            change |φ N x - φ k x| ≤ _
            rw [h0 (φ N), h0 (φ k), sub_self, abs_zero]; positivity
      have hL_t : Tendsto (fun k ↦ |seq N - seq k|) atTop (𝓝 |seq N - l|) :=
        (tendsto_const_nhds.sub hl).abs
      have hR_t : Tendsto (fun k : ℕ ↦ M * (1 / ((N : ℝ) + 1) + 1 / ((k : ℝ) + 1))) atTop
          (𝓝 (M * (1 / ((N : ℝ) + 1)))) := by
        simpa [add_zero] using
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul M
      exact (le_of_tendsto_of_tendsto' hL_t hR_t hbound_k).trans
        (mul_le_mul_of_nonneg_left hN.le hM)
    · intro l' hl'
      refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      obtain ⟨p1, hp1, hb1⟩ := hl' (ε / (4 * (M + 1))) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * (M + 1)) by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hl (ε / 4) (by linarith)
      let k := max N N2
      have hk1 : 1 / ((k : ℝ) + 1) ≤ ε / (4 * (M + 1)) := by
        have : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (le_max_left N N2)
        exact (one_div_le_one_div_of_le (by positivity) this).trans hN.le
      have hk2 : |seq k - l| < ε / 4 := by simpa [Real.dist_eq] using hN2 k (le_max_right N N2)
      have hdiff_eq : seq k - ∫ x in (Ω : Set R2), W1p.value ψ x * T p1 x =
          ∫ x in (Ω : Set R2), W1p.value ψ x * T (φ k - p1) x := by
        dsimp only [seq]
        rw [← integral_sub (integrableOn_value_mul_of_cont_cpt ψ (hT_cc (φ k)))
          (integrableOn_value_mul_of_cont_cpt ψ (hT_cc p1))]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have := hT_lin 1 (-1) (φ k) p1 x
        simp only [one_smul, neg_smul, ← sub_eq_add_neg, one_mul, neg_mul] at this
        change W1p.value ψ x * T (φ k) x - W1p.value ψ x * T p1 x =
          W1p.value ψ x * T (φ k - p1) x
        rw [this]; ring
      have hmid : |seq k - ∫ x in (Ω : Set R2), W1p.value ψ x * T p1 x| ≤
          M * (ε / (2 * (M + 1))) := by
        rw [hdiff_eq]
        refine (hT_bd (φ k - p1) (ε / (2 * (M + 1))) (by positivity) fun x ↦ ?_).trans le_rfl
        by_cases hx : x ∈ (Ω : Set R2)
        · calc |φ k x - p1 x| = |(φ k x - f ⟨x, hx⟩) - (p1 x - f ⟨x, hx⟩)| := by ring_nf
            _ ≤ |φ k x - f ⟨x, hx⟩| + |p1 x - f ⟨x, hx⟩| := abs_sub _ _
            _ ≤ ε / (4 * (M + 1)) + ε / (4 * (M + 1)) :=
              add_le_add ((hφ k ⟨x, hx⟩).trans hk1) (hp1 ⟨x, hx⟩)
            _ = ε / (2 * (M + 1)) := by field_simp; ring
        · have h0 : ∀ p : 𝓓(Ω, ℝ), p x = 0 := fun p ↦
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (p.tsupport_subset h)
          change |φ k x - p1 x| ≤ _
          rw [h0 (φ k), h0 p1, sub_self, abs_zero]; positivity
      have htri : |l' - l| ≤ |(∫ x in (Ω : Set R2), W1p.value ψ x * T p1 x) - l'| +
          |seq k - ∫ x in (Ω : Set R2), W1p.value ψ x * T p1 x| + |seq k - l| := by
        calc |l' - l| = |(l' - seq k) + (seq k - l)| := by ring_nf
          _ ≤ |l' - seq k| + |seq k - l| := abs_add_le _ _
          _ ≤ |(∫ x in (Ω : Set R2), W1p.value ψ x * T p1 x) - l'| +
              |seq k - ∫ x in (Ω : Set R2), W1p.value ψ x * T p1 x| + |seq k - l| := by
            have h2 := abs_add_le (seq k - ∫ x in (Ω : Set R2), W1p.value ψ x * T p1 x)
              ((∫ x in (Ω : Set R2), W1p.value ψ x * T p1 x) - l')
            simp only [sub_add_sub_cancel] at h2
            rw [abs_sub_comm l' (seq k)]; linarith
      have hsum_bd : M * (ε / (4 * (M + 1))) + M * (ε / (2 * (M + 1))) ≤ 3 * ε / 4 := by
        have hM1 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        calc M * (ε / (4 * (M + 1))) + M * (ε / (2 * (M + 1)))
            = (3 * ε / 4) * (M / (M + 1)) := by field_simp; ring
          _ ≤ (3 * ε / 4) * 1 := mul_le_mul_of_nonneg_left hM1 (by linarith)
          _ = 3 * ε / 4 := mul_one _
      linarith
  let Λ_fun : C_c(Ω, ℝ) → ℝ := fun f ↦ Classical.choose (hval_uniq f)
  have hΛ_spec : ∀ (f : C_c(Ω, ℝ)) (ε : ℝ), 0 < ε →
      ∃ φ : 𝓓(Ω, ℝ), (∀ x : Ω, |φ x - f x| ≤ ε) ∧
        |(∫ x in (Ω : Set R2), W1p.value ψ x * T φ x) - Λ_fun f| ≤ M * ε :=
    fun f ↦ (Classical.choose_spec (hval_uniq f)).1
  have hΛ_bd : ∀ (f : C_c(Ω, ℝ)) (B : ℝ), 0 ≤ B → (∀ x : Ω, |f x| ≤ B) →
      |Λ_fun f| ≤ M * B := fun f B hB hfB ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨φ, hφ_a, hφ_b⟩ := hΛ_spec f (ε / (2 * (M + 1))) (by positivity)
    have hbdφ : |∫ x in (Ω : Set R2), W1p.value ψ x * T φ x| ≤ M * (B + ε / (2 * (M + 1))) :=
      hT_bd φ _ (by positivity) fun x ↦ by
        by_cases hx : x ∈ (Ω : Set R2)
        · calc |φ x| = |(φ x - f ⟨x, hx⟩) + f ⟨x, hx⟩| := by ring_nf
            _ ≤ |φ x - f ⟨x, hx⟩| + |f ⟨x, hx⟩| := abs_add_le _ _
            _ ≤ ε / (2 * (M + 1)) + B := add_le_add (hφ_a ⟨x, hx⟩) (hfB ⟨x, hx⟩)
            _ = B + ε / (2 * (M + 1)) := add_comm _ _
        · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
          rw [h0, abs_zero]; positivity
    have htri := abs_sub_le (Λ_fun f) (∫ x in (Ω : Set R2), W1p.value ψ x * T φ x) 0
    simp only [sub_zero] at htri
    rw [abs_sub_comm (Λ_fun f)] at htri
    have hsmall : M * (ε / (2 * (M + 1))) ≤ ε / 2 := by
      have hM1 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc M * (ε / (2 * (M + 1))) = (ε / 2) * (M / (M + 1)) := by field_simp
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hM1 (by linarith)
        _ = ε / 2 := mul_one _
    linarith
  let Λ : C_c(Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Λ_fun
      map_add' := fun f₁ f₂ ↦ by
        refine (Classical.choose_spec (hval_uniq (f₁ + f₂))).2 (Λ_fun f₁ + Λ_fun f₂) ?_ |>.symm
        intro ε hε
        obtain ⟨φ₁, h1a, h1b⟩ := hΛ_spec f₁ (ε / 2) (by linarith)
        obtain ⟨φ₂, h2a, h2b⟩ := hΛ_spec f₂ (ε / 2) (by linarith)
        refine ⟨φ₁ + φ₂, fun x ↦ ?_, ?_⟩
        · change |φ₁ x + φ₂ x - (f₁ x + f₂ x)| ≤ ε
          calc |φ₁ x + φ₂ x - (f₁ x + f₂ x)| = |(φ₁ x - f₁ x) + (φ₂ x - f₂ x)| := by ring_nf
            _ ≤ |φ₁ x - f₁ x| + |φ₂ x - f₂ x| := abs_add_le _ _
            _ ≤ ε / 2 + ε / 2 := add_le_add (h1a x) (h2a x)
            _ = ε := by ring
        · have hadd : ∫ x in (Ω : Set R2), W1p.value ψ x * T (φ₁ + φ₂) x =
              (∫ x in (Ω : Set R2), W1p.value ψ x * T φ₁ x) +
              (∫ x in (Ω : Set R2), W1p.value ψ x * T φ₂ x) := by
            rw [← integral_add (integrableOn_value_mul_of_cont_cpt ψ (hT_cc φ₁))
              (integrableOn_value_mul_of_cont_cpt ψ (hT_cc φ₂))]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            have := hT_lin 1 1 φ₁ φ₂ x
            simp only [one_smul, one_mul] at this
            dsimp only; rw [this]; ring
          rw [hadd]
          calc |((∫ x in (Ω : Set R2), W1p.value ψ x * T φ₁ x) +
                  (∫ x in (Ω : Set R2), W1p.value ψ x * T φ₂ x)) - (Λ_fun f₁ + Λ_fun f₂)|
              = |((∫ x in (Ω : Set R2), W1p.value ψ x * T φ₁ x) - Λ_fun f₁) +
                  ((∫ x in (Ω : Set R2), W1p.value ψ x * T φ₂ x) - Λ_fun f₂)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
            _ ≤ M * (ε / 2) + M * (ε / 2) := add_le_add h1b h2b
            _ = M * ε := by ring
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        by_cases hc : c = 0
        · subst hc; simp only [zero_smul, zero_mul]
          exact le_antisymm (by
            have := hΛ_bd 0 0 le_rfl (fun _ ↦ by simp)
            simpa using (abs_le.mp this).2) (by
            have := hΛ_bd 0 0 le_rfl (fun _ ↦ by simp)
            simpa using (abs_le.mp this).1)
        · refine (Classical.choose_spec (hval_uniq (c • f))).2 (c * Λ_fun f) ?_ |>.symm
          intro ε hε
          have hcp : 0 < |c| := abs_pos.mpr hc
          obtain ⟨φ, ha, hb⟩ := hΛ_spec f (ε / |c|) (by positivity)
          refine ⟨c • φ, fun x ↦ ?_, ?_⟩
          · change |c * φ x - c * f x| ≤ ε
            rw [← mul_sub, abs_mul]
            exact (mul_le_mul_of_nonneg_left (ha x) hcp.le).trans_eq (mul_div_cancel₀ ε hcp.ne')
          · have hsm : ∫ x in (Ω : Set R2), W1p.value ψ x * T (c • φ) x =
                c * ∫ x in (Ω : Set R2), W1p.value ψ x * T φ x := by
              rw [← integral_const_mul]
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              have := hT_lin c 0 φ 0 x
              simp only [zero_smul, add_zero, zero_mul] at this
              change W1p.value ψ x * T (c • φ) x = c * (W1p.value ψ x * T φ x)
              rw [this]; ring
            rw [hsm, ← mul_sub, abs_mul]
            calc |c| * |(∫ x in (Ω : Set R2), W1p.value ψ x * T φ x) - Λ_fun f|
                ≤ |c| * (M * (ε / |c|)) := mul_le_mul_of_nonneg_left hb hcp.le
              _ = M * ε := by field_simp [hcp.ne'] }
  have hΛ_ord : ∀ f : C_c(Ω, ℝ), BddAbove (Λ '' Set.Icc 0 f) := fun f ↦ by
    obtain ⟨B, hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    refine ⟨M * max B 0, ?_⟩
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    exact (abs_le.mp (hΛ_bd g (max B 0) (le_max_right B 0) fun x ↦ by
      rw [abs_of_nonneg (hg0 x)]
      exact (hgf x).trans ((le_abs_self _).trans ((hB x).trans (le_max_left B 0))))).2
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let μp : Measure Ω := _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart Λ hΛ_ord)
  let μn : Measure Ω := _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart Λ hΛ_ord)
  have hmass_le : ∀ (P : C_c(Ω, ℝ) →ₚ[ℝ] ℝ),
      (∀ f : C_c(Ω, ℝ), 0 ≤ f → (∀ x, f x ≤ 1) → P f ≤ M) →
      _root_.RealRMK.rieszMeasure P Set.univ ≤ ENNReal.ofReal M := fun P hP ↦ by
    rw [isOpen_univ.measure_eq_iSup_isCompact]
    refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hK ↦ ?_
    obtain ⟨f, hf_eq, hf_mem⟩ := exists_cc_one_of_isCompact hK
    calc _root_.RealRMK.rieszMeasure P K
        ≤ ∫⁻ x : Ω, ENNReal.ofReal (f x) ∂_root_.RealRMK.rieszMeasure P := by
          calc _root_.RealRMK.rieszMeasure P K
              = ∫⁻ x : Ω, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂_root_.RealRMK.rieszMeasure P := by
                rw [lintegral_indicator hK.isClosed.measurableSet, lintegral_one,
                  Measure.restrict_apply_univ]
            _ ≤ ∫⁻ x : Ω, ENNReal.ofReal (f x) ∂_root_.RealRMK.rieszMeasure P :=
                lintegral_mono fun x ↦ by
                  by_cases hx : x ∈ K
                  · rw [Set.indicator_of_mem hx, hf_eq x hx]; norm_num
                  · rw [Set.indicator_of_notMem hx]; exact zero_le
      _ = ENNReal.ofReal (∫ x : Ω, f x ∂_root_.RealRMK.rieszMeasure P) :=
          (ofReal_integral_eq_lintegral_ofReal
            (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
            (ae_of_all _ fun x ↦ (hf_mem x).1)).symm
      _ = ENNReal.ofReal (P f) := by rw [_root_.RealRMK.integral_rieszMeasure P f]
      _ ≤ ENNReal.ofReal M :=
          ENNReal.ofReal_le_ofReal (hP f (fun x ↦ (hf_mem x).1) (fun x ↦ (hf_mem x).2))
  refine ⟨μp, μn, _root_.RealRMK.regular_rieszMeasure _, _root_.RealRMK.regular_rieszMeasure _,
    hmass_le _ (fun f hf0 hf1 ↦
      TauCeti.RealRMK.posPart_apply_le hΛ_ord hf0 fun g hg0 hgf ↦
        (abs_le.mp (hΛ_bd g 1 zero_le_one fun x ↦ by
          rw [abs_of_nonneg (hg0 x)]; exact (hgf x).trans (hf1 x))).2.trans (by ring_nf; rfl)),
    hmass_le _ (fun f hf0 hf1 ↦
      TauCeti.RealRMK.negPart_apply_le hΛ_ord hf0 fun g hg0 hgf ↦ by
        have hg1 := (abs_le.mp (hΛ_bd g 1 zero_le_one fun x ↦ by
          rw [abs_of_nonneg (hg0 x)]; exact (hgf x).trans (hf1 x))).1
        change -(M * 1) ≤ Λ g at hg1
        linarith),
    fun φ ↦ ?_⟩
  let fφ : C_c(Ω, ℝ) :=
    ⟨⟨fun x : Ω ↦ φ x, φ.continuous.comp continuous_subtype_val⟩,
      by
        have hK : IsCompact ((Subtype.val : Ω → R2) ⁻¹' tsupport (φ : R2 → ℝ)) :=
          (Topology.IsInducing.subtypeVal).isCompact_preimage' φ.hasCompactSupport
            (by simpa [Subtype.range_coe_subtype] using φ.tsupport_subset)
        exact HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ subset_tsupport _ hx⟩
  have hrep := TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
    hΛ_ord fφ
  have heq : Λ fφ = ∫ x in (Ω : Set R2), W1p.value ψ x * T φ x :=
    ((Classical.choose_spec (hval_uniq fφ)).2 _ fun ε hε ↦
      ⟨φ, fun x ↦ by change |φ x - φ x| ≤ ε; simp [hε.le], by
        simp only [sub_self, abs_zero]; exact mul_nonneg hM hε.le⟩).symm
  rw [← heq]; exact hrep.symm


end Papers.arxiv_2611_07837
