module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.WeakSignal

/-!
# Uniform control of inverse bias through weak limits
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {C : ℝ}

theorem cost_bound {μ : ProbabilityMeasure X} {g : X → ℝ≥0∞} {s : ℕ → X → ℝ}
    (hC : 0 ≤ C) (hg : Measurable g) (hs : ∀ n, Continuous (s n))
    (hp : ∀ n x, 0 ≤ s n x) (hm : ∀ n, mean μ (s n) ≤ C)
    (he : ∀ x, Tendsto (fun n ↦ ENNReal.ofReal (s n x)) atTop (𝓝 (g x))) :
    (∀ᵐ x ∂(μ : Measure X), g x < ⊤) ∧
    Integrable (fun x ↦ (g x).toReal) (μ : Measure X) ∧
    mean μ (fun x ↦ (g x).toReal) ≤ C := by
  let u (n : ℕ) (x : X) := ENNReal.ofReal (s n x)
  have hu (n : ℕ) : Measurable (u n) := (hs n).measurable.ennreal_ofReal
  have hv (n : ℕ) : (∫⁻ x, u n x ∂(μ : Measure X)) ≤ ENNReal.ofReal C := by
    unfold u
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable μ (hs n))
      (Eventually.of_forall (hp n))]
    exact ENNReal.ofReal_le_ofReal (hm n)
  have hb : (∫⁻ x, g x ∂(μ : Measure X)) ≤ ENNReal.ofReal C := by
    have ht := lintegral_liminf_le (μ := (μ : Measure X)) (u := atTop) hu
    have hh (x : X) : liminf (fun n ↦ u n x) atTop = g x := (he x).liminf_eq
    simp only [hh] at ht
    exact ht.trans (liminf_le_of_frequently_le' (Eventually.of_forall hv).frequently)
  have hfin := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have ha := ae_lt_top hg hfin
  refine ⟨ha, integrable_toReal_of_lintegral_ne_top hg.aemeasurable hfin, ?_⟩
  rw [mean, integral_toReal hg.aemeasurable ha]
  exact (ENNReal.le_ofReal_iff_toReal_le hfin hC).mp hb

/-- Interior support and an integrable bound on the inverse of the smaller
of the two probabilities. -/
structure InteriorBound (μ : ProbabilityMeasure BitProb) (C : ℝ) : Prop where
  interior : ∀ᵐ x ∂(μ : Measure BitProb), ((x : BitProb) : ℝ) ∈ Set.Ioo (0 : ℝ) 1
  finite : Integrable (fun x : BitProb ↦ G x) (μ : Measure BitProb)
  bound : mean μ (fun x ↦ G x) ≤ C

/-- Distance to the closest endpoint of the bit interval. -/
@[expose] def gap (x : BitProb) := min (x : ℝ) (1 - x)

theorem gap_nonneg (x : BitProb) : 0 ≤ gap x :=
  le_min x.property.1 (sub_nonneg.mpr x.property.2)

theorem gap_continuous : Continuous gap :=
  continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)

/-- Continuous lower approximations to the extended inverse, including both endpoints. -/
@[expose] def clipped (n : ℕ) (x : BitProb) := (max (1 / ((n : ℝ) + 1)) (gap x))⁻¹

theorem clipped_pos (n : ℕ) (x : BitProb) : 0 < clipped n x :=
  inv_pos.mpr (lt_max_of_lt_left (by positivity))

theorem clipped_continuous (n : ℕ) : Continuous (clipped n) :=
  (continuous_const.max gap_continuous).inv₀ fun _ ↦
    (lt_max_of_lt_left (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne'

theorem clipped_limit (x : BitProb) :
    Tendsto (fun n ↦ ENNReal.ofReal (clipped n x)) atTop
      (𝓝 (ENNReal.ofReal (gap x))⁻¹) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).max
    (tendsto_const_nhds (x := gap x))
  rw [max_eq_right (gap_nonneg x)] at h
  refine (ENNReal.tendsto_ofReal h).inv.congr' (Eventually.of_forall fun n ↦ ?_)
  exact (ENNReal.ofReal_inv_of_pos (lt_max_of_lt_left (by positivity))).symm

theorem interior_of_clipped {μ : ProbabilityMeasure BitProb} (hC : 0 ≤ C)
    (hm : ∀ n, mean μ (clipped n) ≤ C) : InteriorBound μ C := by
  let g := fun x ↦ (ENNReal.ofReal (gap x))⁻¹
  have hg : Measurable g := gap_continuous.measurable.ennreal_ofReal.inv
  obtain ⟨hi, hf, hb⟩ := cost_bound hC hg clipped_continuous
    (fun n x ↦ (clipped_pos n x).le) hm clipped_limit
  have he : (fun x ↦ (g x).toReal) = fun x : BitProb ↦ G x := by
    funext x
    unfold g
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (gap_nonneg x)]
    rfl
  rw [he] at hf hb
  refine ⟨?_, hf, hb⟩
  filter_upwards [hi] with x hx
  have hp : 0 < gap x := lt_of_not_ge fun h ↦ hx.ne (ENNReal.inv_eq_top.mpr
    (ENNReal.ofReal_eq_zero.mpr h))
  exact ⟨(lt_min_iff.mp hp).1, sub_pos.mp (lt_min_iff.mp hp).2⟩

theorem clipped_le {x : BitProb} (hx : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    clipped n x ≤ G x := by
  rw [clipped, G, ← one_div, ← one_div (min _ _)]
  exact one_div_le_one_div_of_le (lt_min hx.1 (sub_pos.mpr hx.2)) (le_max_right _ _)

theorem envelope_limit {I : Type} {l : Filter I} [l.NeBot] {Y : I → Signal}
    {μ : ProbabilityMeasure Observation} (h : Tendsto (fun i ↦ experiment (Y i)) l (𝓝 μ))
    (hC : 0 ≤ C) (hb : ∀ i, (Y i).envelope ≤ C) : InteriorBound (firstLaw μ) C := by
  refine interior_of_clipped hC fun n ↦ ?_
  refine le_of_tendsto' (mean_tendsto (first_limit h) (clipped_continuous n)) fun i ↦ ?_
  rw [first_experiment, mean_pack]
  exact le_trans (E_mono fun x _ ↦
    clipped_le (x := (observe (Y i) x).1) ((Y i).interior x) n) (hb i)

end

end

end Papers.arxiv_2611_05981.Weak
