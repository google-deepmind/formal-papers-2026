module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Conformal.Montel.Precompact
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Holomorphic Function Space Infrastructure for Reinforced Small Subgraph Conditioning

This module formalizes Section 3 (Definition 3.1 and Lemmas 3.3, 3.4, and 3.5) of:
Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*,
arXiv:2610.40510v2 (2026).

## Main declarations

* `Papers.arxiv_2610_40510.HoloSpace`: the space `H(D)` of holomorphic functions on an open
  domain `D ⊆ ℂ` with the topology of locally uniform convergence
  (`TauCeti.holomorphicFunctions`).
* `Papers.arxiv_2610_40510.compactSupNorm` and `Papers.arxiv_2610_40510.compactInfNorm`: compact
  supremum and infimum seminorms on `ℂ → ℂ`, together with continuity and openness lemmas on
  `HoloSpace D`.
* `Papers.arxiv_2610_40510.holomorphic_mean_value_l2_bound` (Lemma 3.3, Eq. 11): area mean-value
  `L²` bound on compact subsets `K ⊆ interior L ⊆ L ⊆ D`.
* `Papers.arxiv_2610_40510.cycleProductPartial` and
  `Papers.arxiv_2610_40510.cycle_product_well_defined_and_nonvanishing` (Lemma 3.4): almost sure
  convergence in `H(D)` and nonvanishing on `{Z 1 = 0 ∧ Z 2 = 0}` of the random cycle product `W`.
* `Papers.arxiv_2610_40510.holomorphic_tightness` (Lemma 3.5): tightness in `H(D)` from locally
  uniform second-moment bounds via Lemma 3.3, Tonelli, Markov, and Montel's theorem.
-/

public section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.HolomorphicFunctions
  (differentiableOn_extend extend extend_apply extend_apply_of_not_mem)
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_40510

/-! ### Section 1: `HoloSpace D`, compact seminorms, measurability, exhaustion, and Montel -/

/-- The space `H(D)` of holomorphic functions on an open set `D ⊆ ℂ`, equipped with the
compact-open topology of locally uniform convergence (`TauCeti.holomorphicFunctions D`). -/
abbrev HoloSpace (D : Opens ℂ) := TauCeti.holomorphicFunctions D

/-- The supremum seminorm `‖f‖_K = sup_{z ∈ K} ‖f z‖` on a subset `K ⊆ ℂ`. -/
@[expose] noncomputable def compactSupNorm (K : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' K)

/-- The infimum modulus `inf_{z ∈ K} ‖f z‖` on a subset `K ⊆ ℂ`. -/
@[expose] noncomputable def compactInfNorm (K : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  sInf ((fun z => ‖f z‖) '' K)

theorem compactSupNorm_nonneg (K : Set ℂ) (f : ℂ → ℂ) : 0 ≤ compactSupNorm K f :=
  Real.sSup_nonneg fun _ ⟨_, _, hz⟩ => hz ▸ norm_nonneg _

theorem norm_le_compactSupNorm {K : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K)
    (hf : ContinuousOn f K) {z : ℂ} (hz : z ∈ K) : ‖f z‖ ≤ compactSupNorm K f :=
  le_csSup (hK.image_of_continuousOn hf.norm).bddAbove ⟨z, hz, rfl⟩

theorem compactSupNorm_le_iff {K : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K)
    (hf : ContinuousOn f K) {C : ℝ} (hC : 0 ≤ C) :
    compactSupNorm K f ≤ C ↔ ∀ z ∈ K, ‖f z‖ ≤ C :=
  ⟨fun h _ hz => (norm_le_compactSupNorm hK hf hz).trans h,
    fun h => Real.sSup_le (fun _ ⟨z, hz, heq⟩ => heq ▸ h z hz) hC⟩

theorem compactSupNorm_mono {K₁ K₂ : Set ℂ} {f : ℂ → ℂ} (hK₁₂ : K₁ ⊆ K₂)
    (hK₂ : IsCompact K₂) (hf : ContinuousOn f K₂) :
    compactSupNorm K₁ f ≤ compactSupNorm K₂ f :=
  Real.sSup_le (fun _ ⟨_, hz, heq⟩ => heq ▸ norm_le_compactSupNorm hK₂ hf (hK₁₂ hz))
    (compactSupNorm_nonneg K₂ f)

theorem abs_compactSupNorm_sub_le {K : Set ℂ} {f g : ℂ → ℂ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    |compactSupNorm K f - compactSupNorm K g| ≤ compactSupNorm K (f - g) := by
  have hle : ∀ u v : ℂ → ℂ, ContinuousOn u K → ContinuousOn v K →
      compactSupNorm K u ≤ compactSupNorm K v + compactSupNorm K (u - v) := fun u v hu hv => by
    rw [compactSupNorm_le_iff hK hu (add_nonneg (compactSupNorm_nonneg K v)
      (compactSupNorm_nonneg K (u - v)))]
    intro z hz
    have htri : ‖u z‖ ≤ ‖v z‖ + ‖u z - v z‖ := by
      simpa [add_sub_cancel] using norm_add_le (v z) (u z - v z)
    have hsub : ‖u z - v z‖ ≤ compactSupNorm K (u - v) :=
      norm_le_compactSupNorm hK (hu.sub hv) hz
    linarith [norm_le_compactSupNorm hK hv hz]
  have h1 := hle f g hf hg; have h2 := hle g f hg hf
  have hsym : compactSupNorm K (g - f) = compactSupNorm K (f - g) := by
    simp only [compactSupNorm, Pi.sub_apply, norm_sub_rev]
  rw [hsym] at h2; exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem compactInfNorm_le_norm {K : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ K) :
    compactInfNorm K f ≤ ‖f z‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, heq⟩ => heq ▸ norm_nonneg _⟩ ⟨z, hz, rfl⟩

theorem compactInfNorm_pos_iff {K : Set ℂ} {f : ℂ → ℂ} (hKne : K.Nonempty)
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    0 < compactInfNorm K f ↔ ∀ z ∈ K, f z ≠ 0 := by
  refine ⟨fun hpos z hz hfz => ?_, fun hnz => ?_⟩
  · have h0 : compactInfNorm K f ≤ 0 := by simpa [hfz] using compactInfNorm_le_norm (f := f) hz
    linarith
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hf.norm
    have hinf : compactInfNorm K f = ‖f z₀‖ := le_antisymm (compactInfNorm_le_norm hz₀)
      (le_csInf (hKne.image _) fun _ ⟨_, hz, heq⟩ => heq ▸ hmin hz)
    exact hinf ▸ norm_pos_iff.mpr (hnz z₀ hz₀)

theorem abs_compactInfNorm_sub_le {K : Set ℂ} {f g : ℂ → ℂ} (hKne : K.Nonempty)
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    |compactInfNorm K f - compactInfNorm K g| ≤ compactSupNorm K (f - g) := by
  have hle : ∀ u v : ℂ → ℂ, ContinuousOn u K → ContinuousOn v K →
      compactInfNorm K v - compactSupNorm K (u - v) ≤ compactInfNorm K u := fun u v hu hv =>
    le_csInf (hKne.image _) fun _ ⟨z, hz, heq⟩ => by
      rw [← heq]; dsimp only
      have htri : ‖v z‖ ≤ ‖u z‖ + ‖u z - v z‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (u z) (u z - v z)
      have hsub : ‖u z - v z‖ ≤ compactSupNorm K (u - v) :=
        norm_le_compactSupNorm hK (hu.sub hv) hz
      linarith [compactInfNorm_le_norm (f := v) hz]
  have h1 := hle f g hf hg; have h2 := hle g f hg hf
  have hsym : compactSupNorm K (g - f) = compactSupNorm K (f - g) := by
    simp only [compactSupNorm, Pi.sub_apply, norm_sub_rev]
  rw [hsym] at h2; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Point evaluation on `HoloSpace D` is continuous for the compact-open topology. -/
theorem continuous_eval_holo (D : Opens ℂ) (z : D) :
    Continuous (fun f : HoloSpace D => f.val z) :=
  (continuous_eval_const z).comp continuous_subtype_val

/-- Ambient evaluation of `TauCeti.HolomorphicFunctions.extend` on `HoloSpace D` is continuous. -/
theorem continuous_extend_eval_holo (D : Opens ℂ) (z : ℂ) :
    Continuous (fun f : HoloSpace D => extend f z) := by
  by_cases hz : z ∈ (D : Set ℂ)
  · simpa [extend_apply _ ⟨z, hz⟩] using continuous_eval_holo D ⟨z, hz⟩
  · exact (funext fun f => extend_apply_of_not_mem f hz) ▸ continuous_const

private theorem eventually_compactSupNorm_sub_le {D : Opens ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ (D : Set ℂ)) (f₀ : HoloSpace D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (f : HoloSpace D) in 𝓝 f₀,
      compactSupNorm K (extend f - extend f₀) ≤ ε / 2 := by
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  have hK' : IsCompact ((Subtype.val : D → ℂ) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKD)
  have hmem : ∀ᶠ g in 𝓝 f₀.val, ∀ z ∈ (Subtype.val : D → ℂ) ⁻¹' K,
      dist (f₀.val z) (g z) < ε / 2 :=
    (Metric.tendstoUniformlyOn_iff.mp
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp tendsto_id _ hK'))
      (ε / 2) (half_pos hε)
  refine (continuous_subtype_val.continuousAt.eventually hmem).mono fun f hf => ?_
  rw [compactSupNorm_le_iff hK (((differentiableOn_extend f).continuousOn.mono hKD).sub
    ((differentiableOn_extend f₀).continuousOn.mono hKD)) (half_pos hε).le]
  intro z hz
  have hdist : dist (f.val ⟨z, hKD hz⟩) (f₀.val ⟨z, hKD hz⟩) < ε / 2 := by
    simpa [dist_comm] using hf ⟨z, hKD hz⟩ hz
  rw [dist_eq_norm] at hdist
  simpa [extend_apply _ ⟨z, hKD hz⟩] using hdist.le

/-- For a compact subset `K ⊆ D`, the supremum seminorm on `K` is continuous on `HoloSpace D`. -/
theorem continuous_compactSupNorm {D : Opens ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ (D : Set ℂ)) :
    Continuous (fun f : HoloSpace D => compactSupNorm K (extend f)) :=
  continuous_iff_continuousAt.mpr fun f₀ => Metric.tendsto_nhds.mpr fun _ hε =>
    (eventually_compactSupNorm_sub_le hK hKD f₀ hε).mono fun f hdiff => lt_of_le_of_lt
      ((Real.dist_eq _ _).symm ▸ (abs_compactSupNorm_sub_le hK
        ((differentiableOn_extend f).continuousOn.mono hKD)
        ((differentiableOn_extend f₀).continuousOn.mono hKD)).trans hdiff) (half_lt_self hε)

/-- For a nonempty compact subset `K ⊆ D`, `f ↦ inf_{z ∈ K} ‖f z‖` is continuous on
`HoloSpace D`. -/
theorem continuous_compactInfNorm {D : Opens ℂ} {K : Set ℂ} (hKne : K.Nonempty)
    (hK : IsCompact K) (hKD : K ⊆ (D : Set ℂ)) :
    Continuous (fun f : HoloSpace D => compactInfNorm K (extend f)) :=
  continuous_iff_continuousAt.mpr fun f₀ => Metric.tendsto_nhds.mpr fun _ hε =>
    (eventually_compactSupNorm_sub_le hK hKD f₀ hε).mono fun f hdiff => lt_of_le_of_lt
      ((Real.dist_eq _ _).symm ▸ (abs_compactInfNorm_sub_le hKne hK
        ((differentiableOn_extend f).continuousOn.mono hKD)
        ((differentiableOn_extend f₀).continuousOn.mono hKD)).trans hdiff) (half_lt_self hε)

/-- The set of holomorphic functions on `D` that do not vanish on a compact `K ⊆ D` is open in
`HoloSpace D`. -/
theorem isOpen_nonvanishing_on_compact {D : Opens ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ (D : Set ℂ)) :
    IsOpen {f : HoloSpace D | ∀ z ∈ K, extend f z ≠ 0} := by
  by_cases hKne : K.Nonempty
  · have heq : {f : HoloSpace D | ∀ z ∈ K, extend f z ≠ 0} =
        (fun f : HoloSpace D => compactInfNorm K (extend f)) ⁻¹' Set.Ioi 0 := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
      exact (compactInfNorm_pos_iff hKne hK
        ((differentiableOn_extend f).continuousOn.mono hKD)).symm
    exact heq ▸ isOpen_Ioi.preimage (continuous_compactInfNorm hKne hK hKD)
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]; simp

/-- A map into `HoloSpace D` is measurable iff its pointwise evaluations on `D` are measurable. -/
theorem measurable_holoSpace_iff_eval {Ω : Type*} [MeasurableSpace Ω] {D : Opens ℂ}
    {F : Ω → HoloSpace D} : Measurable F ↔ ∀ z : D, Measurable (fun ω => (F ω).val z) := by
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  exact ⟨fun hF z => (continuous_eval_holo D z).measurable.comp hF,
    fun h => (ContinuousMap.measurable_iff_eval.mpr h).subtype_mk⟩

/-- If `F : Ω → HoloSpace D` is measurable, then `(ω, z) ↦ extend (F ω) z` is jointly
measurable on `Ω × ℂ`. -/
theorem measurable_uncurry_extend_holo {Ω : Type*} [MeasurableSpace Ω] {D : Opens ℂ}
    {F : Ω → HoloSpace D} (hF : Measurable F) :
    Measurable (fun p : Ω × ℂ => extend (F p.1) p.2) := by
  classical
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  let s : Set (Ω × ℂ) := Set.univ ×ˢ (D : Set ℂ)
  have hs : MeasurableSet s := MeasurableSet.univ.prod D.isOpen.measurableSet
  let subFun : s → ℂ := fun q => (F q.val.1).val ⟨q.val.2, q.property.2⟩
  have hsub : Measurable subFun :=
    (continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)).measurable.comp
      ((hF.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
        (measurable_snd.comp measurable_subtype_coe).subtype_mk)
  have hpiece : Measurable (s.piecewise (Function.extend Subtype.val subFun (fun _ => 0)) 0) :=
    Measurable.piecewise hs
      ((MeasurableEmbedding.subtype_coe hs).measurable_extend hsub measurable_const)
      measurable_const
  have hfun : (fun p : Ω × ℂ => extend (F p.1) p.2) =
      s.piecewise (Function.extend Subtype.val subFun (fun _ => 0)) 0 := by
    funext p; by_cases hp : p.2 ∈ (D : Set ℂ)
    · have hps : p ∈ s := ⟨trivial, hp⟩
      rw [Set.piecewise_eq_of_mem _ _ _ hps, extend_apply (F p.1) ⟨p.2, hp⟩]
      exact (Subtype.val_injective.extend_apply subFun (fun _ => 0) ⟨p, hps⟩).symm
    · have hps : p ∉ s := fun h => hp h.2
      rw [Set.piecewise_eq_of_notMem _ _ _ hps, extend_apply_of_not_mem (F p.1) hp]; rfl
  rwa [hfun]

/-- Every open subset `D ⊆ ℂ` admits a compact exhaustion
`K 0 ⊆ interior (K 1) ⊆ K 1 ⊆ ⋯` covering every compact subset of `D`. -/
theorem exists_compact_exhaustion_opens (D : Opens ℂ) :
    ∃ K : ℕ → Set ℂ, (∀ j, IsCompact (K j)) ∧ (∀ j, K j ⊆ interior (K (j + 1))) ∧
      (∀ j, K j ⊆ (D : Set ℂ)) ∧
      (∀ L ⊆ (D : Set ℂ), IsCompact L → ∃ j, L ⊆ K j) ∧
      ⋃ j, K j = (D : Set ℂ) := by
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  let e : CompactExhaustion D := CompactExhaustion.choice D
  refine ⟨fun j => Subtype.val '' e j, fun j => (e.isCompact j).image continuous_subtype_val,
    fun j => (Set.image_mono (e.subset_interior_succ j)).trans
      (interior_maximal (Set.image_mono interior_subset)
        (D.isOpen.isOpenMap_subtype_val _ isOpen_interior)),
    fun j => by rintro _ ⟨z, -, rfl⟩; exact z.property, fun L hLD hL => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := e.exists_superset_of_isCompact
      (Topology.IsInducing.subtypeVal.isCompact_preimage' hL (by simpa using hLD))
    exact ⟨j, fun z hz => ⟨⟨z, hLD hz⟩, hj hz, rfl⟩⟩
  · ext z; simp only [Set.mem_iUnion, Set.mem_image, Subtype.exists]
    refine ⟨fun ⟨_, _, hz, _, h⟩ => h ▸ hz, fun hz => ?_⟩
    have hz_mem : (⟨z, hz⟩ : D) ∈ ⋃ j, e j := by rw [e.iUnion_eq]; trivial
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz_mem
    exact ⟨j, z, hz, hj, rfl⟩

/-- **Montel compactness in `HoloSpace D`.** A family of holomorphic functions uniformly bounded
on each stage of a compact exhaustion of `D` is compact in `HoloSpace D`. -/
theorem isCompact_of_compactSupNorm_le {D : Opens ℂ} {K : ℕ → Set ℂ}
    (hK_comp : ∀ j, IsCompact (K j)) (hK_sub : ∀ j, K j ⊆ (D : Set ℂ))
    (hK_cov : ∀ L ⊆ (D : Set ℂ), IsCompact L → ∃ j, L ⊆ K j) (R : ℕ → ℝ) :
    IsCompact {f : HoloSpace D | ∀ j, compactSupNorm (K j) (extend f) ≤ R j} := by
  let S : Set (HoloSpace D) := {f | ∀ j, compactSupNorm (K j) (extend f) ≤ R j}
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ j,
      (fun f : HoloSpace D => compactSupNorm (K j) (extend f)) ⁻¹' Set.Iic (R j) by
        ext f; simp [S]]
    exact isClosed_iInter fun j =>
      isClosed_Iic.preimage (continuous_compactSupNorm (hK_comp j) (hK_sub j))
  have hb : TauCeti.IsLocallyBoundedOn (fun f : S => extend f.val) (D : Set ℂ) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro L hLD hL; obtain ⟨j, hj⟩ := hK_cov L hLD hL
    exact ⟨R j, fun f z hz => (norm_le_compactSupNorm (hK_comp j)
      ((differentiableOn_extend f.val).continuousOn.mono (hK_sub j))
      (hj hz)).trans (f.property j)⟩
  have hcomp_cl := TauCeti.isCompact_closure_range_of_isLocallyBoundedOn D.isOpen
    (fun f : S => differentiableOn_extend f.val) hb
    (f := fun f : S => (f.val : C(D, ℂ)))
    (fun f => by funext z; exact (extend_apply f.val z).symm)
  have hclosed_img : IsClosed (Subtype.val '' S : Set C(D, ℂ)) :=
    (TauCeti.isClosed_holomorphicFunctions D).isClosedEmbedding_subtypeVal.isClosedMap _ hS_closed
  rw [show Set.range (fun f : S => (f.val : C(D, ℂ))) = Subtype.val '' S by ext g; simp,
    hclosed_img.closure_eq] at hcomp_cl
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp_cl

/-! ### Section 2: Lemma 3.3 — Area Mean-Value `L²` Bound -/

private theorem holomorphic_area_mean_value {D : Set ℂ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h D) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z r ⊆ D) :
    ∫ w in Metric.ball z r, h w ∂volume = (Real.pi * r ^ 2) • h z := by
  have htrans : ∫ w in Metric.ball z r, h w ∂volume =
      ∫ u in Metric.ball (0 : ℂ) r, h (z + u) ∂volume := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (fun u => (Metric.ball z r).indicator h u) z,
      ← integral_indicator measurableSet_ball]
    congr 1; funext u
    by_cases hu : u ∈ Metric.ball (0 : ℂ) r
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (by simpa [dist_eq_norm] using hu)]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (by simpa [dist_eq_norm] using hu)]
  rw [htrans, ← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  let B : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi
  let P : ℝ × ℝ → ℂ := Complex.polarCoord.symm
  have htarget_eq : (∫ p in Complex.polarCoord.target,
      p.1 • (Metric.ball (0 : ℂ) r).indicator (fun u => h (z + u)) (P p)) =
      ∫ p in B, p.1 • h (z + P p) := by
    rw [← integral_indicator Complex.polarCoord.open_target.measurableSet,
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; funext p
    by_cases hp : p ∈ Complex.polarCoord.target
    · have hp1 : 0 < p.1 := hp.1
      by_cases hpr : p.1 < r
      · have hB : p ∈ B := ⟨⟨hp1, hpr⟩, hp.2⟩
        have hb : P p ∈ Metric.ball (0 : ℂ) r := by
          simpa [P, Metric.mem_ball, dist_zero_right, abs_of_pos hp1] using hpr
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hB, Set.indicator_of_mem hb]
      · have hB : p ∉ B := fun h => hpr h.1.2
        have hb : P p ∉ Metric.ball (0 : ℂ) r := by
          simpa [P, Metric.mem_ball, dist_zero_right, abs_of_pos hp1] using hpr
        rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hB, Set.indicator_of_notMem hb,
          smul_zero]
    · have hB : p ∉ B := fun h => hp ⟨h.1.1, h.2⟩
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hB]
  change ∫ p in Complex.polarCoord.target,
    p.1 • (Metric.ball (0 : ℂ) r).indicator (fun u => h (z + u)) (P p) = _
  rw [htarget_eq]
  have hcont_polar : ContinuousOn (fun p : ℝ × ℝ => p.1 • h (z + P p))
      (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hcont_map : Continuous (fun p : ℝ × ℝ => z + P p) := by
      refine continuous_const.add ?_
      rw [show P = fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) from
        funext Complex.polarCoord_symm_apply]; fun_prop
    refine continuous_fst.continuousOn.smul
      ((hh.continuousOn.mono hball).comp hcont_map.continuousOn fun p hp => ?_)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
      abs_of_nonneg hp.1.1]; exact hp.1.2
  have hint_prod : IntegrableOn (fun p => p.1 • h (z + P p)) B (volume.prod volume) :=
    (hcont_polar.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod _ hint_prod]
  have hinner : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ • h (z + P (ρ, θ)) ∂volume =
        (2 * Real.pi * ρ) • h z := by
    intro ρ hρ; rw [integral_smul]
    have hball_ρ : Metric.closedBall z |ρ| ⊆ D :=
      (abs_of_pos hρ.1).symm ▸ (Metric.closedBall_subset_closedBall hρ.2.le).trans hball
    have hca : Real.circleAverage h z ρ = h z :=
      DiffContOnCl.circleAverage ⟨hh.mono (Metric.ball_subset_closedBall.trans hball_ρ),
        (hh.continuousOn.mono hball_ρ).mono Metric.closure_ball_subset_closedBall⟩
    have hper : Function.Periodic (fun θ => h (circleMap z ρ θ)) (2 * Real.pi) := fun θ => by
      dsimp only; congr 1; simp only [circleMap]; congr 2; push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hshift : ∫ θ in (-Real.pi)..Real.pi, h (circleMap z ρ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z ρ θ) := by
      simpa [show (-Real.pi) + 2 * Real.pi = Real.pi by ring, zero_add] using
        hper.intervalIntegral_add_eq (-Real.pi) 0
    have hioo : ∫ θ in Set.Ioo (-Real.pi) Real.pi, h (z + P (ρ, θ)) ∂volume =
        ∫ θ in (-Real.pi)..Real.pi, h (circleMap z ρ θ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun θ _ => by
        simp [P, Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
    have hcirc : ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z ρ θ) =
        (2 * Real.pi) • h z := by
      rw [Real.circleAverage_def] at hca
      rw [← hca, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
    rw [hioo, hshift, hcirc, smul_smul]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_smul_const]
  congr 1; rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- **Lemma 3.3 (Area mean-value `L²` inequality, Eq. 11).** For compact sets `K ⊆ interior L`
and `L ⊆ D` with `D` open in `ℂ`, there exists `C > 0` such that every holomorphic function `h`
on `D` satisfies `‖h z‖ ^ 2 ≤ C * ∫ w in L, ‖h w‖ ^ 2 ∂volume` for all `z ∈ K`. -/
theorem holomorphic_mean_value_l2_bound {D K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hLD : L ⊆ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h D →
      ∀ z ∈ K, ‖h z‖ ^ 2 ≤ C * ∫ w in L, ‖h w‖ ^ 2 ∂volume := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hKL
  let r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ
  have hball_sub : ∀ z ∈ K, Metric.closedBall z r ⊆ interior L := fun z hz w hw =>
    hthick (Metric.mem_thickening_iff.mpr ⟨z, hz, lt_of_le_of_lt hw (half_lt_self hδ)⟩)
  let V : ℝ := Real.pi * r ^ 2; have hV_pos : 0 < V := mul_pos Real.pi_pos (sq_pos_of_pos hr)
  refine ⟨V⁻¹, inv_pos.mpr hV_pos, fun h hh z hz => ?_⟩
  have harea := holomorphic_area_mean_value hh hr
    ((hball_sub z hz).trans (interior_subset.trans hLD))
  have hmv : ‖h z‖ ≤ V⁻¹ * ∫ w in Metric.ball z r, ‖h w‖ ∂volume := by
    calc ‖h z‖ = V⁻¹ * ‖V • h z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hV_pos, ← mul_assoc,
            inv_mul_cancel₀ hV_pos.ne', one_mul]
      _ = V⁻¹ * ‖∫ w in Metric.ball z r, h w ∂volume‖ := by rw [harea]
      _ ≤ V⁻¹ * ∫ w in Metric.ball z r, ‖h w‖ ∂volume :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hV_pos.le)
  have hcont_L : ContinuousOn (fun w => ‖h w‖) L := (hh.continuousOn.mono hLD).norm
  have hball_L : Metric.ball z r ⊆ L :=
    Metric.ball_subset_closedBall.trans ((hball_sub z hz).trans interior_subset)
  have hint_norm : IntegrableOn (fun w => ‖h w‖) (Metric.ball z r) volume :=
    ((hcont_L.mono ((hball_sub z hz).trans interior_subset)).integrableOn_compact
      (isCompact_closedBall z r)).mono_set Metric.ball_subset_closedBall
  have hint_sq_L : IntegrableOn (fun w => ‖h w‖ ^ 2) L volume :=
    (hcont_L.pow 2).integrableOn_compact hL
  have hVz : volume.real (Metric.ball z r) = V := by
    have h1 := holomorphic_area_mean_value (D := Set.univ) (h := fun _ => (1 : ℂ))
      (differentiableOn_const 1) (z := z) hr (Set.subset_univ _)
    rw [setIntegral_const] at h1
    simpa [V, ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h1
  have hcs : (∫ w in Metric.ball z r, ‖h w‖ ∂volume) ^ 2 ≤
      V * ∫ w in Metric.ball z r, ‖h w‖ ^ 2 ∂volume := by
    let c : ℝ := V⁻¹ * ∫ w in Metric.ball z r, ‖h w‖ ∂volume
    have hnonneg : 0 ≤ ∫ w in Metric.ball z r, (‖h w‖ - c) ^ 2 ∂volume :=
      setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
    have hexpand : ∫ w in Metric.ball z r, (‖h w‖ - c) ^ 2 ∂volume =
        (∫ w in Metric.ball z r, ‖h w‖ ^ 2 ∂volume) -
          2 * c * (∫ w in Metric.ball z r, ‖h w‖ ∂volume) + c ^ 2 * V := by
      have h1 : (fun w => (‖h w‖ - c) ^ 2) =
          fun w => (‖h w‖ ^ 2 - 2 * c * ‖h w‖) + c ^ 2 := funext fun w => by ring
      have h2 := integral_add ((hint_sq_L.mono_set hball_L).sub (hint_norm.const_mul (2 * c)))
        (integrableOn_const (C := c ^ 2) (hs := measure_ball_lt_top.ne))
      have h3 := integral_sub (hint_sq_L.mono_set hball_L) (hint_norm.const_mul (2 * c))
      dsimp only [Pi.sub_apply] at h2
      rw [h1, h2, h3, integral_const_mul, setIntegral_const, smul_eq_mul, hVz, mul_comm V (c ^ 2)]
    have hcV : c * V = ∫ w in Metric.ball z r, ‖h w‖ ∂volume := by
      simp only [c]; field_simp [hV_pos.ne']
    have hkey : c ^ 2 * V ≤ ∫ w in Metric.ball z r, ‖h w‖ ^ 2 ∂volume := by
      rw [hexpand, ← hcV] at hnonneg; linarith
    rw [show (∫ w in ball z r, ‖h w‖ ∂volume) ^ 2 = V * (c ^ 2 * V) by rw [← hcV]; ring]
    exact mul_le_mul_of_nonneg_left hkey hV_pos.le
  have hmono := setIntegral_mono_set hint_sq_L (ae_of_all _ fun _ => sq_nonneg _)
    (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hball_L, measure_empty]))
  calc ‖h z‖ ^ 2 ≤ (V⁻¹) ^ 2 * (∫ w in Metric.ball z r, ‖h w‖ ∂volume) ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hmv 2
    _ ≤ (V⁻¹) ^ 2 * (V * ∫ w in Metric.ball z r, ‖h w‖ ^ 2 ∂volume) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = V⁻¹ * ∫ w in Metric.ball z r, ‖h w‖ ^ 2 ∂volume := by field_simp [hV_pos.ne']
    _ ≤ V⁻¹ * ∫ w in L, ‖h w‖ ^ 2 ∂volume :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hV_pos.le)

/-- Supremum-norm form of Lemma 3.3 (`holomorphic_mean_value_l2_bound`). -/
theorem holomorphic_mean_value_l2_compactSupNorm_bound {D K L : Set ℂ} (hK : IsCompact K)
    (hL : IsCompact L) (hKL : K ⊆ interior L) (hLD : L ⊆ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h D →
      (compactSupNorm K h) ^ 2 ≤ C * ∫ w in L, ‖h w‖ ^ 2 ∂volume := by
  obtain ⟨C, hC, hbound⟩ := holomorphic_mean_value_l2_bound hK hL hKL hLD
  refine ⟨C, hC, fun h hh => ?_⟩
  have hRHS_nn : 0 ≤ C * ∫ w in L, ‖h w‖ ^ 2 ∂volume :=
    mul_nonneg hC.le (setIntegral_nonneg hL.measurableSet fun _ _ => sq_nonneg _)
  have hsup : compactSupNorm K h ≤ Real.sqrt (C * ∫ w in L, ‖h w‖ ^ 2 ∂volume) :=
    (compactSupNorm_le_iff hK (hh.continuousOn.mono ((hKL.trans interior_subset).trans hLD))
      (Real.sqrt_nonneg _)).mpr fun z hz => Real.le_sqrt_of_sq_le (hbound h hh z hz)
  exact (pow_le_pow_left₀ (compactSupNorm_nonneg K h) hsup 2).trans_eq (Real.sq_sqrt hRHS_nn)

/-! ### Section 3: Lemma 3.4 — Well-Definedness and Nonvanishing of Cycle Product `W` -/

/-- The `N`-th partial product
`W_N(ω, z) = ∏_{ℓ=1}^N (1 + δ_ℓ(z))^{Z_ℓ(ω)} exp(-λ_ℓ δ_ℓ(z))` in `HoloSpace D`. -/
@[expose] noncomputable def cycleProductPartial {Ω : Type*} (D : Opens ℂ) (lam : ℕ → ℝ)
    (δ : ℕ → ℂ → ℂ) (hδ : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δ ℓ) D)
    (Z : ℕ → Ω → ℕ) (N : ℕ) (ω : Ω) : HoloSpace D :=
  TauCeti.HolomorphicFunctions.of D
    (fun z => ∏ k ∈ Finset.range N,
      (1 + δ (k + 1) z) ^ (Z (k + 1) ω) * Complex.exp (-(lam (k + 1) : ℂ) * δ (k + 1) z))
    (by
      induction N with
      | zero => simp
      | succ n ih =>
        have hd := hδ (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
        exact (ih.mul ((((differentiableOn_const 1).add hd).pow (Z (n + 1) ω)).mul
          (((differentiableOn_const (-(lam (n + 1) : ℂ))).mul hd).cexp))).congr
          fun z _ => Finset.prod_range_succ _ n)

@[simp]
theorem cycleProductPartial_apply {Ω : Type*} (D : Opens ℂ) (lam : ℕ → ℝ)
    (δ : ℕ → ℂ → ℂ) (hδ : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δ ℓ) D)
    (Z : ℕ → Ω → ℕ) (N : ℕ) (ω : Ω) (z : D) :
    (cycleProductPartial D lam δ hδ Z N ω).val z =
      ∏ k ∈ Finset.range N,
        (1 + δ (k + 1) z) ^ (Z (k + 1) ω) * Complex.exp (-(lam (k + 1) : ℂ) * δ (k + 1) z) :=
  TauCeti.HolomorphicFunctions.of_apply _ _ z

theorem extend_cycleProductPartial {Ω : Type*} (D : Opens ℂ) (lam : ℕ → ℝ)
    (δ : ℕ → ℂ → ℂ) (hδ : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δ ℓ) D)
    (Z : ℕ → Ω → ℕ) (N : ℕ) (ω : Ω) {z : ℂ} (hz : z ∈ (D : Set ℂ)) :
    extend (cycleProductPartial D lam δ hδ Z N ω) z =
      ∏ k ∈ Finset.range N,
        (1 + δ (k + 1) z) ^ (Z (k + 1) ω) * Complex.exp (-(lam (k + 1) : ℂ) * δ (k + 1) z) :=
  (extend_apply _ ⟨z, hz⟩).trans (cycleProductPartial_apply D lam δ hδ Z N ω ⟨z, hz⟩)

/-- Each partial product `W_N : Ω → HoloSpace D` is measurable when `Z_ℓ` are measurable. -/
theorem measurable_cycleProductPartial {Ω : Type*} [MeasurableSpace Ω] (D : Opens ℂ)
    (lam : ℕ → ℝ) (δ : ℕ → ℂ → ℂ) (hδ : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δ ℓ) D)
    (Z : ℕ → Ω → ℕ) (hZ : ∀ ℓ ≥ 1, Measurable (Z ℓ)) (N : ℕ) :
    Measurable (cycleProductPartial D lam δ hδ Z N) :=
  measurable_holoSpace_iff_eval.mpr fun z => by
    simp only [cycleProductPartial_apply]
    exact Finset.measurable_prod (Finset.range N) fun k _ =>
      ((measurable_of_countable (fun n : ℕ => (1 + δ (k + 1) z) ^ n)).comp
        (hZ (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))).mul measurable_const

private theorem tendstoUniformlyOn_exp_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hg : ContinuousOn g K)
    (hfg : TendstoUniformlyOn f g atTop K) :
    TendstoUniformlyOn (fun N z => Complex.exp (f N z)) (fun z => Complex.exp (g z)) atTop K := by
  let M := compactSupNorm K g
  have hunif := (isCompact_closedBall (0 : ℂ) (M + 1)).uniformContinuousOn_of_continuous
    Complex.continuous_exp.continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at hfg ⊢
  intro ε hε; obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  filter_upwards [hfg (min δ 1) (lt_min hδ one_pos)] with N hN z hz
  have hMz : ‖g z‖ ≤ M := norm_le_compactSupNorm hK hg hz
  have h1 : ‖f N z - g z‖ < 1 := by
    simpa [dist_eq_norm, norm_sub_rev] using lt_of_lt_of_le (hN z hz) (min_le_right _ _)
  have htri : ‖f N z‖ ≤ ‖g z‖ + ‖f N z - g z‖ := by
    simpa [add_sub_cancel] using norm_add_le (g z) (f N z - g z)
  exact hδ_unif (g z) (by rw [Metric.mem_closedBall, dist_zero_right]; linarith) (f N z)
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
    (lt_of_lt_of_le (hN z hz) (min_le_left _ _))

private theorem tendstoUniformlyOn_mul_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    {f₁ f₂ : ℕ → ℂ → ℂ} {g₁ g₂ : ℂ → ℂ} (hg₁ : ContinuousOn g₁ K)
    (hg₂ : ContinuousOn g₂ K) (h₁ : TendstoUniformlyOn f₁ g₁ atTop K)
    (h₂ : TendstoUniformlyOn f₂ g₂ atTop K) :
    TendstoUniformlyOn (fun N z => f₁ N z * f₂ N z) (fun z => g₁ z * g₂ z) atTop K := by
  let M : ℝ := max (compactSupNorm K g₁) (compactSupNorm K g₂) + 1
  have hM_pos : 0 < M :=
    lt_of_le_of_lt (le_max_of_le_left (compactSupNorm_nonneg K g₁)) (by linarith)
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢
  intro ε hε; let η : ℝ := min 1 (ε / (2 * (M + 1)))
  have hη : 0 < η := lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [h₁ η hη, h₂ η hη] with N hN₁ hN₂ z hz
  have h1 : ‖g₁ z - f₁ N z‖ < η := by simpa [dist_eq_norm] using hN₁ z hz
  have h2 : ‖g₂ z - f₂ N z‖ < η := by simpa [dist_eq_norm] using hN₂ z hz
  have hg1_le : ‖g₁ z‖ ≤ M :=
    (norm_le_compactSupNorm hK hg₁ hz).trans ((le_max_left _ _).trans (by linarith))
  have hg2_le : ‖g₂ z‖ ≤ M :=
    (norm_le_compactSupNorm hK hg₂ hz).trans ((le_max_right _ _).trans (by linarith))
  have hf1_le : ‖f₁ N z‖ ≤ M + 1 := by
    have hη1 : η ≤ 1 := min_le_left _ _
    have htri : ‖f₁ N z‖ ≤ ‖g₁ z‖ + ‖g₁ z - f₁ N z‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (g₁ z) (g₁ z - f₁ N z)
    linarith
  rw [dist_eq_norm]
  have hsplit : ‖g₁ z * g₂ z - f₁ N z * f₂ N z‖ ≤
      ‖g₁ z - f₁ N z‖ * ‖g₂ z‖ + ‖f₁ N z‖ * ‖g₂ z - f₂ N z‖ := by
    calc ‖g₁ z * g₂ z - f₁ N z * f₂ N z‖
        = ‖(g₁ z - f₁ N z) * g₂ z + f₁ N z * (g₂ z - f₂ N z)‖ := by ring_nf
      _ ≤ _ := by simpa [norm_mul] using
          norm_add_le ((g₁ z - f₁ N z) * g₂ z) (f₁ N z * (g₂ z - f₂ N z))
  have hle : 2 * (M + 1) * η ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith])
  nlinarith [norm_nonneg (g₁ z - f₁ N z), norm_nonneg (g₂ z),
    norm_nonneg (f₁ N z), norm_nonneg (g₂ z - f₂ N z)]

private theorem poisson_measureReal_ne_zero_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hX : HasLaw X (poissonMeasure (Real.toNNReal lam)) P) : P.real {ω | X ω ≠ 0} ≤ lam := by
  let r : ℝ≥0 := Real.toNNReal lam
  have hreal : P.real (X ⁻¹' ({0}ᶜ : Set ℕ)) =
      (poissonMeasure r).real ({0}ᶜ : Set ℕ) := by
    rw [Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton 0).compl,
      hX.map_eq]
  rw [show {ω | X ω ≠ 0} = X ⁻¹' ({0}ᶜ : Set ℕ) by ext ω; simp, hreal,
    probReal_compl_eq_one_sub (measurableSet_singleton 0),
    TauCeti.Probability.poissonMeasure_real_singleton_zero r, Real.coe_toNNReal lam hlam]
  linarith [Real.add_one_le_exp (-lam)]

private theorem poisson_moments_and_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hX : HasLaw X (poissonMeasure (Real.toNNReal lam)) P) :
    MemLp (fun ω => (X ω : ℝ)) 2 P ∧ (∫ ω, (X ω : ℝ) ∂P = lam) ∧
      (∫ ω, ((X ω : ℝ) - lam) ^ 2 ∂P = lam) := by
  let r : ℝ≥0 := Real.toNNReal lam; have hr : (r : ℝ) = lam := Real.coe_toNNReal lam hlam
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hX_real : HasLaw (fun ω => (X ω : ℝ))
      ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P :=
    ⟨hcast.comp_aemeasurable hX.aemeasurable, by
      change Measure.map ((Nat.cast : ℕ → ℝ) ∘ X) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable hX.aemeasurable, hX.map_eq]⟩
  have hmem_map : MemLp id (2 : ℝ≥0∞) (P.map (fun ω => (X ω : ℝ))) :=
    hX_real.map_eq.symm ▸ by simpa using TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
  refine ⟨(memLp_map_measure_iff hmem_map.aestronglyMeasurable hX_real.aemeasurable).mp hmem_map,
    hr ▸ TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hX_real,
    hr ▸ ProbabilityTheory.HasLaw.integral_sub_sq_map_cast_poissonMeasure hX_real⟩

/-- **Kolmogorov's `L²(L)` maximal inequality** for partial sums
`T_n(ω, z) = ∑_{k < n} φ_k(X_k(ω)) d_k(z)` of independent centered variables weighted by
continuous functions `d_k` on a compact set `L ⊆ ℂ`. -/
private theorem kolmogorov_l2_maximal_ineq_holo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Set ℂ} (hL : IsCompact L) (d : ℕ → ℂ → ℂ)
    (hd : ∀ k, ContinuousOn (d k) L) {X : ℕ → Ω → ℕ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P) (φ : ℕ → ℕ → ℝ)
    (hY_mem : ∀ k, MemLp (fun ω => φ k (X k ω)) 2 P)
    (hY_mean : ∀ k, ∫ ω, φ k (X k ω) ∂P = 0) (M : ℕ) (ε : ℝ) :
    ε ^ 2 * P.real {ω | ∃ n ≤ M, ε ^ 2 ≤
        ∫ z in L, ‖∑ k ∈ Finset.range n, (φ k (X k ω) : ℂ) * d k z‖ ^ 2 ∂volume} ≤
      ∑ k ∈ Finset.range M,
        (∫ ω, (φ k (X k ω)) ^ 2 ∂P) * ∫ z in L, ‖d k z‖ ^ 2 ∂volume := by
  let Y : ℕ → Ω → ℝ := fun k ω => φ k (X k ω)
  let c : ℕ → ℕ → ℝ := fun j k =>
    ∫ z in L, (d j z * (starRingEnd ℂ) (d k z)).re ∂volume
  let Q : Finset ℕ → Ω → ℝ := fun s ω =>
    ∑ j ∈ s, ∑ k ∈ s, (Y j ω * Y k ω) * c j k
  let g : ℕ → Ω → ℝ := fun n ω =>
    ∫ z in L, ‖∑ k ∈ Finset.range n, (Y k ω : ℂ) * d k z‖ ^ 2 ∂volume
  have hc_int : ∀ j k, IntegrableOn (fun z => (d j z * (starRingEnd ℂ) (d k z)).re) L volume :=
    fun j k => (Complex.continuous_re.comp_continuousOn
      ((hd j).mul (Complex.continuous_conj.comp_continuousOn (hd k)))).integrableOn_compact hL
  have hc_symm : ∀ j k, c k j = c j k := fun j k =>
    setIntegral_congr_fun hL.measurableSet fun z _ => by
      rw [← Complex.conj_re, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hquad : ∀ (s : Finset ℕ) (ω : Ω),
      ∫ z in L, ‖∑ k ∈ s, (Y k ω : ℂ) * d k z‖ ^ 2 ∂volume = Q s ω := by
    intro s ω
    have hpt : ∀ z, ‖∑ k ∈ s, (Y k ω : ℂ) * d k z‖ ^ 2 =
        ∑ j ∈ s, ∑ k ∈ s, (Y j ω * Y k ω) * (d j z * (starRingEnd ℂ) (d k z)).re := by
      intro z
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal,
        show (Y j ω : ℂ) * d j z * ((Y k ω : ℂ) * (starRingEnd ℂ) (d k z)) =
          ((Y j ω * Y k ω : ℝ) : ℂ) * (d j z * (starRingEnd ℂ) (d k z)) by push_cast; ring,
        Complex.re_ofReal_mul]
    simp only [hpt, Q]
    rw [integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (hc_int j k).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => (hc_int j k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hg_eq : ∀ n, g n = Q (Finset.range n) := fun n => funext (hquad (Finset.range n))
  have hY_meas : ∀ k, Measurable (Y k) :=
    fun k => (measurable_of_countable (φ k)).comp (hX_meas k)
  have hg_meas : ∀ n, Measurable (g n) := fun n => hg_eq n ▸
    Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
      ((hY_meas j).mul (hY_meas k)).mul measurable_const
  have hmul_int : ∀ j k, Integrable (fun ω => (Y j ω * Y k ω) * c j k) P := fun j k =>
    ((hY_mem j).integrable_mul (hY_mem k)).mul_const _
  have hg_int : ∀ n, Integrable (g n) P := fun n => hg_eq n ▸
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hmul_int j k
  have hcross_ge : ∀ n ≤ M, ∀ ω, g M ω ≥ g n ω +
      2 * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico n M, (Y j ω * Y k ω) * c j k := by
    intro n hnM ω
    have hdisj : Disjoint (Finset.range n) (Finset.Ico n M) := Finset.disjoint_left.mpr
      fun k hk1 hk2 => not_le_of_gt (Finset.mem_range.mp hk1) (Finset.mem_Ico.mp hk2).1
    have hunion : Finset.range M = Finset.range n ∪ Finset.Ico n M := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have htail_nn : 0 ≤ Q (Finset.Ico n M) ω := hquad (Finset.Ico n M) ω ▸
      setIntegral_nonneg hL.measurableSet fun _ _ => sq_nonneg _
    have hswap : ∑ j ∈ Finset.Ico n M, ∑ k ∈ Finset.range n, (Y j ω * Y k ω) * c j k =
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico n M, (Y j ω * Y k ω) * c j k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [mul_comm (Y k ω), hc_symm]
    rw [hg_eq M, hg_eq n]; dsimp only [Q] at htail_nn ⊢
    rw [hunion, Finset.sum_union hdisj]
    simp only [Finset.sum_union hdisj, Finset.sum_add_distrib, hswap]; linarith
  let A : ℕ → Set Ω := fun n => {ω | ε ^ 2 ≤ g n ω ∧ ∀ m < n, g m ω < ε ^ 2}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n => by
    have hEq : A n = {ω | ε ^ 2 ≤ g n ω} ∩
        ⋂ m ∈ {m : ℕ | m < n}, {ω | g m ω < ε ^ 2} := by ext ω; simp [A]
    exact hEq ▸ (measurableSet_le measurable_const (hg_meas n)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun m _ =>
        measurableSet_lt (hg_meas m) measurable_const)
  have hA_disj : Pairwise fun n₁ n₂ => Disjoint (A n₁) (A n₂) := fun n₁ n₂ hne =>
    Set.disjoint_left.mpr fun ω h1 h2 => by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge h1.1 (h2.2 n₁ hlt)
      · exact not_lt_of_ge h2.1 (h1.2 n₂ hgt)
  have hA_union : (⋃ n ∈ Finset.range (M + 1), A n) =
      {ω | ∃ n ≤ M, ε ^ 2 ≤ g n ω} := by
    classical
    ext ω; simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hnM, hgn, _⟩ => ⟨n, hnM, hgn⟩, fun ⟨n, hnM, hgn⟩ => ?_⟩
    have hex : ∃ m : ℕ, ε ^ 2 ≤ g m ω := ⟨n, hgn⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex hgn).trans hnM, Nat.find_spec hex,
      fun m hm => lt_of_not_ge (Nat.find_min hex hm)⟩
  have hcross_zero : ∀ n ≤ M, ∀ j ∈ Finset.range n, ∀ k ∈ Finset.Ico n M,
      ∫ ω in A n, Y j ω * Y k ω ∂P = 0 := by
    intro n _ j hj k hk
    have hdisj : Disjoint (Finset.range n) ({k} : Finset ℕ) :=
      Finset.disjoint_singleton_right.mpr (by simp [not_lt_of_ge (Finset.mem_Ico.mp hk).1])
    let evalG : ℕ → (Finset.range n → ℕ) → ℝ := fun m u =>
      ∑ j₁ ∈ Finset.range m, ∑ j₂ ∈ Finset.range m,
        (if h₁ : j₁ < n then φ j₁ (u ⟨j₁, Finset.mem_range.mpr h₁⟩) else 0) *
        (if h₂ : j₂ < n then φ j₂ (u ⟨j₂, Finset.mem_range.mpr h₂⟩) else 0) *
        c j₁ j₂
    let pastFn : (Finset.range n → ℕ) → ℝ := fun u =>
      if ε ^ 2 ≤ evalG n u ∧ ∀ m < n, evalG m u < ε ^ 2 then φ j (u ⟨j, hj⟩) else 0
    let futFn : (({k} : Finset ℕ) → ℕ) → ℝ :=
      fun v => φ k (v ⟨k, Finset.mem_singleton_self k⟩)
    have hind : IndepFun (fun ω => (A n).indicator (Y j) ω) (Y k) P := by
      have h1 : (fun ω => (A n).indicator (Y j) ω) =
          pastFn ∘ fun ω (i : Finset.range n) => X i ω := by
        funext ω
        have hev : ∀ m ≤ n, evalG m (fun i : Finset.range n => X i ω) = g m ω := by
          intro m hmn; rw [hg_eq m]
          refine Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun j₂ hj₂ => ?_
          simp [lt_of_lt_of_le (Finset.mem_range.mp hj₁) hmn,
            lt_of_lt_of_le (Finset.mem_range.mp hj₂) hmn, Y]
        simp only [Function.comp_apply, pastFn, Set.indicator, A, Set.mem_ofPred_eq]
        have hcond : (ε ^ 2 ≤ evalG n (fun i => X i ω) ∧
            ∀ m < n, evalG m (fun i => X i ω) < ε ^ 2) ↔
            (ε ^ 2 ≤ g n ω ∧ ∀ m < n, g m ω < ε ^ 2) := by
          rw [hev n le_rfl]
          exact and_congr_right fun _ => forall₂_congr fun m hm => by rw [hev m hm.le]
        simp [hcond, Y]
      rw [h1, show Y k = futFn ∘ fun ω (i : ({k} : Finset ℕ)) => X i ω from rfl]
      exact (hX_indep.indepFun_finset (Finset.range n) {k} hdisj hX_meas).comp
        (measurable_of_countable pastFn) (measurable_of_countable futFn)
    have hind_eq : ∫ ω in A n, Y j ω * Y k ω ∂P =
        ∫ ω, ((fun ω => (A n).indicator (Y j) ω) * Y k) ω ∂P := by
      rw [← integral_indicator (hA_meas n)]
      congr 1; funext ω; by_cases hω : ω ∈ A n <;> simp [hω]
    rw [hind_eq, hind.integral_mul_eq_mul_integral
      ((hY_meas j).indicator (hA_meas n)).aestronglyMeasurable (hY_meas k).aestronglyMeasurable,
      hY_mean k, mul_zero]
  have hpiece : ∀ n ∈ Finset.range (M + 1),
      ε ^ 2 * P.real (A n) ≤ ∫ ω in A n, g M ω ∂P := by
    intro n hn; have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1 : ε ^ 2 * P.real (A n) ≤ ∫ ω in A n, g n ω ∂P := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
        (hg_int n).integrableOn (hA_meas n) fun ω hω => hω.1
    have hint_cross : IntegrableOn (fun ω => 2 * ∑ j ∈ Finset.range n,
        ∑ k ∈ Finset.Ico n M, (Y j ω * Y k ω) * c j k) (A n) P :=
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        (hmul_int j k).integrableOn).const_mul 2
    have hzero : ∫ ω in A n, (2 * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico n M,
        (Y j ω * Y k ω) * c j k) ∂P = 0 := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => (hmul_int j k).integrableOn,
        Finset.sum_eq_zero fun j hj => by
          rw [integral_finsetSum _ fun k _ => (hmul_int j k).integrableOn]
          exact Finset.sum_eq_zero fun k hk => by
            rw [integral_mul_const, hcross_zero n hnM j hj k hk, zero_mul], mul_zero]
    have hle := setIntegral_mono_on ((hg_int n).integrableOn.add hint_cross)
      (hg_int M).integrableOn (hA_meas n) fun ω _ => hcross_ge n hnM ω
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (hg_int n).integrableOn hint_cross, hzero, add_zero] at hle
    exact h1.trans hle
  have htotal : ∫ ω, g M ω ∂P =
      ∑ k ∈ Finset.range M,
        (∫ ω, (Y k ω) ^ 2 ∂P) * ∫ z in L, ‖d k z‖ ^ 2 ∂volume := by
    rw [hg_eq M]; dsimp only [Q]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hmul_int j k]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum _ fun k _ => hmul_int j k, Finset.sum_eq_single j]
    · rw [integral_mul_const, show c j j = ∫ z in L, ‖d j z‖ ^ 2 ∂volume from
        setIntegral_congr_fun hL.measurableSet fun z _ => by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]; simp [sq]
    · intro k _ hkj
      have hind_jk : IndepFun (Y j) (Y k) P := (hX_indep.indepFun hkj.symm).comp
        (measurable_of_countable (φ j)) (measurable_of_countable (φ k))
      rw [integral_mul_const,
        show ∫ ω, Y j ω * Y k ω ∂P = ∫ ω, (Y j * Y k) ω ∂P from rfl,
        hind_jk.integral_mul_eq_mul_integral (hY_meas j).aestronglyMeasurable
          (hY_meas k).aestronglyMeasurable, hY_mean j, zero_mul, zero_mul]
    · exact fun hj' => absurd hj hj'
  rw [← hA_union, measureReal_biUnion_finset (fun _ _ _ _ h => hA_disj h) (fun i _ => hA_meas i),
    Finset.mul_sum]
  calc ∑ n ∈ Finset.range (M + 1), ε ^ 2 * P.real (A n)
      ≤ ∑ n ∈ Finset.range (M + 1), ∫ ω in A n, g M ω ∂P := Finset.sum_le_sum hpiece
    _ = ∫ ω in ⋃ n ∈ Finset.range (M + 1), A n, g M ω ∂P :=
        (integral_biUnion_finset _ (fun i _ => hA_meas i) (fun _ _ _ _ h => hA_disj h)
          (fun _ _ => (hg_int M).integrableOn)).symm
    _ ≤ ∫ ω, g M ω ∂P := setIntegral_le_integral (hg_int M)
        (ae_of_all _ fun ω => setIntegral_nonneg hL.measurableSet fun _ _ => sq_nonneg _)
    _ = _ := htotal

private theorem ae_tendstoUniformlyOn_cycleProductPartial_compact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (D : Opens ℂ) {K L : Set ℂ} (hK : IsCompact K)
    (hL : IsCompact L) (hKL : K ⊆ interior L) (hLD : L ⊆ (D : Set ℂ))
    (lam : ℕ → ℝ) (hlam : ∀ ℓ ≥ 1, 0 ≤ lam ℓ) (δ : ℕ → ℂ → ℂ)
    (hδ : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δ ℓ) D)
    (hB3 : Summable (fun ℓ => lam ℓ * (compactSupNorm L (δ ℓ)) ^ 2))
    (Z : ℕ → Ω → ℕ) (hZ_meas : ∀ ℓ ≥ 1, Measurable (Z ℓ))
    (hZ_indep : iIndepFun (fun k => Z (k + 1)) P)
    (hZ_law : ∀ ℓ ≥ 1, HasLaw (Z ℓ) (poissonMeasure (Real.toNNReal (lam ℓ))) P) :
    ∀ᵐ ω ∂P, ∃ g : ℂ → ℂ, ContinuousOn g K ∧
      TendstoUniformlyOn
        (fun N z => extend (cycleProductPartial D lam δ hδ Z N ω) z) g atTop K ∧
      ((∀ ℓ ≥ 3, ∀ z ∈ (D : Set ℂ), 1 + δ ℓ z ≠ 0) →
        Z 1 ω = 0 → Z 2 ω = 0 → ∀ z ∈ K, g z ≠ 0) := by
  classical
  let X : ℕ → Ω → ℕ := fun k => Z (k + 1); let a : ℕ → ℝ := fun k => lam (k + 1)
  let d : ℕ → ℂ → ℂ := fun k => δ (k + 1)
  let r : ℕ → ℝ := fun k => compactSupNorm L (d k); let J : Set ℕ := {k | (1 / 2 : ℝ) < r k}
  have ha0 : ∀ k, 0 ≤ a k := fun k => hlam (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hd_diff : ∀ k, DifferentiableOn ℂ (d k) D :=
    fun k => hδ (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hd_cont : ∀ k, ContinuousOn (d k) L := fun k => (hd_diff k).continuousOn.mono hLD
  have hX_meas : ∀ k, Measurable (X k) :=
    fun k => hZ_meas (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hX_law : ∀ k, HasLaw (X k) (poissonMeasure (Real.toNNReal (a k))) P :=
    fun k => hZ_law (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hKL' : K ⊆ L := hKL.trans interior_subset; have hKD : K ⊆ (D : Set ℂ) := hKL'.trans hLD
  have hsum : Summable (fun k => a k * r k ^ 2) := (summable_nat_add_iff 1).2 hB3
  -- Piece 1: Borel-Cantelli and Weierstrass M-test on `J = {k | r k > 1/2}`.
  have hE1 : ∀ᵐ ω ∂P, ∃ N₀ : ℕ, ∀ k ≥ N₀, k ∈ J → X k ω = 0 := by
    let s : ℕ → Set Ω := fun k => if k ∈ J then {ω | X k ω ≠ 0} else ∅
    have hs_le : ∀ k, P (s k) ≤ ENNReal.ofReal (4 * (a k * r k ^ 2)) := fun k => by
      by_cases hk : k ∈ J
      · have hrk : (1 / 2 : ℝ) < r k := hk; have h1 : 1 ≤ 4 * r k ^ 2 := by nlinarith
        have hpr : P.real {ω | X k ω ≠ 0} ≤ 4 * (a k * r k ^ 2) := by
          have := poisson_measureReal_ne_zero_le (ha0 k) (hX_law k); nlinarith [ha0 k]
        rw [show s k = {ω | X k ω ≠ 0} by simp [s, hk],
          ← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal hpr
      · simp [s, hk]
    have htsum_ne : (∑' k, P (s k)) ≠ ⊤ := ne_top_of_le_ne_top
      (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity [ha0 k]) (hsum.mul_left 4)]
          exact ENNReal.ofReal_ne_top) (tsum_le_tsum hs_le)
    have hcomp : ∀ᵐ ω ∂P, ω ∉ limsup s atTop := by
      rw [ae_iff, show {ω | ¬ ω ∉ limsup s atTop} = limsup s atTop by ext ω; simp]
      exact MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne
    refine hcomp.mono fun ω hω => ?_
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hω
    obtain ⟨N₀, hN₀⟩ := hω
    exact ⟨N₀, fun k hk hkJ => by_contra fun hne => hN₀ k hk (by simp [s, hkJ, hne])⟩
  have hJ_sum : Summable (fun k => if k ∈ J then a k * r k else 0) :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> positivity [ha0 k, compactSupNorm_nonneg L (d k)])
      (fun k => by
        by_cases hk : k ∈ J
        · have hrk : (1 / 2 : ℝ) < r k := hk; have hr2 : r k ≤ 2 * r k ^ 2 := by nlinarith
          simp only [hk, ↓reduceIte]; nlinarith [ha0 k]
        · simp only [hk, ↓reduceIte]; positivity [ha0 k]) (hsum.mul_left 2)
  let fJ : ℕ → ℂ → ℂ := fun k z => if k ∈ J then -(a k : ℂ) * d k z else 0
  have hJ_unif : TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, fJ k z)
      (fun z => ∑' k, fJ k z) atTop K :=
    (tendstoUniformlyOn_tsum_nat hJ_sum fun k z hz => by
      by_cases hk : k ∈ J
      · simp only [fJ, hk, ↓reduceIte, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (ha0 k)]
        exact mul_le_mul_of_nonneg_left (norm_le_compactSupNorm hL (hd_cont k) hz) (ha0 k)
      · simp [fJ, hk]).mono hKL'
  have hsJ_cont : ContinuousOn (fun z => ∑' k, fJ k z) K :=
    hJ_unif.continuousOn (Eventually.of_forall fun N => continuousOn_finsetSum _ fun k _ => by
      change ContinuousOn (fun z => fJ k z) K; by_cases hk : k ∈ J
      · simp only [fJ, hk, ↓reduceIte]; exact continuousOn_const.mul ((hd_cont k).mono hKL')
      · simp only [fJ, hk, ↓reduceIte]; exact continuousOn_const).frequently
  -- Piece 2: Quadratic remainder `η_k` on `Jᶜ` via Tonelli and `norm_log_one_add_sub_self_le`.
  let M_eta : ℕ → Ω → ℝ := fun k ω => if k ∈ J then 0 else (X k ω : ℝ) * r k ^ 2
  have hE2 : ∀ᵐ ω ∂P, Summable (fun k => M_eta k ω) := by
    have hM_meas : ∀ k, Measurable (fun ω => ENNReal.ofReal (M_eta k ω)) := fun k => by
      by_cases hk : k ∈ J
      · simp only [M_eta, hk, ↓reduceIte]; exact measurable_const
      · simp only [M_eta, hk, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp
          (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hX_meas k)).mul measurable_const)
    have hlint : ∀ k, ∫⁻ ω, ENNReal.ofReal (M_eta k ω) ∂P ≤
        ENNReal.ofReal (a k * r k ^ 2) := fun k => by
      by_cases hk : k ∈ J
      · simp [M_eta, hk]
      · simp only [M_eta, hk, ↓reduceIte]
        obtain ⟨hmem, hmean, -⟩ := poisson_moments_and_memLp (ha0 k) (hX_law k)
        rw [← ofReal_integral_eq_lintegral_ofReal ((hmem.integrable one_le_two).mul_const _)
          (ae_of_all _ fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
          integral_mul_const, hmean]
    have htsum_lt : ∫⁻ ω, ∑' k, ENNReal.ofReal (M_eta k ω) ∂P ≠ ⊤ := by
      rw [lintegral_tsum fun k => (hM_meas k).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hlint)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (ha0 k) (sq_nonneg _)) hsum]
      exact ENNReal.ofReal_ne_top
    have htsum_meas : Measurable (fun ω => ∑' k, ENNReal.ofReal (M_eta k ω)) :=
      (funext fun _ => ENNReal.tsum_eq_iSup_nat).symm ▸
        Measurable.iSup fun N => Finset.measurable_sum _ fun k _ => hM_meas k
    refine (ae_lt_top htsum_meas htsum_lt).mono fun ω hω =>
      (ENNReal.summable_toReal hω.ne).congr fun k => ENNReal.toReal_ofReal (by
        by_cases hk : k ∈ J <;> simp [M_eta, hk, mul_nonneg, sq_nonneg])
  -- Piece 3: Centered linear part `ξ_k` on `Jᶜ` via Kolmogorov maximal inequality + Lemma 3.3.
  let φ : ℕ → ℕ → ℝ := fun k n => if k ∈ J then 0 else (n : ℝ) - a k
  let S : ℕ → Ω → ℂ → ℂ := fun N ω z => ∑ k ∈ Finset.range N, (φ k (X k ω) : ℂ) * d k z
  have hY_mem : ∀ k, MemLp (fun ω => φ k (X k ω)) 2 P := fun k => by
    by_cases hk : k ∈ J
    · simp only [φ, hk, ↓reduceIte]; exact memLp_const 0
    · simp only [φ, hk, ↓reduceIte]
      exact (poisson_moments_and_memLp (ha0 k) (hX_law k)).1.sub (memLp_const _)
  have hY_mean : ∀ k, ∫ ω, φ k (X k ω) ∂P = 0 := fun k => by
    by_cases hk : k ∈ J
    · simp [φ, hk]
    · simp only [φ, hk, ↓reduceIte]
      obtain ⟨hmem, hmean, -⟩ := poisson_moments_and_memLp (ha0 k) (hX_law k)
      rw [integral_sub (hmem.integrable one_le_two) (integrable_const _), hmean,
        integral_const, probReal_univ, one_smul, sub_self]
  have hY_sq : ∀ k, ∫ ω, (φ k (X k ω)) ^ 2 ∂P ≤ a k := fun k => by
    by_cases hk : k ∈ J
    · simp [φ, hk, ha0 k]
    · simp only [φ, hk, ↓reduceIte]; exact (poisson_moments_and_memLp (ha0 k) (hX_law k)).2.2.le
  have hE3 : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ,
      ∫ z in L, ‖S (N₀ + n) ω z - S N₀ ω z‖ ^ 2 ∂volume < (1 / (m + 1 : ℝ)) ^ 2 := by
    rw [ae_all_iff]; intro m
    let ε : ℝ := 1 / (m + 1 : ℝ); have hε : 0 < ε := by positivity
    let B : ℕ → ℕ → Set Ω := fun N₀ M =>
      {ω | ∃ n ≤ M, ε ^ 2 ≤ ∫ z in L, ‖S (N₀ + n) ω z - S N₀ ω z‖ ^ 2 ∂volume}
    have hB_bound : ∀ N₀ M, ε ^ 2 * P.real (B N₀ M) ≤
        volume.real L * ∑' k, a (k + N₀) * r (k + N₀) ^ 2 := by
      intro N₀ M
      have hkol := kolmogorov_l2_maximal_ineq_holo hL (fun k => d (N₀ + k))
        (fun k => hd_cont (N₀ + k)) (fun k => hX_meas (N₀ + k))
        (hZ_indep.precomp (add_right_injective N₀)) (fun k => φ (N₀ + k))
        (fun k => hY_mem (N₀ + k)) (fun k => hY_mean (N₀ + k)) M ε
      have hshift_eq : ∀ n ω z,
          ∑ k ∈ Finset.range n, (φ (N₀ + k) (X (N₀ + k) ω) : ℂ) * d (N₀ + k) z =
            S (N₀ + n) ω z - S N₀ ω z := fun n ω z => by
        simp only [S, Finset.sum_range_add, add_sub_cancel_left]
      simp only [hshift_eq] at hkol; refine hkol.trans ?_
      have hterm : ∀ k, (∫ ω, (φ (N₀ + k) (X (N₀ + k) ω)) ^ 2 ∂P) *
          (∫ z in L, ‖d (N₀ + k) z‖ ^ 2 ∂volume) ≤
          volume.real L * (a (k + N₀) * r (k + N₀) ^ 2) := fun k => by
        have hInt_d : ∫ z in L, ‖d (N₀ + k) z‖ ^ 2 ∂volume ≤
            volume.real L * r (N₀ + k) ^ 2 := by
          rw [← smul_eq_mul, ← setIntegral_const]
          exact setIntegral_mono_on (((hd_cont (N₀ + k)).norm.pow 2).integrableOn_compact hL)
            (integrableOn_const (hs := hL.measure_lt_top.ne)) hL.measurableSet
            fun z hz => pow_le_pow_left₀ (norm_nonneg _)
              (norm_le_compactSupNorm hL (hd_cont (N₀ + k)) hz) 2
        exact (mul_le_mul (hY_sq (N₀ + k)) hInt_d
          (setIntegral_nonneg hL.measurableSet fun _ _ => sq_nonneg _) (ha0 (N₀ + k))).trans_eq
          (by rw [add_comm N₀ k]; ring)
      calc ∑ k ∈ Finset.range M, (∫ ω, (φ (N₀ + k) (X (N₀ + k) ω)) ^ 2 ∂P) *
            ∫ z in L, ‖d (N₀ + k) z‖ ^ 2 ∂volume
          ≤ ∑ k ∈ Finset.range M, volume.real L * (a (k + N₀) * r (k + N₀) ^ 2) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = volume.real L * ∑ k ∈ Finset.range M, a (k + N₀) * r (k + N₀) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ volume.real L * ∑' k, a (k + N₀) * r (k + N₀) ^ 2 := mul_le_mul_of_nonneg_left
            (Summable.sum_le_tsum (Finset.range M) (fun k _ => mul_nonneg (ha0 _) (sq_nonneg _))
              ((summable_nat_add_iff N₀).2 hsum)) measureReal_nonneg
    have hUnion_bound : ∀ N₀, ε ^ 2 * P.real (⋃ M, B N₀ M) ≤
        volume.real L * ∑' k, a (k + N₀) * r (k + N₀) ^ 2 := fun N₀ => by
      have hmono : Monotone (B N₀) := fun _ _ hM _ ⟨n, hn, h⟩ => ⟨n, hn.trans hM, h⟩
      exact le_of_tendsto ((((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (MeasureTheory.tendsto_measure_iUnion_atTop hmono)).const_mul (ε ^ 2)))
        (Eventually.of_forall (hB_bound N₀))
    have hInter_zero : P (⋂ N₀, ⋃ M, B N₀ M) = 0 := by
      have ht : Tendsto (fun N₀ => ∑' k, a (k + N₀) * r (k + N₀) ^ 2) atTop (𝓝 0) := by
        rw [show (fun N₀ => ∑' k, a (k + N₀) * r (k + N₀) ^ 2) =
          fun N₀ => (∑' k, a k * r k ^ 2) - ∑ k ∈ Finset.range N₀, a k * r k ^ 2 from
          funext fun N₀ => by linarith [hsum.sum_add_tsum_nat_add N₀]]
        have hsub := (tendsto_const_nhds (x := ∑' k, a k * r k ^ 2)).sub
          hsum.hasSum.tendsto_sum_nat
        simpa using hsub
      have hle0 : ε ^ 2 * P.real (⋂ N₀, ⋃ M, B N₀ M) ≤ 0 :=
        ge_of_tendsto (by simpa using ht.const_mul (volume.real L))
          (Eventually.of_forall fun N₀ =>
            (mul_le_mul_of_nonneg_left (measureReal_mono (Set.iInter_subset _ N₀))
              (sq_nonneg ε)).trans (hUnion_bound N₀))
      exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp
        (le_antisymm (nonpos_of_mul_nonpos_right hle0 (sq_pos_of_pos hε)) measureReal_nonneg)
    have hae_not : ∀ᵐ ω ∂P, ω ∉ ⋂ N₀, ⋃ M, B N₀ M := by
      rw [ae_iff, show {ω | ¬ ω ∉ ⋂ N₀, ⋃ M, B N₀ M} = ⋂ N₀, ⋃ M, B N₀ M by ext ω; simp]
      exact hInter_zero
    refine hae_not.mono fun ω hω => ?_
    simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists, B, Set.mem_ofPred_eq] at hω
    obtain ⟨N₀, hN₀⟩ := hω
    exact ⟨N₀, fun n => lt_of_not_ge fun hge => hN₀ n n ⟨le_rfl, hge⟩⟩
  -- Combine all three a.s. events on `(K, L)`.
  obtain ⟨C, hC_pos, hmv⟩ := holomorphic_mean_value_l2_bound hK hL hKL hLD
  filter_upwards [hE1, hE2, hE3] with ω ⟨N₁, hN₁⟩ hsum_eta hS_cauchy
  have hSdiff : ∀ N, DifferentiableOn ℂ (fun w => S N ω w) D := fun N => by
    induction N with
    | zero => simp [S]
    | succ n ih =>
      exact (ih.add ((differentiableOn_const _).mul (hd_diff n))).congr
        fun w _ => Finset.sum_range_succ _ n
  have hS_uc : UniformCauchySeqOn (fun N z => S N ω z) atTop K := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.sqrt C / ε)
    obtain ⟨N₀, hN₀⟩ := hS_cauchy m
    refine ⟨N₀, fun M₁ hM₁ M₂ hM₂ z hz => ?_⟩
    have hdiff_bound : ∀ M ≥ N₀,
        ‖S M ω z - S N₀ ω z‖ ≤ Real.sqrt C / (m + 1 : ℝ) := fun M hM => by
      have h2 := hN₀ (M - N₀); rw [Nat.add_sub_of_le hM] at h2
      have hsq : ‖S M ω z - S N₀ ω z‖ ^ 2 ≤ (Real.sqrt C / (m + 1 : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hC_pos.le]
        exact (hmv _ ((hSdiff M).sub (hSdiff N₀)) z hz).trans
          ((mul_le_mul_of_nonneg_left h2.le hC_pos.le).trans_eq
            (by rw [one_div, inv_pow, div_eq_mul_inv]))
      exact le_of_sq_le_sq hsq (by positivity)
    rw [dist_eq_norm]
    have htri : ‖S M₁ ω z - S M₂ ω z‖ ≤
        ‖S M₁ ω z - S N₀ ω z‖ + ‖S M₂ ω z - S N₀ ω z‖ := by
      simpa [sub_sub_sub_cancel_right] using
        norm_sub_le (S M₁ ω z - S N₀ ω z) (S M₂ ω z - S N₀ ω z)
    have hm1 : 2 * Real.sqrt C / (m + 1 : ℝ) < ε := by
      have hm' : 2 * Real.sqrt C / ε < m + 1 := lt_trans hm (lt_add_one _)
      rw [div_lt_iff₀ hε] at hm'; rw [div_lt_iff₀ (by positivity)]; linarith
    have hsum2 : Real.sqrt C / (m + 1 : ℝ) + Real.sqrt C / (m + 1 : ℝ) =
        2 * Real.sqrt C / (m + 1 : ℝ) := by ring
    linarith [hdiff_bound M₁ hM₁, hdiff_bound M₂ hM₂]
  have hpt : ∀ z ∈ K, ∃ y : ℂ, Tendsto (fun N => S N ω z) atTop (𝓝 y) :=
    fun z hz => cauchySeq_tendsto_of_complete (hS_uc.cauchySeq hz)
  let gξ : ℂ → ℂ := fun z => if h : z ∈ K then (hpt z h).choose else 0
  have hS_unif : TendstoUniformlyOn (fun N => S N ω) gξ atTop K :=
    hS_uc.tendstoUniformlyOn_of_tendsto fun z hz => by simpa [gξ, hz] using (hpt z hz).choose_spec
  have hgξ_cont : ContinuousOn gξ K := hS_unif.continuousOn (Eventually.of_forall fun N =>
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((hd_cont k).mono hKL')).frequently
  let etaTerm : ℕ → ℂ → ℂ := fun k z =>
    if k ∈ J then 0 else (X k ω : ℂ) * (Complex.log (1 + d k z) - d k z)
  have heta_unif : TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, etaTerm k z)
      (fun z => ∑' k, etaTerm k z) atTop K :=
    (tendstoUniformlyOn_tsum_nat hsum_eta fun k z hz => by
      by_cases hk : k ∈ J
      · simp [etaTerm, M_eta, hk]
      · have hdz_le : ‖d k z‖ ≤ 1 / 2 :=
          (norm_le_compactSupNorm hL (hd_cont k) hz).trans (not_lt.mp hk)
        have hinv : (1 - ‖d k z‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hlog : ‖Complex.log (1 + d k z) - d k z‖ ≤ r k ^ 2 := by
          calc ‖Complex.log (1 + d k z) - d k z‖
              ≤ ‖d k z‖ ^ 2 * (1 - ‖d k z‖)⁻¹ / 2 :=
                Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hdz_le (by norm_num))
            _ ≤ ‖d k z‖ ^ 2 * 2 / 2 := by gcongr
            _ = ‖d k z‖ ^ 2 := by ring
            _ ≤ r k ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
                (norm_le_compactSupNorm hL (hd_cont k) hz) 2
        simp only [etaTerm, M_eta, hk, ↓reduceIte, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).mono hKL'
  have heta_cont : ContinuousOn (fun z => ∑' k, etaTerm k z) K :=
    heta_unif.continuousOn (Eventually.of_forall fun N => continuousOn_finsetSum _ fun k _ => by
      change ContinuousOn (fun z => etaTerm k z) K; by_cases hk : k ∈ J
      · simp only [etaTerm, hk, ↓reduceIte]; exact continuousOn_const
      · simp only [etaTerm, hk, ↓reduceIte]
        refine continuousOn_const.mul ((ContinuousOn.sub ?_ ((hd_cont k).mono hKL')))
        intro z hz
        have hdz_le : ‖d k z‖ ≤ 1 / 2 :=
          (norm_le_compactSupNorm hL (hd_cont k) (hKL' hz)).trans (not_lt.mp hk)
        have hslit : 1 + d k z ∈ Complex.slitPlane := by
          left; have := neg_abs_le (d k z).re
          have := (Complex.abs_re_le_norm (d k z)).trans hdz_le
          simp only [Complex.add_re, Complex.one_re]; linarith
        exact ContinuousAt.comp_continuousWithinAt (g := Complex.log)
          (f := fun w => 1 + d k w) (continuousAt_clog hslit)
          ((continuousOn_const.add ((hd_cont k).mono hKL')) z hz)).frequently
  let P_J : ℂ → ℂ := fun z =>
    ∏ k ∈ (Finset.range N₁).filter (· ∈ J), (1 + d k z) ^ (X k ω)
  have hPJ_cont : ContinuousOn P_J K :=
    continuousOn_finsetProd _ fun k _ => (continuousOn_const.add ((hd_cont k).mono hKL')).pow _
  let expArg : ℕ → ℂ → ℂ := fun N z =>
    (∑ k ∈ Finset.range N, fJ k z) + (S N ω z + ∑ k ∈ Finset.range N, etaTerm k z)
  let expLim : ℂ → ℂ := fun z => (∑' k, fJ k z) + (gξ z + ∑' k, etaTerm k z)
  let g : ℂ → ℂ := fun z => P_J z * Complex.exp (expLim z)
  have hWN_eq : ∀ N ≥ N₁, ∀ z ∈ K,
      extend (cycleProductPartial D lam δ hδ Z N ω) z = P_J z * Complex.exp (expArg N z) := by
    intro N hN z hz
    rw [extend_cycleProductPartial D lam δ hδ Z N ω (hKD hz),
      ← Finset.prod_filter_mul_prod_filter_not (Finset.range N) (· ∈ J)]
    have hprodJ : ∏ k ∈ (Finset.range N).filter (· ∈ J),
        (1 + d k z) ^ (X k ω) * Complex.exp (-(a k : ℂ) * d k z) =
        P_J z * Complex.exp (∑ k ∈ Finset.range N, fJ k z) := by
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]; congr 1
      · refine (Finset.prod_subset (Finset.filter_subset_filter _ (Finset.range_mono hN))
          fun k hk hnot => ?_).symm
        have hkJ : k ∈ J := (Finset.mem_filter.mp hk).2
        have hge : N₁ ≤ k := by_contra fun hlt =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (not_le.mp hlt), hkJ⟩)
        simp [hN₁ k hge hkJ]
      · congr 1; rw [Finset.sum_filter]
    have hprodJc : ∏ k ∈ (Finset.range N).filter (· ∉ J),
        (1 + d k z) ^ (X k ω) * Complex.exp (-(a k : ℂ) * d k z) =
        Complex.exp (S N ω z + ∑ k ∈ Finset.range N, etaTerm k z) := by
      have hfactor : ∀ k ∈ (Finset.range N).filter (· ∉ J),
          (1 + d k z) ^ (X k ω) * Complex.exp (-(a k : ℂ) * d k z) =
            Complex.exp ((φ k (X k ω) : ℂ) * d k z + etaTerm k z) := fun k hk => by
        have hkJc : k ∉ J := (Finset.mem_filter.mp hk).2
        have hdz_lt : ‖d k z‖ < 1 := lt_of_le_of_lt
          ((norm_le_compactSupNorm hL (hd_cont k) (hKL' hz)).trans (not_lt.mp hkJc)) (by norm_num)
        have hne : 1 + d k z ≠ 0 := fun h0 => by
          have : ‖d k z‖ = 1 := by simp [eq_neg_of_add_eq_zero_right h0]
          linarith
        rw [← Complex.exp_log hne, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; simp only [φ, etaTerm, hkJc, ↓reduceIte]; push_cast; ring
      rw [Finset.prod_congr rfl hfactor, ← Complex.exp_sum, Finset.sum_add_distrib]
      congr 1; congr 1
      · rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ J <;> simp [φ, hk]
      · rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ J <;> simp [etaTerm, hk]
    rw [hprodJ, hprodJc, mul_assoc, ← Complex.exp_add]
  refine ⟨g, hPJ_cont.mul (Complex.continuous_exp.comp_continuousOn
    (hsJ_cont.add (hgξ_cont.add heta_cont))),
    (tendstoUniformlyOn_mul_of_isCompact hK hPJ_cont
      (Complex.continuous_exp.comp_continuousOn (hsJ_cont.add (hgξ_cont.add heta_cont)))
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        Eventually.of_forall fun _ _ _ => by simpa using hε)
      (tendstoUniformlyOn_exp_of_isCompact hK (hsJ_cont.add (hgξ_cont.add heta_cont))
        (hJ_unif.add (hS_unif.add heta_unif)))).congr
        (Filter.eventually_atTop.mpr ⟨N₁, fun N hN z hz => (hWN_eq N hN z hz).symm⟩),
    fun hnz hZ1 hZ2 z hz => mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => by
      by_cases hk0 : k = 0
      · subst hk0; simp [X, hZ1]
      · by_cases hk1 : k = 1
        · subst hk1; simp [X, hZ2]
        · exact pow_ne_zero _ (hnz (k + 1) (by omega) z (hKD hz))) (Complex.exp_ne_zero _)⟩

/-- **Lemma 3.4 (Well-definedness and nonvanishing of `W`, `lem:W-well-defined`).** Under
condition `(B3)`, the partial products `W_N` converge almost surely in `HoloSpace D` to a
measurable limit `W : Ω → HoloSpace D`. Moreover, if `1 + δ_ℓ` is nowhere zero on `D` for all
`ℓ ≥ 3`, then on `{Z 1 = 0 ∧ Z 2 = 0}`, `W` is almost surely nowhere zero on `D`. -/
theorem cycle_product_well_defined_and_nonvanishing {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (D : Opens ℂ) (lam : ℕ → ℝ)
    (hlam : ∀ ℓ ≥ 1, 0 ≤ lam ℓ) (δ : ℕ → ℂ → ℂ)
    (hδ : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δ ℓ) D)
    (hB3 : ∀ K ⊆ (D : Set ℂ), IsCompact K →
      Summable (fun ℓ => lam ℓ * (compactSupNorm K (δ ℓ)) ^ 2))
    (Z : ℕ → Ω → ℕ) (hZ_meas : ∀ ℓ ≥ 1, Measurable (Z ℓ))
    (hZ_indep : iIndepFun (fun k => Z (k + 1)) P)
    (hZ_law : ∀ ℓ ≥ 1, HasLaw (Z ℓ) (poissonMeasure (Real.toNNReal (lam ℓ))) P) :
    ∃ W : Ω → HoloSpace D, Measurable W ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun N => cycleProductPartial D lam δ hδ Z N ω) atTop (𝓝 (W ω))) ∧
      ((∀ ℓ ≥ 3, ∀ z ∈ (D : Set ℂ), 1 + δ ℓ z ≠ 0) →
        ∀ᵐ ω ∂P, Z 1 ω = 0 ∧ Z 2 ω = 0 →
          ∀ z ∈ (D : Set ℂ), extend (W ω) z ≠ 0) := by
  classical
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  obtain ⟨K, hK_comp, hK_int, hK_sub, hK_cov, hK_uni⟩ := exists_compact_exhaustion_opens D
  let WN : ℕ → Ω → HoloSpace D := fun N ω => cycleProductPartial D lam δ hδ Z N ω
  have hWN_meas : ∀ N, Measurable (WN N) :=
    fun N => measurable_cycleProductPartial D lam δ hδ Z hZ_meas N
  have h_all : ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ g : ℂ → ℂ, ContinuousOn g (K j) ∧
      TendstoUniformlyOn (fun N z => extend (WN N ω) z) g atTop (K j) ∧
      ((∀ ℓ ≥ 3, ∀ z ∈ (D : Set ℂ), 1 + δ ℓ z ≠ 0) →
        Z 1 ω = 0 → Z 2 ω = 0 → ∀ z ∈ K j, g z ≠ 0) :=
    ae_all_iff.mpr fun j => ae_tendstoUniformlyOn_cycleProductPartial_compact D (hK_comp j)
      (hK_comp (j + 1)) (hK_int j) (hK_sub (j + 1)) lam hlam δ hδ
      (hB3 _ (hK_sub (j + 1)) (hK_comp (j + 1))) Z hZ_meas hZ_indep hZ_law
  let E : Set Ω := ⋂ j : ℕ, ⋂ m : ℕ, ⋃ N₀ : ℕ,
    ⋂ M : ℕ, ⋂ _ : N₀ ≤ M, ⋂ N : ℕ, ⋂ _ : N₀ ≤ N,
      {ω | compactSupNorm (K j) (extend (WN M ω - WN N ω)) ≤ 1 / (m + 1 : ℝ)}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun M => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun N =>
        MeasurableSet.iInter fun _ => measurableSet_le
          ((continuous_compactSupNorm (hK_comp j) (hK_sub j)).measurable.comp
            (measurable_holoSpace_iff_eval.mpr fun z =>
              ((continuous_eval_holo D z).measurable.comp (hWN_meas M)).sub
                ((continuous_eval_holo D z).measurable.comp (hWN_meas N)))) measurable_const
  have hE_conv : ∀ ω ∈ E, ∃ f : HoloSpace D, Tendsto (fun N => WN N ω) atTop (𝓝 f) := by
    intro ω hω; refine cauchySeq_tendsto_of_complete ?_
    change Cauchy (Filter.map (fun N => WN N ω) atTop)
    have hsub_ui : IsUniformInducing (Subtype.val : HoloSpace D → C(D, ℂ)) := ⟨rfl⟩
    rw [← hsub_ui.cauchy_map_iff, Filter.map_map]; change CauchySeq (fun N => (WN N ω).val)
    rw [(ContinuousMap.hasBasis_compactConvergenceUniformity (α := D) (β := ℂ)).cauchySeq_iff]
    rintro ⟨K', V⟩ ⟨hK', hV⟩; obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
    obtain ⟨j, hj⟩ := hK_cov (Subtype.val '' K') (by rintro _ ⟨z, -, rfl⟩; exact z.property)
      (hK'.image continuous_subtype_val)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hω j) m)
    refine ⟨N₀, fun M hM N hN z hz => hεV ?_⟩
    have hle : compactSupNorm (K j) (extend (WN M ω - WN N ω)) ≤ 1 / (m + 1 : ℝ) := by
      simpa using Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp
        (Set.mem_iInter.mp hN₀ M) hM) N) hN
    have hnorm := norm_le_compactSupNorm (hK_comp j)
      ((differentiableOn_extend (WN M ω - WN N ω)).continuousOn.mono (hK_sub j))
      (hj ⟨z, hz, rfl⟩)
    rw [extend_apply _ z] at hnorm; change ‖(WN M ω).val z - (WN N ω).val z‖ ≤ _ at hnorm
    rw [← dist_eq_norm] at hnorm
    have hm_lt : 1 / (m + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hm' : 1 / ε < m + 1 := lt_trans hm (lt_add_one _)
      rwa [div_lt_iff₀ hε, mul_comm] at hm'
    exact lt_of_le_of_lt (hnorm.trans hle) hm_lt
  have hE_ae : ∀ᵐ ω ∂P, ω ∈ E := h_all.mono fun ω hω =>
    Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun m => by
      obtain ⟨_, -, htu, -⟩ := hω j
      obtain ⟨N₀, hN₀⟩ := (Metric.uniformCauchySeqOn_iff.mp htu.uniformCauchySeqOn)
        (1 / (m + 1 : ℝ)) (by positivity)
      refine Set.mem_iUnion.mpr ⟨N₀, Set.mem_iInter.mpr fun M => Set.mem_iInter.mpr fun hM =>
        Set.mem_iInter.mpr fun N => Set.mem_iInter.mpr fun hN => ?_⟩
      rw [Set.mem_ofPred_eq, compactSupNorm_le_iff (hK_comp j)
        ((differentiableOn_extend (WN M ω - WN N ω)).continuousOn.mono (hK_sub j))
        (by positivity)]
      intro z hz; have hzd : z ∈ (D : Set ℂ) := hK_sub j hz
      have hval : extend (WN M ω - WN N ω) z = extend (WN M ω) z - extend (WN N ω) z := by
        rw [extend_apply _ ⟨z, hzd⟩, extend_apply _ ⟨z, hzd⟩, extend_apply _ ⟨z, hzd⟩]
        rfl
      rw [hval, ← dist_eq_norm]; exact (hN₀ M hM N hN z hz).le
  let W : Ω → HoloSpace D := fun ω => if h : ω ∈ E then (hE_conv ω h).choose else 0
  have hW_meas : Measurable W := measurable_holoSpace_iff_eval.mpr fun z =>
    measurable_of_tendsto_metrizable (f := fun N ω => if ω ∈ E then (WN N ω).val z else 0)
      (fun N => Measurable.ite hE_meas ((continuous_eval_holo D z).measurable.comp (hWN_meas N))
        measurable_const) (tendsto_pi_nhds.mpr fun ω => by
        by_cases hω : ω ∈ E
        · simp only [W, hω, ↓reduceDIte, ↓reduceIte]
          exact (continuous_eval_holo D z).continuousAt.tendsto.comp (hE_conv ω hω).choose_spec
        · simp [W, hω])
  have hW_ae : ∀ᵐ ω ∂P, Tendsto (fun N => WN N ω) atTop (𝓝 (W ω)) :=
    hE_ae.mono fun ω hω => by simp only [W, hω, ↓reduceDIte]; exact (hE_conv ω hω).choose_spec
  refine ⟨W, hW_meas, hW_ae, fun hnz => ?_⟩
  filter_upwards [h_all, hW_ae] with ω hω hlim ⟨hZ1, hZ2⟩ z hz
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hK_uni.symm ▸ hz); obtain ⟨g, -, htu, hgnz⟩ := hω j
  rw [tendsto_nhds_unique ((continuous_extend_eval_holo D z).continuousAt.tendsto.comp hlim)
    (htu.tendsto_at hj)]
  exact hgnz hnz hZ1 hZ2 z hj

/-! ### Section 4: Lemma 3.5 — Tightness in `H(D)` -/

/-- **Lemma 3.5 (Tightness in `H(D)`, `lem:step-2`).** Under `(B0)` (measurability of `F n` for
`n ≥ n₀`) and `(B5)` (locally uniform second-moment bounds on compact subsets of `D`), the
pushforward laws `{(μ n).map (F n) | n ≥ n₀}` form a tight family of probability measures on
`HoloSpace D`. -/
theorem holomorphic_tightness {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {D : Opens ℂ}
    {F : ∀ n, Ω n → HoloSpace D} {n₀ : ℕ}
    (hB0 : ∀ n ≥ n₀, Measurable (F n))
    (hB5 : ∀ K ⊆ (D : Set ℂ), IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K,
      Integrable (fun ω => ‖extend (F n ω) z‖ ^ 2) (μ n) ∧
      ∫ ω, ‖extend (F n ω) z‖ ^ 2 ∂μ n ≤ C) :
    IsTightMeasureSet {ν : Measure (HoloSpace D) | ∃ n ≥ n₀, ν = (μ n).map (F n)} := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  let δ : ℝ := ε.toReal; have hδ_pos : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨K, hK_comp, hK_int, hK_sub, hK_cov, -⟩ := exists_compact_exhaustion_opens D
  have hR_exists : ∀ j : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ n ≥ n₀,
      μ n {ω | R < compactSupNorm (K j) (extend (F n ω))} ≤
        ENNReal.ofReal (δ * (1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    obtain ⟨Cmv, hCmv, hmv⟩ := holomorphic_mean_value_l2_compactSupNorm_bound
      (hK_comp j) (hK_comp (j + 1)) (hK_int j) (hK_sub (j + 1))
    obtain ⟨B, hB⟩ := hB5 (K (j + 1)) (hK_sub (j + 1)) (hK_comp (j + 1))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hB
    let N₂ := max n₀ N₁; let B' := max B 0; have hB'0 : 0 ≤ B' := le_max_right B 0
    let M := Cmv * B' * volume.real (K (j + 1))
    have hM0 : 0 ≤ M := by have : 0 ≤ volume.real (K (j + 1)) := measureReal_nonneg; positivity
    let η := δ * (1 / 2 : ℝ) ^ (j + 1); have hη_pos : 0 < η := by positivity
    let R_tail := Real.sqrt (M / η) + 1; have hR_tail_pos : 0 < R_tail := by positivity
    have htail_bound : ∀ n ≥ N₂,
        μ n {ω | R_tail < compactSupNorm (K j) (extend (F n ω))} ≤ ENNReal.ofReal η := by
      intro n hn
      have hn0 : n ≥ n₀ := (le_max_left n₀ N₁).trans hn
      have hn1 : n ≥ N₁ := (le_max_right n₀ N₁).trans hn
      let g : Ω n → ℝ := fun ω => (compactSupNorm (K j) (extend (F n ω))) ^ 2
      have hg_meas : Measurable (fun ω => ENNReal.ofReal (g ω)) :=
        ENNReal.measurable_ofReal.comp (((continuous_compactSupNorm (hK_comp j)
          (hK_sub j)).measurable.comp (hB0 n hn0)).pow_const 2)
      have hlint_le : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ n ≤ ENNReal.ofReal M := by
        have hpt : ∀ ω : Ω n, ENNReal.ofReal (g ω) ≤ ENNReal.ofReal Cmv *
            ∫⁻ w in K (j + 1), ENNReal.ofReal (‖extend (F n ω) w‖ ^ 2) ∂volume := fun ω => by
          have hint : IntegrableOn (fun w => ‖extend (F n ω) w‖ ^ 2) (K (j + 1)) volume :=
            (((differentiableOn_extend (F n ω)).continuousOn.mono
              (hK_sub (j + 1))).norm.pow 2).integrableOn_compact (hK_comp (j + 1))
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
            ← ENNReal.ofReal_mul hCmv.le]
          exact ENNReal.ofReal_le_ofReal (hmv _ (differentiableOn_extend (F n ω)))
        have hjoint : Measurable (fun p : Ω n × ℂ =>
            ENNReal.ofReal (‖extend (F n p.1) p.2‖ ^ 2)) := ENNReal.measurable_ofReal.comp
          (((measurable_uncurry_extend_holo (hB0 n hn0)).norm).pow_const 2)
        have hinner : ∀ w ∈ K (j + 1),
            ∫⁻ ω, ENNReal.ofReal (‖extend (F n ω) w‖ ^ 2) ∂μ n ≤
              ENNReal.ofReal B' := fun w hw => by
          obtain ⟨hint_w, hle_w⟩ := hN₁ n hn1 w hw
          rw [← ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hle_w.trans (le_max_left B 0))
        calc ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ n
            ≤ ∫⁻ ω, (ENNReal.ofReal Cmv * ∫⁻ w in K (j + 1), ENNReal.ofReal
                (‖extend (F n ω) w‖ ^ 2) ∂volume) ∂μ n := lintegral_mono hpt
          _ = ENNReal.ofReal Cmv * ∫⁻ ω, ∫⁻ w in K (j + 1), ENNReal.ofReal
                (‖extend (F n ω) w‖ ^ 2) ∂volume ∂μ n :=
              lintegral_const_mul _ (Measurable.lintegral_prod_right' hjoint)
          _ = ENNReal.ofReal Cmv * ∫⁻ w in K (j + 1), ∫⁻ ω, ENNReal.ofReal
                (‖extend (F n ω) w‖ ^ 2) ∂μ n ∂volume := by
              rw [lintegral_lintegral_swap hjoint.aemeasurable]
          _ ≤ ENNReal.ofReal Cmv * ∫⁻ _ in K (j + 1), ENNReal.ofReal B' ∂volume :=
              mul_le_mul_of_nonneg_left
                (setLIntegral_mono' (hK_comp (j + 1)).measurableSet hinner) (by simp)
          _ = ENNReal.ofReal Cmv * (ENNReal.ofReal B' * volume (K (j + 1))) := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal M := by
              rw [← ENNReal.ofReal_toReal (hK_comp (j + 1)).measure_lt_top.ne,
                ← ENNReal.ofReal_mul hB'0, ← ENNReal.ofReal_mul hCmv.le, ← mul_assoc]; rfl
      have hdiv : μ n {ω | ENNReal.ofReal (R_tail ^ 2) ≤ ENNReal.ofReal (g ω)} ≤
          ENNReal.ofReal M / ENNReal.ofReal (R_tail ^ 2) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr
          (sq_pos_of_pos hR_tail_pos)).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by simpa [mul_comm] using (mul_meas_ge_le_lintegral₀ hg_meas.aemeasurable
            (ENNReal.ofReal (R_tail ^ 2))).trans hlint_le)
      have hquot : ENNReal.ofReal M / ENNReal.ofReal (R_tail ^ 2) ≤ ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR_tail_pos)]
        refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos hR_tail_pos)).mpr ?_)
        have hsq : M / η ≤ R_tail ^ 2 := (Real.sq_sqrt (div_nonneg hM0 hη_pos.le)).symm ▸
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (M / η) ≤ R_tail by linarith) 2
        rw [div_le_iff₀ hη_pos] at hsq; linarith
      have hsub : {ω | R_tail < compactSupNorm (K j) (extend (F n ω))} ⊆
          {ω | ENNReal.ofReal (R_tail ^ 2) ≤ ENNReal.ofReal (g ω)} := fun ω hω =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR_tail_pos.le hω.le 2)
      exact (measure_mono hsub).trans (hdiv.trans hquot)
    have hfin_bound : ∀ n ≥ n₀, ∃ m : ℕ,
        μ n {ω | (m : ℝ) < compactSupNorm (K j) (extend (F n ω))} ≤ ENNReal.ofReal η := by
      intro n hn0
      let S : ℕ → Set (Ω n) :=
        fun m => {ω | (m : ℝ) < compactSupNorm (K j) (extend (F n ω))}
      have hempty : (⋂ m, S m) = ∅ := by
        ext ω; simp only [Set.mem_iInter, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_forall, not_lt]
        obtain ⟨m, hm⟩ := exists_nat_gt (compactSupNorm (K j) (extend (F n ω)))
        exact ⟨m, hm.le⟩
      have htend : Tendsto (fun m => μ n (S m)) atTop (𝓝 (μ n (⋂ m, S m))) :=
        MeasureTheory.tendsto_measure_iInter_atTop
          (fun _ => (measurableSet_lt measurable_const ((continuous_compactSupNorm (hK_comp j)
            (hK_sub j)).measurable.comp (hB0 n hn0))).nullMeasurableSet)
          (fun _ _ hm _ hω => show (_ : ℝ) < _ from lt_of_le_of_lt (Nat.cast_le.mpr hm) hω)
          ⟨0, measure_ne_top (μ n) _⟩
      rw [hempty, measure_empty] at htend
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
        (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos)))
      exact ⟨m, (hm m le_rfl).le⟩
    let mFin : ℕ → ℕ := fun n => if h : n₀ ≤ n then (hfin_bound n h).choose else 0
    let R : ℝ := max R_tail (∑ n ∈ Finset.range N₂, (mFin n : ℝ))
    refine ⟨R, le_max_of_le_left hR_tail_pos.le, fun n hn => ?_⟩
    by_cases hN2 : N₂ ≤ n
    · refine (measure_mono (fun _ hω =>
        show R_tail < _ from lt_of_le_of_lt (le_max_left _ _) hω)).trans (htail_bound n hN2)
    · have hle_R : (mFin n : ℝ) ≤ R :=
        (Finset.single_le_sum (fun k _ => Nat.cast_nonneg (mFin k))
          (Finset.mem_range.mpr (not_le.mp hN2))).trans (le_max_right _ _)
      have hsub : {ω | R < compactSupNorm (K j) (extend (F n ω))} ⊆
          {ω | (mFin n : ℝ) < compactSupNorm (K j) (extend (F n ω))} :=
        fun _ hω => lt_of_le_of_lt hle_R hω
      refine (measure_mono hsub).trans ?_
      simp only [mFin, hn, ↓reduceDIte]; exact (hfin_bound n hn).choose_spec
  choose R _ hR_bound using hR_exists
  let C : Set (HoloSpace D) := {f : HoloSpace D | ∀ j, compactSupNorm (K j) (extend f) ≤ R j}
  have hC_comp : IsCompact C := isCompact_of_compactSupNorm_le hK_comp hK_sub hK_cov R
  refine ⟨C, hC_comp, ?_⟩; rintro _ ⟨n, hn, rfl⟩
  rw [Measure.map_apply (hB0 n hn) hC_comp.isClosed.measurableSet.compl,
    show F n ⁻¹' Cᶜ = ⋃ j : ℕ, {ω | R j < compactSupNorm (K j) (extend (F n ω))} by
      ext ω; simp [C]]
  have hgeom : HasSum (fun j : ℕ => δ * (1 / 2 : ℝ) ^ (j + 1)) δ :=
    (by simpa [one_div, show δ * (1 / 2 : ℝ) * 2 = δ by ring] using
      hasSum_geometric_two.mul_left (δ * (1 / 2 : ℝ)) :
      HasSum (fun j : ℕ => δ * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) δ).congr_fun fun j => by ring
  calc μ n (⋃ j : ℕ, {ω | R j < compactSupNorm (K j) (extend (F n ω))})
      ≤ ∑' j : ℕ, μ n {ω | R j < compactSupNorm (K j) (extend (F n ω))} := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (δ * (1 / 2 : ℝ) ^ (j + 1)) :=
        tsum_le_tsum fun j => hR_bound j n hn
    _ = ENNReal.ofReal (∑' j : ℕ, δ * (1 / 2 : ℝ) ^ (j + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hgeom.summable).symm
    _ = ε := by rw [hgeom.tsum_eq, ENNReal.ofReal_toReal hε_top]

end Papers.arxiv_2610_40510
