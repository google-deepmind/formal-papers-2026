/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionShiftedEdge
public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Continuity of the companion-law shifted edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- Both population integrals depend jointly continuously on the spectral level
and scalar parameter at every positive point before the first pole. -/
theorem hatLimitEquation_map_continuousAt_prePole (μ : Measure ℝ) [IsFiniteMeasure μ]
    (γ : ℝ) {t H u : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t)
    (hH : t^2 < H) (hu : u ∈ Ioo 0 (t/(H-t^2))) :
    ContinuousAt (fun z : ℝ × ℝ ↦ hatLimitEquation μ z.1 z.2) (t,u) ∧
    ContinuousAt (fun z : ℝ × ℝ ↦ hatLimitMap μ γ z.1 z.2) (t,u) := by
  let D : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2 ∧ 0 < 1+z.2*(z.1-H/z.1)}
  have hd₀ := hatDen_pos ht hH hu (le_refl H)
  have hc₀ : ContinuousAt (fun z : ℝ × ℝ ↦ 1+z.2*(z.1-H/z.1)) (t,u) := by
    fun_prop (disch := exact ht.ne')
  have htend₁ : Tendsto Prod.fst (𝓝 (t,u)) (𝓝 t) := continuousAt_fst
  have htend₂ : Tendsto Prod.snd (𝓝 (t,u)) (𝓝 u) := continuousAt_snd
  have hD : D ∈ 𝓝 (t,u) := (htend₁.eventually_const_lt ht).and
    ((htend₂.eventually_const_lt hu.1).and (hc₀.eventually_const_lt hd₀))
  obtain ⟨K,hK,hsub,hcompact⟩ := local_compact_nhds hD
  have hden (z : ℝ × ℝ) (hz : z ∈ D) (s : ℝ) (hs : s ∈ Icc 0 H) :
      1+z.2*(z.1-s/z.1) ≠ 0 := by
    have hle := sub_le_sub_left (div_le_div_of_nonneg_right hs.2 hz.1.le) z.1
    exact (hz.2.2.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hle hz.2.1.le) 1)).ne'
  have hint (F : (ℝ × ℝ) × ℝ → ℝ) (hm : ∀ z, Measurable (fun s ↦ F (z,s)))
      (hc : ∀ z ∈ D, ∀ s ∈ Icc 0 H, ContinuousAt F (z,s)) :
      ContinuousAt (fun z ↦ ∫ s, F (z,s) ∂μ) (t,u) := by
    have hcK : ContinuousOn F (K ×ˢ Icc 0 H) := fun z hz ↦
      (hc z.1 (hsub hz.1) z.2 hz.2).continuousWithinAt
    obtain ⟨M,hM⟩ := (hcompact.prod isCompact_Icc).bddAbove_image hcK.norm
    apply continuousAt_of_dominated (bound := fun _ ↦ M)
    · exact .of_forall fun z ↦ (hm z).aestronglyMeasurable
    · filter_upwards [hK] with z hz
      filter_upwards [hμ] with s hs
      exact hM (mem_image_of_mem _ (show (z,s) ∈ K ×ˢ Icc 0 H from ⟨hz,hs⟩))
    · exact integrable_const M
    · filter_upwards [hμ] with s hs
      exact (hc (t,u) (mem_of_mem_nhds hD) s hs).comp (f := fun z ↦ (z,s))
        (continuousAt_id.prodMk continuousAt_const)
  constructor
  · refine hint (fun z ↦ (z.1.2*(z.1.1-z.2/z.1.1)/(1+z.1.2*(z.1.1-z.2/z.1.1)))^2) ?_ ?_
    · intro z; fun_prop
    · intro z hz s hs
      fun_prop (disch := first | exact hz.1.ne' | exact hden z hz s hs)
  · apply ((continuousAt_const.div continuousAt_snd hu.1.ne').add ?_)
    refine hint (fun z ↦ (z.1.1-z.2/z.1.1)/(1+z.1.2*(z.1.1-z.2/z.1.1))) ?_ ?_
    · intro z; fun_prop
    · intro z hz s hs
      fun_prop (disch := first | exact hz.1.ne' | exact hden z hz s hs)

/-- At an interior spectral level, trial values on either side of the unique
solution remain on those sides for all sufficiently nearby spectral levels. -/
theorem companionSchurCriticalPoint_continuousAt_prePole {γx γy y t : ℝ}
    (hγx : 0 < γx) (hγy : 0 < γy) (hy : 0 < y) (ht : 0 < t)
    (hH : t^2 < companionHatEdge γy y) :
    ContinuousAt (companionSchurCriticalPoint γx γy y) t := by
  let μ := companionHatLaw γy y
  let H := companionHatEdge γy y
  let p (s : ℝ) := s/(H-s^2)
  let U := companionSchurCriticalPoint γx γy y
  have hμ : ∀ᵐ z ∂μ, z ∈ Icc 0 H :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy (companionMarchenkoPastur_ae_mem γy hγy)
  have hs := companionSchurCriticalPoint_spec hγx hγy hy ht hH
  have hcross := hatLimitEquation_crossing μ hμ ht hH hγx hs.1 hs.2
  have hP : ContinuousAt p t := by
    dsimp [p]
    fun_prop (disch := exact (sub_pos.mpr hH).ne')
  have hq (v : ℝ) (hv : v ∈ Ioo 0 (p t)) : ContinuousAt (fun s ↦ hatLimitEquation μ s v) t :=
    (hatLimitEquation_map_continuousAt_prePole μ γx hμ ht hH hv).1.comp
      (f := fun s ↦ (s,v)) (continuousAt_id.prodMk continuousAt_const)
  have hnear : ∀ᶠ s in 𝓝 t, 0 < s ∧ s^2 < H :=
    (eventually_gt_nhds ht).and ((continuousAt_id.pow 2).eventually_lt_const hH)
  change Tendsto U (𝓝 t) (𝓝 (U t))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨v,hbv,hvu⟩ := exists_between (max_lt hs.1.1 hb)
    have hv₀ := (le_max_left _ _).trans_lt hbv
    have hvp := hvu.trans hs.1.2
    filter_upwards [hnear,hP.eventually_const_lt hvp,
      (hq v ⟨hv₀,hvp⟩).eventually_lt_const (hcross.1 v ⟨hv₀,hvu⟩)] with s hs' hvp' hF
    have he := companionSchurCriticalPoint_spec hγx hγy hy hs'.1 hs'.2
    have hc := hatLimitEquation_crossing μ hμ hs'.1 hs'.2 hγx he.1 he.2
    apply ((le_max_right _ _).trans_lt hbv).trans
    rcases lt_trichotomy v (U s) with hv | heq | hv
    · exact hv
    · subst v
      exact (hF.ne he.2).elim
    · exact (hF.not_gt (hc.2 v ⟨hv,hvp'⟩)).elim
  · intro b hb
    obtain ⟨v,huv,hvb⟩ := exists_between (lt_min hb hs.1.2)
    have hvp := hvb.trans_le (min_le_right _ _)
    have hv₀ := hs.1.1.trans huv
    filter_upwards [hnear,hP.eventually_const_lt hvp,
      (hq v ⟨hv₀,hvp⟩).eventually_const_lt (hcross.2 v ⟨huv,hvp⟩)] with s hs' hvp' hF
    have he := companionSchurCriticalPoint_spec hγx hγy hy hs'.1 hs'.2
    have hc := hatLimitEquation_crossing μ hμ hs'.1 hs'.2 hγx he.1 he.2
    apply lt_of_lt_of_le ?_ (min_le_left b (p t))
    apply lt_trans ?_ hvb
    rcases lt_trichotomy (U s) v with hv | heq | hv
    · exact hv
    · subst v
      exact (hF.ne' he.2).elim
    · exact (hF.not_gt (hc.1 v ⟨hv₀,hv⟩)).elim

/-- The population shifted edge is continuous throughout the open interval
between zero and the square root of the upper hat endpoint. -/
theorem companionShiftedEdge_continuousOn {γx γy x y : ℝ} (hγx : 0 < γx)
    (hγy : 0 < γy) (hy : 0 < y) :
    ContinuousOn (companionShiftedEdge γx γy x y) (Ioo 0 (Real.sqrt (companionHatEdge γy y))) := by
  intro t ht
  have hH := (Real.lt_sqrt ht.1.le).mp ht.2
  have hs := companionSchurCriticalPoint_spec hγx hγy hy ht.1 hH
  have hμ := ridgeHatLaw_ae_mem (sq_nonneg _) hy (companionMarchenkoPastur_ae_mem γy hγy)
  have hu := companionSchurCriticalPoint_continuousAt_prePole hγx hγy hy ht.1 hH
  have hM := (hatLimitEquation_map_continuousAt_prePole _ γx hμ ht.1 hH hs.1).2
  exact ((continuousAt_id.mul continuousAt_const).add
    (hM.comp (f := fun s ↦ (s,companionSchurCriticalPoint γx γy y s))
      (continuousAt_id.prodMk hu))).continuousWithinAt

end Papers.arxiv_2612_50207
