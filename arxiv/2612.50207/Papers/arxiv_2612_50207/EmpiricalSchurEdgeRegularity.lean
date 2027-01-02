/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DysonConditionalEdge
public import Papers.arxiv_2612_50207.FiniteSchurFirstPole
public import Papers.arxiv_2612_50207.HatMovingCriticalPoint
public import Papers.arxiv_2612_50207.HatMovingCurvature
public import Papers.arxiv_2612_50207.HatSpectralEdgeProbability
public import Papers.arxiv_2612_50207.WeakBulkScalarCompact

/-! # Pole distance and curvature at the empirical conditional edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction

/-- Along convergent positive penalty sequences, the first-pole distance and the signed
curvature at the empirical center converge in probability to their population values.
One deterministic lower bound works for both distances and both absolute curvatures
on a common event. The two one-view Gram spectral limits are explicit inputs. -/
theorem ridgeHatConditionalEdge_poleDistance_curvature {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    {N q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (R : ∀ n, Fin (N n) → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (m : ∀ n, EuclideanSpace ℝ (Fin (q n))) (y : ℕ → ℝ) (hy : ∀ n, 0 < y n)
    {γy y₀ : ℝ} (hγy : 0 < γy) (hy₀ : 0 < y₀) (hyLim : Tendsto y atTop (𝓝 y₀))
    (p : ℕ → ℕ) (hp : ∀ᶠ n in atTop, 0 < p n) (x : ℕ → ℝ) {γx x₀ : ℝ}
    (hγx : 0 < γx) (hγ : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 γx))
    (hx₀ : 0 < x₀) (hx : Tendsto x atTop (𝓝 x₀)) :
    let Y := fun (c : Bool) n (ω : Ω n) ↦ ccaAnalysisRows (R n) (m n) c ω
    let h := fun c n (ω : Ω n) ↦ ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n ω)
    let T := fun c n (ω : Ω n) ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
    let U := fun c n (ω : Ω n) ↦ finiteSchurCriticalPoint (p n) (h c n ω) (T c n ω)
    let D := fun c n (ω : Ω n) ↦ finiteSchurFirstPole (h c n ω) (T c n ω) - U c n ω
    let K := fun c n (ω : Ω n) ↦ deriv (deriv (finiteEdgeMap ((p n : ℝ)/N n)
      (finiteSchurWeights (h c n ω) (T c n ω)))) (U c n ω)
    let e := (SphericalDesign.candidateEdgeValues γx γy (x₀,y₀)).1
    let u := companionSchurCriticalPoint γx γy y₀ e
    let d := e/(companionHatEdge γy y₀-e^2) - u
    let κ := deriv (deriv (hatLimitMap (companionHatLaw γy y₀) γx e)) u
    (∀ c, TendsToZeroInProbability P (fun n ω ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n ω) j) - (1+Real.sqrt γy)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n ω) j) -
        ∫ s, f s ∂(companionMarchenkoPastur γy))) →
    0 < d ∧ κ < 0 ∧
    (∀ c, TendsToZeroInProbability P (fun n ω ↦ D c n ω - d) ∧
      TendsToZeroInProbability P (fun n ω ↦ K c n ω - κ)) ∧
    ∃ δ > (0 : ℝ), Tendsto (fun n ↦ P n {ω | ¬ ∀ c,
      T c n ω ∈ Ioo 0 (Real.sqrt (⨆ j, h c n ω j)) ∧
      δ < D c n ω ∧ K c n ω < 0 ∧ δ < |K c n ω|}) atTop (𝓝 0) := by
  intro Y h T U D K e u d κ hmax hweak
  let μ := companionHatLaw γy y₀
  let H := companionHatEdge γy y₀
  let L := asymptoticEventFilter P
  let I (a : Σ n, Ω n) := a.1
  have hI : Tendsto I L atTop := eventFilter_tendsto_sampleIndex P
  have hdim : ∀ᶠ a in L, 0 < N (I a) ∧ 0 < p (I a) :=
    (hI.eventually hp).mono fun a ha ↦ ⟨hn (I a),ha⟩
  have hedge := (SphericalDesign.candidateEdge_shiftedEdge_spec hγx hγy hx₀ hy₀).1
  have he : 0 < e := hedge.1
  have hH : e^2 < H := (Real.lt_sqrt he.le).mp hedge.2
  obtain ⟨hu, heq⟩ := companionSchurCriticalPoint_spec hγx hγy hy₀ he hH
  have hd : 0 < d := sub_pos.mpr hu.2
  have hκ : κ < 0 := companionHatMap_curvature_neg hγx hγy hy₀ he hH
  have hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy₀ (companionMarchenkoPastur_ae_mem γy hγy)
  obtain ⟨hM,hW⟩ := ridgeHatSpectralLimits_companionMarchenkoPastur
    P hn R m y hy hγy hy₀ hyLim hmax hweak
  have hT := ridgeHatConditionalEdge_tendsTo_companionConditionalEdge P hn R m y hy hγy hy₀ hyLim
    p hp x hγx hγ hx₀ hx hmax hweak
  rw [SphericalDesign.companionConditionalEdge_eq_candidateEdge hγx hγy hx₀ hy₀] at hT
  have hlim (c : Bool) :
      Tendsto (fun a : Σ n, Ω n ↦ D c a.1 a.2) L (𝓝 d) ∧
      Tendsto (fun a : Σ n, Ω n ↦ K c a.1 a.2) L (𝓝 κ) ∧
      ∀ᶠ a : Σ n, Ω n in L, T c a.1 a.2 ∈ Ioo 0 (Real.sqrt (⨆ j, h c a.1 a.2 j)) := by
    let k (a : Σ n, Ω n) := h c a.1 a.2
    let t (a : Σ n, Ω n) := T c a.1 a.2
    have ht : Tendsto t L (𝓝 e) := (tendsto_asymptoticEventFilter P (T c) e).mpr (hT c)
    have hm : Tendsto (fun a ↦ ⨆ j, k a j) L (𝓝 H) :=
      (tendsto_asymptoticEventFilter P (fun n ω ↦ ⨆ j, h c n ω j) H).mpr (hM c)
    have hw : HasWeakHatLimit L (N ∘ I) k μ := fun f ↦
      (tendsto_asymptoticEventFilter P (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ j, f (h c n ω j))
        (∫ s, f s ∂μ)).mpr (hW c f)
    have hnn : ∀ᶠ a in L, ∀ j, 0 ≤ k a j := .of_forall fun a ↦
      ridgeHatSpectrum_nonneg (hn (I a)) (y (I a)) (hy (I a)) (Y c (I a) a.2)
    have hU := finiteSchurCriticalPoint_tendsto_moving L (N ∘ I) (p ∘ I) k t μ he hH hγx hu
      ht hm hdim (hγ.comp hI) hnn hs hw heq
    refine ⟨(finiteSchurFirstPole_tendsto (N := N ∘ I) k ht hm hH).sub hU, ?_, ?_⟩
    · exact (hatSpectral_selected_curvature_tendsto L (N ∘ I) (p ∘ I) k t μ ht hU
        he hH hγx hu hm hdim hnn hs hw heq).1
    · filter_upwards [ht.eventually_const_lt he,(ht.pow 2).eventually_lt hm hH] with a hta ha
      exact ⟨hta,(Real.lt_sqrt hta.le).mpr ha⟩
  let δ := min d (-κ)/2
  have hmin : 0 < min d (-κ) := lt_min hd (neg_pos.mpr hκ)
  have hδd := (half_lt_self hmin).trans_le (min_le_left d (-κ))
  have hδk := (half_lt_self hmin).trans_le (min_le_right d (-κ))
  refine ⟨hd,hκ,fun c ↦ ⟨(tendsto_asymptoticEventFilter P (D c) d).mp (hlim c).1,
    (tendsto_asymptoticEventFilter P (K c) κ).mp (hlim c).2.1⟩,δ,half_pos hmin,?_⟩
  change ∀ᶠ a : Σ n, Ω n in L, ∀ c, T c a.1 a.2 ∈ Ioo 0 (Real.sqrt (⨆ j, h c a.1 a.2 j)) ∧
    δ < D c a.1 a.2 ∧ K c a.1 a.2 < 0 ∧ δ < |K c a.1 a.2|
  apply eventually_all.mpr
  intro c
  obtain ⟨hD,hK,hdom⟩ := hlim c
  filter_upwards [hdom,hD.eventually_const_lt hδd,hK.eventually_lt_const hκ,
    hK.neg.eventually_const_lt hδk] with a ha hd' hk' hb
  exact ⟨ha,hd',hk',(abs_of_neg hk').symm ▸ hb⟩

end Papers.arxiv_2612_50207
