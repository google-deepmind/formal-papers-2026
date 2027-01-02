/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionHatCriticalPoint
public import Papers.arxiv_2612_50207.CompanionRidgeHatLimits
public import Papers.arxiv_2612_50207.HatSpectralEdgeProbability
public import Papers.arxiv_2612_50207.WeakBulkScalarCompact

/-! # Limits at the companion-law critical point -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- For both centering conventions, the Gram spectral limits determine the critical
point and the shifted edge at every fixed interior level. When the limiting shifted
edge is zero and the first-view penalty has a positive limit, the finite conditional
edge converges to that level. -/
theorem ridgeHatCriticalPointLimits_of_companionGramLimits {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    {N q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (R : ∀ n, Fin (N n) → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (m : ∀ n, EuclideanSpace ℝ (Fin (q n))) (y : ℕ → ℝ) (hy : ∀ n, 0 < y n)
    {γy y₀ : ℝ} (hγy : 0 < γy) (hy₀ : 0 < y₀) (hyLim : Tendsto y atTop (𝓝 y₀))
    (p : ℕ → ℕ) (hp : ∀ᶠ n in atTop, 0 < p n) (x : ℕ → ℝ) {γx x₀ t : ℝ}
    (hγx : 0 < γx) (hγ : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 γx))
    (hx : Tendsto x atTop (𝓝 x₀)) (ht : 0 < t) (hH : t^2 < companionHatEdge γy y₀) :
    let Y := fun (c : Bool) n (ω : Ω n) ↦ ccaAnalysisRows (R n) (m n) c ω
    let h := fun (c : Bool) n (ω : Ω n) ↦ ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n ω)
    let u := companionSchurCriticalPoint γx γy y₀ t
    let V := t*x₀ + hatLimitMap (companionHatLaw γy y₀) γx t u
    (∀ c, TendsToZeroInProbability P (fun n ω ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n ω) j) - (1+Real.sqrt γy)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n ω) j) -
        ∫ s, f s ∂(companionMarchenkoPastur γy))) →
    ∀ c, TendsToZeroInProbability P (fun n ω ↦ finiteSchurCriticalPoint (p n) (h c n ω) t - u) ∧
      TendsToZeroInProbability P (fun n ω ↦ finiteShiftedEdge (p n) (x n) (h c n ω) t - V) ∧
      (0 < x₀ → V = 0 → TendsToZeroInProbability P (fun n ω ↦
        ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω) - t)) := by
  intro Y h u V hmax htests c
  let μ := companionHatLaw γy y₀
  let H := companionHatEdge γy y₀
  let L := asymptoticEventFilter P
  let I (d : Σ n, Ω n) := d.1
  let k (d : Σ n, Ω n) := h c d.1 d.2
  have spec := companionSchurCriticalPoint_spec hγx hγy hy₀ ht hH
  obtain ⟨hM,hW⟩ := ridgeHatSpectralLimits_companionMarchenkoPastur
    P hn R m y hy hγy hy₀ hyLim hmax htests
  have hI : Tendsto I L atTop := eventFilter_tendsto_sampleIndex P
  have hM' : Tendsto (fun d ↦ ⨆ j, k d j) L (𝓝 H) :=
    (tendsto_asymptoticEventFilter P (fun n ω ↦ ⨆ j, h c n ω j) H).mpr (hM c)
  have hdim : ∀ᶠ d in L, 0 < N (I d) ∧ 0 < p (I d) :=
    (hI.eventually hp).mono fun d hd ↦ ⟨hn (I d),hd⟩
  have hnn : ∀ᶠ d in L, ∀ j, 0 ≤ k d j := .of_forall fun d ↦
    ridgeHatSpectrum_nonneg (hn (I d)) (y (I d)) (hy (I d)) (Y c (I d) d.2)
  have hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy₀ (companionMarchenkoPastur_ae_mem γy hγy)
  have hw : HasWeakHatLimit L (N ∘ I) k μ := fun f ↦
    (tendsto_asymptoticEventFilter P (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ j, f (h c n ω j))
      (∫ s, f s ∂μ)).mpr (hW c f)
  obtain ⟨h₁,h₂⟩ := hatSpectral_fixedLevel_tendsto L (N ∘ I) (p ∘ I) k (x ∘ I) μ
    ht hH hγx spec.1 hM' hdim (hγ.comp hI) (hx.comp hI) hnn hs hw spec.2
  refine ⟨(tendsto_asymptoticEventFilter P
    (fun n ω ↦ finiteSchurCriticalPoint (p n) (h c n ω) t) u).mp h₁,
    (tendsto_asymptoticEventFilter P
    (fun n ω ↦ finiteShiftedEdge (p n) (x n) (h c n ω) t) V).mp h₂, ?_⟩
  intro hx₀ hzero
  change Tendsto _ _ (𝓝 V) at h₂
  rw [hzero] at h₂
  exact (tendsto_asymptoticEventFilter P
    (fun n ω ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)) t).mp
    (finiteConditionalEdge_tendsto_of_residual L (N ∘ I) (p ∘ I) k (x ∘ I)
      ht hH hx₀ hM' hdim (hx.comp hI) hnn h₂)

end Papers.arxiv_2612_50207
