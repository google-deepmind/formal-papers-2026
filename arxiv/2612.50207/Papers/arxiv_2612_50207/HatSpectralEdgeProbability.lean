/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatSpectralEdgeLimit
public import Papers.arxiv_2612_50207.MeasurableRidgeHatEdge
public import Papers.arxiv_2612_50207.WeakBulkScalarCompact
import Mathlib.Tactic

/-! # Convergence in probability of the conditional Schur edge for both centerings -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

theorem eventFilter_tendsto_sampleIndex {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) :
    Tendsto (fun d : Σ n, Ω n ↦ d.1) (asymptoticEventFilter P) atTop := by
  apply tendsto_atTop.2
  intro k
  change Tendsto (fun n ↦ P n {ω | ¬ k ≤ n}) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [hn]

/-- Maximal eigenvalue convergence and weak convergence of the empirical ridge hat spectrum
identify the random conditional edge. Both known-mean residuals and sample centering use the
same divisor. The spectral limits and the two population equations are explicit hypotheses. -/
theorem ridgeHatConditionalEdge_tendsInProbability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (N p q : ℕ → ℕ) (hn : ∀ n, 0 < N n)
    (hp : ∀ᶠ n in atTop, 0 < p n) (x y : ℕ → ℝ) (hy : ∀ n, 0 < y n)
    (R : ∀ n, Fin (N n) → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (m : ∀ n, EuclideanSpace ℝ (Fin (q n))) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ H t u x₀ : ℝ} (ht : 0 < t) (hH : t^2 < H) (hγ₀ : 0 < γ) (hx₀ : 0 < x₀)
    (hu : u ∈ Ioo 0 (t / (H - t^2)))
    (hγ : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 γ)) (hx : Tendsto x atTop (𝓝 x₀))
    (hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (hroot : hatLimitEquation μ t u = γ)
    (hzero : t*x₀ + hatLimitMap μ γ t u = 0) :
    let Y (c : Bool) (n : ℕ) := ccaAnalysisRows (R n) (m n) c
    let h (c : Bool) (n : ℕ) (ω : Ω n) := ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n ω)
    (∀ c, TendsToZeroInProbability P (fun n ω ↦ (⨆ j, h c n ω j) - H)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (h c n ω j) - ∫ s, f s ∂μ)) →
    ∀ c, TendsToZeroInProbability P (fun n ω ↦ finiteSchurCriticalPoint (p n) (h c n ω) t - u) ∧
      TendsToZeroInProbability P (fun n ω ↦ finiteShiftedEdge (p n) (x n) (h c n ω) t) ∧
      TendsToZeroInProbability P (fun n ω ↦
        ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω) - t) := by
  intro Y h hmax htests c
  let L := asymptoticEventFilter P
  let I (d : Σ n, Ω n) := d.1
  let k (d : Σ n, Ω n) := h c d.1 d.2
  have hI : Tendsto I L atTop := eventFilter_tendsto_sampleIndex P
  have hmax' : Tendsto (fun d ↦ ⨆ j, k d j) L (𝓝 H) :=
    (tendsto_asymptoticEventFilter P (fun n ω ↦ ⨆ j, h c n ω j) H).mpr (hmax c)
  have hdim : ∀ᶠ d in L, 0 < N (I d) ∧ 0 < p (I d) :=
    (hI.eventually hp).mono (fun d hd ↦ ⟨hn (I d), hd⟩)
  have hnn : ∀ᶠ d in L, ∀ j, 0 ≤ k d j := .of_forall fun d ↦
    ridgeHatSpectrum_nonneg (hn (I d)) (y (I d)) (hy (I d)) (Y c (I d) d.2)
  have hw : HasWeakHatLimit L (N ∘ I) k μ := fun f ↦
    (tendsto_asymptoticEventFilter P (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ j, f (h c n ω j))
      (∫ s, f s ∂μ)).mpr (htests c f)
  obtain ⟨h₁, h₂, h₃⟩ := hatSpectral_edge_tendsto L (N ∘ I) (p ∘ I) k (x ∘ I) μ
    ht hH hγ₀ hx₀ hu hmax' hdim (hγ.comp hI) (hx.comp hI) hnn hs hw hroot hzero
  refine ⟨(tendsto_asymptoticEventFilter P
    (fun n ω ↦ finiteSchurCriticalPoint (p n) (h c n ω) t) u).mp h₁, ?_,
    (tendsto_asymptoticEventFilter P
      (fun n ω ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)) t).mp h₃⟩
  simpa only [sub_zero] using (tendsto_asymptoticEventFilter P
    (fun n ω ↦ finiteShiftedEdge (p n) (x n) (h c n ω) t) 0).mp h₂

end Papers.arxiv_2612_50207
