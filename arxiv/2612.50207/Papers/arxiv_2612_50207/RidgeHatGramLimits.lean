/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GramRidgeWeakTransfer
public import Papers.arxiv_2612_50207.RidgeHatSpectrumMap
public import Papers.arxiv_2612_50207.HatSpectralEdgeProbability
public import Papers.arxiv_2612_50207.WeakBulkScalarCompact
import Mathlib.Tactic

/-! # Transferring Gram spectral limits to a ridge hat matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Convergence of the largest Gram eigenvalue transfers to the largest hat eigenvalue
as the second-view penalty tends to a positive limit. -/
theorem ridgeHatMax_tendsInProbability_of_gram (P : ∀ n, Measure (Ω n)) {N q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (Y : ∀ n, Ω n → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (y : ℕ → ℝ) (hy : ∀ n, 0 < y n) {y₀ b : ℝ} (hy₀ : 0 < y₀) (hb : 0 ≤ b)
    (hlim : Tendsto y atTop (𝓝 y₀))
    (hmax : TendsToZeroInProbability P (fun n ω ↦ (⨆ j, rowGramSpectrum (N n) (Y n ω) j) - b)) :
    TendsToZeroInProbability P (fun n ω ↦
      (⨆ j, ridgeHatSpectrum (hn n) (y n) (hy n) (Y n ω) j) - b/(b+y₀)) := by
  let S (n : ℕ) (ω : Ω n) := ⨆ j, rowGramSpectrum (N n) (Y n ω) j
  have hS := (tendsto_asymptoticEventFilter P S b).mpr hmax
  have hpen := hlim.comp (eventFilter_tendsto_sampleIndex P)
  have hval := hS.div (hS.add hpen) (add_pos_of_nonneg_of_pos hb hy₀).ne'
  have ht : TendsToZeroInProbability P (fun n ω ↦ S n ω / (S n ω + y n) - b/(b+y₀)) :=
    (tendsto_asymptoticEventFilter P (fun n ω ↦ S n ω / (S n ω + y n)) _).mp hval
  simpa only [ridgeHatSpectrum_max_eq, S] using ht

/-- Weak convergence of the observation Gram spectrum in probability gives the
pushforward limit of the hat spectrum, also for a changing positive ridge penalty. -/
theorem ridgeHatWeak_tendsInProbability_of_gram (P : ∀ n, Measure (Ω n)) {N q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (Y : ∀ n, Ω n → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (y : ℕ → ℝ) (hy : ∀ n, 0 < y n) {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hlim : Tendsto y atTop (𝓝 y₀)) (ν : Measure ℝ)
    (hsν : ∀ᵐ z ∂ν, 0 ≤ z)
    (hweak : ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y n ω) j) - ∫ z, f z ∂ν)) :
    ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (ridgeHatSpectrum (hn n) (y n) (hy n) (Y n ω) j) -
        ∫ z, f z ∂(ν.map (fun s : ℝ ↦ s/(s+y₀)))) := by
  let L := asymptoticEventFilter P
  let I (d : Σ n, Ω n) := d.1
  let S (d : Σ n, Ω n) := rowGramSpectrum (N d.1) (Y d.1 d.2)
  have hS : HasWeakHatLimit L (N ∘ I) S ν := fun f ↦
    (tendsto_asymptoticEventFilter P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y n ω) j)) _).mpr (hweak f)
  have hnn : ∀ᶠ d in L, ∀ j, 0 ≤ S d j := .of_forall fun d j ↦
    (rowGram_posSemidef (N d.1) (Y d.1 d.2)).eigenvalues_nonneg j
  have hw := hasWeakHatLimit_ridgeTransform L (N ∘ I) S (y ∘ I) ν hy₀
    (hlim.comp (eventFilter_tendsto_sampleIndex P)) (.of_forall fun d ↦ hn (I d)) hnn hsν hS
  intro f
  simp only [ridgeHatSpectrum_eq_rowGram]
  exact (tendsto_asymptoticEventFilter P (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ j,
    f (rowGramSpectrum (N n) (Y n ω) j / (rowGramSpectrum (N n) (Y n ω) j + y n))) _).mp (hw f)

end Papers.arxiv_2612_50207
