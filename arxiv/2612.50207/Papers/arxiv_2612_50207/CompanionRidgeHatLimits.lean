/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionMarchenkoPastur
public import Papers.arxiv_2612_50207.RidgeHatGramLimits
public import Papers.arxiv_2612_50207.RidgeHatLawSupport
import Mathlib.Tactic

/-! # The companion Marchenko–Pastur limit for the two ridge hat spectra -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    {N q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (R : ∀ n, Fin (N n) → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (m : ∀ n, EuclideanSpace ℝ (Fin (q n))) (y : ℕ → ℝ) (hy : ∀ n, 0 < y n)
    {γy y₀ : ℝ}

/-- From the two Gram limits for each centering, the largest hat eigenvalue tends to
`b/(b+y₀)` and the empirical hat law tends to the image of the companion law. Both
conclusions are in probability. Each Gram matrix and empirical law uses divisor `N n`. -/
theorem ridgeHatSpectralLimits_companionMarchenkoPastur (hγy : 0 < γy) (hy₀ : 0 < y₀)
    (hlim : Tendsto y atTop (𝓝 y₀)) :
    let Y := fun (c : Bool) n (ω : Ω n) ↦ ccaAnalysisRows (R n) (m n) c ω
    let b := (1 + Real.sqrt γy)^2
    let ν := companionMarchenkoPastur γy
    let μ := ν.map (fun s : ℝ ↦ s/(s+y₀))
    (∀ c, TendsToZeroInProbability P (fun n ω ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n ω) j) - b)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n ω) j) - ∫ s, f s ∂ν)) →
    (∀ c, TendsToZeroInProbability P (fun n ω ↦
      (⨆ j, ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n ω) j) - b/(b+y₀))) ∧
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n ω) j) -
        ∫ h, f h ∂μ)) := by
  intro Y b ν μ hmax hweak
  constructor
  · intro c
    exact ridgeHatMax_tendsInProbability_of_gram P hn (Y c) y hy hy₀ (sq_nonneg _) hlim (hmax c)
  · intro c
    exact ridgeHatWeak_tendsInProbability_of_gram P hn (Y c) y hy hy₀ hlim ν
      ((companionMarchenkoPastur_ae_mem γy hγy).mono fun _ hs ↦ hs.1) (hweak c)

/-- Substituting the transformed Gram limits in the conditional-edge theorem leaves
the interior population equation and its zero as explicit scalar hypotheses. -/
theorem ridgeHatConditionalEdge_of_companionGramLimits (hγy : 0 < γy) (hy₀ : 0 < y₀)
    (hlim : Tendsto y atTop (𝓝 y₀)) (p : ℕ → ℕ) (hp : ∀ᶠ n in atTop, 0 < p n)
    (x : ℕ → ℝ) {γx x₀ t u : ℝ} (hγx : 0 < γx) (hx₀ : 0 < x₀)
    (hγ : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 γx)) (hx : Tendsto x atTop (𝓝 x₀))
    (ht : 0 < t) :
    let Y := fun (c : Bool) n (ω : Ω n) ↦ ccaAnalysisRows (R n) (m n) c ω
    let b := (1 + Real.sqrt γy)^2
    let ν := companionMarchenkoPastur γy
    let μ := ν.map (fun s : ℝ ↦ s/(s+y₀))
    let H := b/(b+y₀)
    (∀ c, TendsToZeroInProbability P (fun n ω ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n ω) j) - b)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n ω) j) - ∫ s, f s ∂ν)) →
    t^2 < H → u ∈ Ioo 0 (t/(H-t^2)) → hatLimitEquation μ t u = γx →
    t*x₀ + hatLimitMap μ γx t u = 0 →
    ∀ c, TendsToZeroInProbability P (fun n ω ↦
      ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω) - t) := by
  intro Y b ν μ H hmax hweak htH hu hroot hzero c
  obtain ⟨hM, hW⟩ := ridgeHatSpectralLimits_companionMarchenkoPastur
    P hn R m y hy hγy hy₀ hlim hmax hweak
  have hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy₀ (companionMarchenkoPastur_ae_mem γy hγy)
  exact (ridgeHatConditionalEdge_tendsInProbability P N p q hn hp x y hy R m μ
    ht htH hγx hx₀ hu hγ hx hs hroot hzero hM hW c).2.2

end Papers.arxiv_2612_50207
