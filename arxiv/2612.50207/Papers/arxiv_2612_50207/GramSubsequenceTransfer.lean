/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.Analysis.PSeries
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # Removing sample-size restrictions from the Gaussian Gram limits

The almost-sure Marchenko–Pastur law uses summability of the inverse squared sample sizes.
For convergence in probability it suffices to apply that law along increasing subsequences.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Filter MeasureTheory
open scoped Topology

/-- Along strictly increasing integer sample sizes the inverse squares form a subseries
of the convergent series of inverse squares of natural numbers. -/
theorem summable_inv_sq_of_strictMono {N : ℕ → ℕ} (hN : StrictMono N) :
    Summable (fun k ↦ ((N k : ℝ) ^ 2)⁻¹) :=
  (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective hN.injective

/-- To prove convergence in probability on any diverging sample-size schedule, it suffices
to prove it along subsequences with strictly increasing sample sizes and summable inverse
squares. An eventual condition, such as positivity of the contrast dimension, may be assumed
at every index of these subsequences. The sample spaces and their laws may vary. -/
theorem tendsToZeroInProbability_of_strictMono_sampleSize
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
    {X : ∀ k, Ω k → ℝ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {P : ℕ → Prop} (hP : ∀ᶠ k in atTop, P k)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → StrictMono (N ∘ φ) →
      Summable (fun k ↦ ((N (φ k) : ℝ) ^ 2)⁻¹) → (∀ k, P (φ k)) →
      TendsToZeroInProbability (fun k ↦ μ (φ k)) (fun k ↦ X (φ k))) :
    TendsToZeroInProbability μ X := by
  intro t ht
  by_contra h
  obtain ⟨s, hs, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨φ, hφ, H⟩ := extraction_of_frequently_atTop (hbad.and_eventually hP)
  obtain ⟨ψ, hψ, hNψ⟩ := strictMono_subseq_of_tendsto_atTop (hN.comp hφ.tendsto_atTop)
  have hlim := hsub (φ ∘ ψ) (hφ.comp hψ) hNψ (summable_inv_sq_of_strictMono hNψ)
    (fun k ↦ (H (ψ k)).2) t ht
  obtain ⟨k, hk⟩ := (hlim.eventually_mem hs).exists
  exact (H (ψ k)).1 hk

end Papers.arxiv_2612_50207
