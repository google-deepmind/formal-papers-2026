/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TracePairProbability
import Mathlib.Tactic

/-! # Convergence in probability from finitely many trace comparisons -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter MeasureTheory Set
open scoped Topology

/-- Suppose that on events of probability tending to one, any prescribed accuracy
for a statistic follows from finitely many comparisons at fixed positive tolerances.
If each comparison error tends to zero in probability, so does the statistic.
The observations may have a different sample space for each sample size. -/
theorem tendsToZeroInProbability_of_finite_tests {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {ι : Type*} (P : ∀ n, Measure (Ω n))
    (Y : ∀ n, Ω n → ℝ) (X : ι → ∀ n, Ω n → ℝ) (a : ι → ℝ)
    (G : ∀ n, Set (Ω n)) (hG : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0))
    (ha : ∀ i, 0 < a i) (hX : ∀ i, TendsToZeroInProbability P (X i))
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ U : Finset ι, ∀ᶠ n in atTop,
      ∀ ω ∈ G n, (∀ i ∈ U, |X i n ω| < a i) → |Y n ω| < ε) :
    TendsToZeroInProbability P Y := by
  classical
  intro ε hε
  obtain ⟨U, hU⟩ := hclose ε hε
  let bad (i : ι) (n : ℕ) := {ω : Ω n | a i ≤ |X i n ω|}
  have hsum : Tendsto (fun n ↦ ∑ i ∈ U, P n (bad i n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum U fun i _ ↦ hX i (a i) (ha i))
  have htail := hG.add hsum
  rw [zero_add] at htail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hU] with n hn
  apply (measure_mono (t := (G n)ᶜ ∪ ⋃ i ∈ U, bad i n) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le U _)))
  intro ω hω
  by_cases hg : ω ∈ G n
  · right
    by_contra h
    apply (not_lt_of_ge hω) (hn ω hg ?_)
    intro i hi
    apply lt_of_not_ge
    intro hbad
    exact h (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hbad⟩⟩)
  · exact Or.inl hg

end Papers.arxiv_2612_50207.SphericalDesign
