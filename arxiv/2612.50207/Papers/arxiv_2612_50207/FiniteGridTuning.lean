/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-! # Tuning on a fixed finite subset of a search set -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

/-- Uniform consistency on the search set implies consistent estimation after selection on
a finite grid. An approximate maximizer has vanishing regret relative to the best fitted
population performance on that same grid. Both maxima allow ties. -/
theorem finiteGrid_criterion_tuning {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) {K : Type*} (G : Finset K) (hne : G.Nonempty)
    (estimate target : ∀ n, Ω n → K → ℝ) (chosen : ∀ n, Ω n → ↥G)
    (hest : ∀ n ω k, estimate n ω k ∈ Icc 0 1) (htar : ∀ n ω k, target n ω k ∈ Icc 0 1)
    (hunif : TendsToZeroInProbability P (fun n ω ↦ uniformError (estimate n ω) (target n ω))) :
    TendsToZeroInProbability P (fun n ω ↦
      estimate n ω (chosen n ω).val - target n ω (chosen n ω).val) ∧
    ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability P ε →
      (∀ n, ∀ᵐ ω ∂P n, G.sup' hne (estimate n ω) - ε n ω ≤ estimate n ω (chosen n ω).val) →
      TendsToZeroInProbability P (fun n ω ↦ G.sup' hne (target n ω) - target n ω (chosen n ω).val) := by
  classical
  have : Nonempty ↥G := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hmax (f : K → ℝ) : (⨆ z : ↥G, f z.val) = G.sup' hne f := by
    apply le_antisymm (ciSup_le fun z ↦ Finset.le_sup' f z.property)
    apply Finset.sup'_le hne f
    intro k hk
    exact le_ciSup (f := fun z : ↥G ↦ f z.val) (finite_range _).bddAbove ⟨k, hk⟩
  have hgrid : TendsToZeroInProbability P (fun n ω ↦
      uniformError (fun z : ↥G ↦ estimate n ω z.val) (fun z ↦ target n ω z.val)) := by
    intro t ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hunif t ht)
      (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hω
    let err (k : K) := |estimate n ω k - target n ω k|
    have hb : BddAbove (range err) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      obtain ⟨hl, hu⟩ := hest n ω k
      obtain ⟨hl', hu'⟩ := htar n ω k
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hn : 0 ≤ ⨆ z : ↥G, err z.val := (abs_nonneg _).trans
      (le_ciSup (f := fun z : ↥G ↦ err z.val) (finite_range _).bddAbove (chosen n ω))
    change t ≤ |⨆ z : ↥G, err z.val| at hω
    change t ≤ |⨆ k, err k|
    rw [abs_of_nonneg hn] at hω
    exact hω.trans ((ciSup_le fun z : ↥G ↦ le_ciSup hb z.val).trans (le_abs_self _))
  have h := unitInterval_criterion_tuning P (fun n ω (z : ↥G) ↦ estimate n ω z.val)
    (fun n ω (z : ↥G) ↦ target n ω z.val) chosen (fun n ω z ↦ hest n ω z.val)
    (fun n ω z ↦ htar n ω z.val) hgrid
  refine ⟨h.1, ?_⟩
  intro ε hε hchoice
  have hr := (h.2 ε hε (by simpa only [hmax] using hchoice)).2.1
  simpa only [tuningRegret, hmax] using hr

end Papers.arxiv_2612_50207
