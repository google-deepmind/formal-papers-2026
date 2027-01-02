/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NormalizedTraceBounds
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # Entrywise convergence of the two-dimensional signal Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

/-- If all four entries of the signal Schur complement converge in probability,
then its operator norm distance to the limit tends to zero in probability. -/
theorem signalSchurNormLimit_of_entries {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (A : ∀ n, Ω n → Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i j, TendsToZeroInProbability P (fun n ω ↦ A n ω i j - M i j)) :
    TendsToZeroInProbability P (fun n ω ↦ ‖A n ω - M‖) := by
  classical
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let bad (k : Fin 2 × Fin 2) n := {ω : Ω n | δ ≤ |A n ω k.1 k.2 - M k.1 k.2|}
  have hs : Tendsto (fun n ↦ ∑ k, P n (bad k n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun (k : Fin 2 × Fin 2) _ ↦ h k.1 k.2 δ hδ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (P n) (fun k ↦ bad k n))
  intro ω hω
  rw [mem_iUnion]
  by_contra! hn
  have he := two_opNorm_le_of_entries (A n ω - M) hδ.le
    (fun i j ↦ (lt_of_not_ge (hn (i,j))).le)
  change ε ≤ |‖A n ω - M‖| at hω
  rw [abs_of_nonneg (norm_nonneg _)] at hω
  dsimp [δ] at he
  linarith

end Papers.arxiv_2612_50207
