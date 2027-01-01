/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.RunningTime

import Papers.arxiv_2608_30945.RAM.Bridge.Matching
import Papers.arxiv_2608_30945.RAM.Matching.HallSet
import Papers.arxiv_2608_30945.RAM.SafeEdge.Routine
import Papers.arxiv_2608_30945.RAM.Step.Bundle
import Papers.arxiv_2608_30945.RAM.Weighted.MainHarness
import Papers.arxiv_2608_30945.Witness.NonVacuity

/-!
# Proposition 5.9 on the word RAM

Instantiates `StepCallees` and `StepCalleesSpec` with the safe-edge removal callee
(`RAM.SafeEdge.safeEdgeCallee`) and the Hall-deficient set callee (`RAM.Matching.hallSetCallee`),
assembles the full `WeightedSubroutines` bundle (`weightedSubroutines`), and invokes
`RAM.Weighted.proposition_5_9_of_subroutines` to prove **Proposition 5.9**
(`Proposition59Statement`, `Statement/RunningTime.lean`).

Also proves `proposition59_nonvacuous`, witnessing that the input hypotheses of
`IsProposition59Program.runs` are simultaneously satisfiable on a non-degenerate weighted instance
for every word-width constant `k₀`.

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Step

open Cslib.WordRAM

/-- Concrete callee bundle combining the word-RAM safe-edge and Hall-deficient-set routines. -/
private def stepCallees (F : FlowOracle) : StepCallees where
  safeEdge := SafeEdge.safeEdgeCallee F
  hallSet := Matching.hallSetCallee F

/-- `stepCallees F` satisfies `StepCalleesSpec F`. -/
private theorem stepCallees_spec (F : FlowOracle) : StepCalleesSpec F (stepCallees F) where
  safeEdge_spec := SafeEdge.safeEdgeCalleeSpec F
  hallSet_spec := Matching.hallSetCallee_spec F
  matchingOracle_eq adj ps ts := by
    rw [flowMatchingOracle_def]
    rfl

/-- **Proposition 5.9** (Algorithm 4 running time on the word RAM): assuming Theorem 1.1 of
[BCKLPPSS23] (`MinCostFlow.MinCostFlowStatement`), a deterministic word-RAM program computes an
output of Algorithm 4 (`GLWeightedPartition`) on every valid positive-weight instance satisfying
the Flow-Essential Split-Assignment Condition in
`O(n k m^{2 + o(1)} + m (n k)^{1 + o(1)} log(n w_max) log n)` instructions. -/
theorem proposition_5_9 : Proposition59Statement :=
  Weighted.proposition_5_9_of_subroutines fun F =>
    ⟨weightedSubroutines F (stepCallees F),
      weightedSubroutines_isValid F (stepCallees F) (stepCallees_spec F)⟩

/-- Bundled witness that a weighted instance `I` and word size `w` satisfy all input hypotheses of
`IsProposition59Program.runs` for word-width constant `k₀`, with at least two terminals and
unequal non-terminal weights. -/
structure Proposition59InputWitness (k₀ : ℕ) (I : WeightedInstance) (w : ℕ) : Prop where
  /-- The weighted instance is well formed. -/
  isValid : I.IsValid
  /-- Every non-terminal has positive weight. -/
  hasPositiveWeights : HasPositiveWeights I
  /-- The Flow-Essential Split-Assignment Condition holds. -/
  split_assignment : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight
  /-- The word width satisfies `logWidth k₀ I.limbWords.length ≤ w`. -/
  width_le : logWidth k₀ I.limbWords.length ≤ w
  /-- Every word and the length of `I.limbWords` fit in `w`-bit words. -/
  inputFits : InputFits w I.limbWords
  /-- Non-degeneracy: two distinct non-terminals have different weights. -/
  exists_unequal_weights : ∃ u v, u ∉ I.terminalSet ∧ v ∉ I.terminalSet ∧ I.weight u ≠ I.weight v
  /-- Non-degeneracy: the instance has at least two terminals. -/
  two_le_terminals : 2 ≤ I.terminals.length

/-- Non-vacuity witness for Proposition 5.9: for every word-width constant `k₀`, there exist a
non-degenerate weighted instance `I` and word size `w` meeting all hypotheses of
`IsProposition59Program.runs`. -/
theorem proposition59_nonvacuous (k₀ : ℕ) :
    ∃ I w, Proposition59InputWitness k₀ I w := by
  obtain ⟨I, hval, hpos, huneq, hsplit, ⟨_, _, _, _, t₁, ht₁, t₂, ht₂, hne, _, _⟩, _⟩ :=
    theorem4_nonvacuous
  let w : ℕ := max (logWidth k₀ I.limbWords.length) (I.limbWords.length + I.limbWords.sum)
  have hfit : InputFits w I.limbWords := by
    refine ⟨(fits_self w).of_le (le_trans (Nat.le_add_right _ _) (le_max_right _ _)), ?_⟩
    intro v hv
    exact (fits_self w).of_le
      (le_trans (le_trans (List.le_sum_of_mem hv) (Nat.le_add_left _ _)) (le_max_right _ _))
  have htwo : 2 ≤ I.terminals.length := by
    have hcard : 2 ≤ I.terminalSet.card :=
      Finset.one_lt_card.mpr ⟨t₁, ht₁, t₂, ht₂, hne⟩
    have hle : I.terminalSet.card ≤ I.terminals.toFinset.card :=
      Finset.card_le_card_of_injOn (fun v : Fin I.n => (v : ℕ))
        (fun v hv => List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h => Fin.ext h)
    have hle2 : I.terminals.toFinset.card ≤ I.terminals.length := List.toFinset_card_le _
    omega
  exact ⟨I, w, ⟨hval, hpos, hsplit, le_max_left _ _, hfit, huneq, htwo⟩⟩

end Papers.arxiv_2608_30945.RAM.Step

end
