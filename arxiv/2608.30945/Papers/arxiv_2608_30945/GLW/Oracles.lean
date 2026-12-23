/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.Bridge.Normalize
public import Papers.arxiv_2608_30945.Flow.Matching

/-!
# Oracle specifications for `GLWeightedPartition`

Defines `IsMatchingOracle` for an arbitrary saturating-matching oracle
`Algorithm.MatchingOracle` (paired with `IsSplitAssignmentOracle` from
`Papers.arxiv_2608_30945.Assign.MinCostSplit`), proves basic derived lemmas (`isSome_iff`,
`eq_none_iff`, `nil_isSome`), and proves that `Algorithm.terminalMatching` satisfies
`IsMatchingOracle`.

These specifications decouple the correctness proof of Algorithm 4 (`GLWeightedPartition`) from
the particular flow algorithm used to find matchings and minimum-cost split-assignments.
-/

public section

namespace Papers.arxiv_2608_30945

/-- Specification of a matching oracle `matchOracle` (same format as `Algorithm.terminalMatching`):
whenever `adj` is normalized with respect to `ts` and `ps`, `ts` are duplicate-free, disjoint
lists of valid vertex indices, `matchOracle adj ps ts` returns `some M` satisfying
`Algorithm.IsTerminalMatching adj ps ts M` whenever such a matching exists, and `none`
otherwise. -/
structure IsMatchingOracle (matchOracle : Algorithm.MatchingOracle) : Prop where
  /-- Any `some M` returned by the oracle is a valid terminal matching saturating `ts` in order. -/
  some_spec : ∀ {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)},
    IsNormalized adj ts → ps.Nodup → ts.Nodup → List.Disjoint ps ts →
    (∀ p ∈ ps, p < adj.length) → (∀ t ∈ ts, t < adj.length) →
    matchOracle adj ps ts = some M →
    Algorithm.IsTerminalMatching adj ps ts M
  /-- Whenever a saturating terminal matching exists, the oracle returns `some _`. -/
  isSome_of_exists : ∀ {adj : List (List ℕ)} {ps ts : List ℕ},
    IsNormalized adj ts → ps.Nodup → ts.Nodup → List.Disjoint ps ts →
    (∀ p ∈ ps, p < adj.length) → (∀ t ∈ ts, t < adj.length) →
    (∃ M, Algorithm.IsTerminalMatching adj ps ts M) →
    (matchOracle adj ps ts).isSome

/-- Restricting the terminal list preserves `IsNormalized`. -/
theorem IsNormalized.of_subset {adj : List (List ℕ)} {ts ts' : List ℕ}
    (h : IsNormalized adj ts) (hsub : ∀ t ∈ ts', t ∈ ts) :
    IsNormalized adj ts' where
  adj_lt := h.adj_lt
  nodup := h.nodup
  loopless := h.loopless
  terminals_empty t ht := h.terminals_empty t (hsub t ht)

/-- Under the oracle's preconditions, `(matchOracle adj ps ts).isSome` holds if and only if a
saturating terminal matching exists. -/
theorem IsMatchingOracle.isSome_iff {matchOracle : Algorithm.MatchingOracle}
    (hMatch : IsMatchingOracle matchOracle) {adj : List (List ℕ)} {ps ts : List ℕ}
    (hnorm : IsNormalized adj ts) (hps : ps.Nodup) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    (matchOracle adj ps ts).isSome ↔ ∃ M, Algorithm.IsTerminalMatching adj ps ts M := by
  constructor
  · intro hsome
    obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨M, hMatch.some_spec hnorm hps hts hdisj hps_lt hts_lt hM⟩
  · exact hMatch.isSome_of_exists hnorm hps hts hdisj hps_lt hts_lt

/-- Under the oracle's preconditions, `matchOracle adj ps ts = none` if and only if no saturating
terminal matching exists. -/
theorem IsMatchingOracle.eq_none_iff {matchOracle : Algorithm.MatchingOracle}
    (hMatch : IsMatchingOracle matchOracle) {adj : List (List ℕ)} {ps ts : List ℕ}
    (hnorm : IsNormalized adj ts) (hps : ps.Nodup) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    matchOracle adj ps ts = none ↔ ¬ ∃ M, Algorithm.IsTerminalMatching adj ps ts M := by
  rw [← hMatch.isSome_iff hnorm hps hts hdisj hps_lt hts_lt]
  cases matchOracle adj ps ts <;> simp only [Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, not_false_eq_true, not_true_eq_false, reduceCtorEq]

/-- Any matching oracle succeeds on the empty terminal list `[]`. -/
theorem IsMatchingOracle.nil_isSome {matchOracle : Algorithm.MatchingOracle}
    (hMatch : IsMatchingOracle matchOracle) {adj : List (List ℕ)} {ps : List ℕ}
    (hnorm : IsNormalized adj []) (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) :
    (matchOracle adj ps []).isSome = true := by
  refine hMatch.isSome_of_exists hnorm hps List.nodup_nil (fun _ _ h => absurd h List.not_mem_nil)
    hps_lt (fun _ h => absurd h List.not_mem_nil) ?_
  exact ⟨[], rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil⟩

/-- `Algorithm.terminalMatching` satisfies `IsMatchingOracle`. -/
theorem terminalMatching_isMatchingOracle : IsMatchingOracle Algorithm.terminalMatching where
  some_spec _ hps hts hdisj hps_lt hts_lt hM :=
    Algorithm.terminalMatching_spec hps hts hdisj hps_lt hts_lt hM
  isSome_of_exists _ _ hts hdisj hps_lt hts_lt hex :=
    Algorithm.terminalMatching_isSome hts hdisj hps_lt hts_lt hex

/-- Non-vacuity witness showing that all preconditions of `IsMatchingOracle` hold simultaneously
on a non-degenerate normalized 4-vertex graph with pre-terminals `[0, 1]` and terminals `[2, 3]`,
and that `Algorithm.terminalMatching` satisfies `IsMatchingOracle`. -/
example :
    let adj : List (List ℕ) := [[2, 3], [2], [], []]
    let ps : List ℕ := [0, 1]
    let ts : List ℕ := [2, 3]
    IsMatchingOracle Algorithm.terminalMatching ∧
      IsNormalized adj ts ∧ ps.Nodup ∧ ts.Nodup ∧ List.Disjoint ps ts ∧
      (∀ p ∈ ps, p < adj.length) ∧ (∀ t ∈ ts, t < adj.length) ∧
      ∃ M, Algorithm.IsTerminalMatching adj ps ts M := by
  refine ⟨terminalMatching_isMatchingOracle, ⟨by decide, by decide, by decide, by decide⟩,
    by decide, by decide, ?_, by decide, by decide, [(1, 2), (0, 3)],
    ⟨rfl, by decide, by decide, by decide⟩⟩
  intro x hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  omega

end Papers.arxiv_2608_30945

end
