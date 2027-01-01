/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2608_30945.Statement.MinCostFlow

/-!
# The almost-linear minimum-cost flow algorithm of [BCKLPPSS23]

The paper gets its almost-linear running times (Propositions 3.2, 3.6 and 5.9) from the
minimum-cost flow algorithm of van den Brand, Chen, Kyng, Liu, Peng, Probst Gutenberg, Sachdeva
and Sidford [BCKLPPSS23]. This formalization does not prove that result. It assumes it, as the
hypothesis `MinCostFlowStatement` of the running-time statements in
`Papers.arxiv_2608_30945.Statement.RunningTime`. It is the only result assumed.

`MinCostFlowStatement` is the statement of Theorem 1.1 of [BCKLPPSS23] over the word RAM of
cslib-frontier (`Cslib.WordRAM`). Its explanation follows.

> **Theorem 1.1 of [BCKLPPSS23] (Min-cost flow).** There is a deterministic algorithm that given
> a `m`-edge graph with integral vertex demands and edge capacities bounded by `U` in absolute
> value, and integral edge costs bounded by `C` in absolute value, computes an (exact)
> minimum-cost flow in time `m^{1+o(1)} log U log C`.

Its model of computation (Section 2, page 7):

> For problem instances encoded with `z` bits, all algorithms developed in this paper work in
> fixed-point arithmetic where words have `O(log^{O(1)} z)` bits, i.e., we prove that all numbers
> stored are in `[exp(-log^{O(1)} z), exp(log^{O(1)} z)]`.

How the statement reads these words:

* "There is a deterministic algorithm": a program `P` of the word RAM of cslib-frontier, with the
  standard instructions and no `rand` instruction (`Program.IsRandFree`). Its runs are those of
  the deterministic semantics (`Cslib.WordRAM.step`), in which an arithmetic overflow faults.
* The words have `wordSize c input` bits for a constant `c`: `c` times the number of bits of the
  length of the input plus its largest number. The input `I.encode` starts with the number `k` of
  bits of `z` (`Instance.limbWidth`), and writes every integer of the instance in base `2 ^ k`.
  For a well-formed instance its words are less than `2z` and it has at most `2z` words, so the
  words of the machine have `Θ(c·log z)` bits. This is within the paper's `O(log^{O(1)} z)`. An
  integer of the instance with more than `k` bits takes several words, and an operation on it
  takes a step for each word. The paper's fixed-point numbers of `log^{O(1)} z` bits likewise take
  `log^{O(1)} z` words.
* The program reads `I.encode` as cslib-frontier places an input (`State.init`): the length at
  address `0` and the words at the addresses `1, 2, …`. It returns a list of words as cslib-frontier
  returns one (`ExecutesList`): it halts with an address `a`, and the list is stored at `a` with
  its length first. The answer writes its integers in base `2 ^ k` too, with the same `k`.
* "Given a `m`-edge graph with integral vertex demands and edge capacities bounded by `U` in
  absolute value, and integral edge costs bounded by `C`": every well-formed instance
  (`Instance.IsValid`), with `U = Instance.maxCapacity` and `C = Instance.maxCost`, the least
  bounds. The time bound grows with `U` and `C`, so the statement then holds for every larger
  bound as well.
* "Computes an (exact) minimum-cost flow": the output is a correct answer
  (`Instance.IsCorrectAnswer`): an integral minimum-cost flow, or `[0]` when no flow is feasible.
* The time `m^{1+o(1)} log U log C` is `timeBound K ε I`, which is
  `K·n + (m+2)^{1+ε(m)}·log(U+2)·log(C+2)` with `ε(m) → 0`. The time of a run is its number of
  instructions, the final `halt` included. Writing `m + 2`, `U + 2` and `C + 2` for `m`, `U` and
  `C` changes the bound by at most a constant factor when `m, U, C ≥ 2`, and keeps it positive for
  smaller values.
* The term `K·n` is not in the printed bound. A program must read the demands of all `n`
  vertices, since one vertex with no edges and a nonzero demand makes the instance infeasible. So
  no program meets the printed bound on instances with many more vertices than edges. When
  `n ≤ m + 1`, for example when the graph is connected, `K·n` is at most a constant times `m + 2`
  and is absorbed into `(m+2)^{1+ε(m)}`.
* The program `P`, the constants `c` and `K`, and the function `ε` do not depend on the instance.

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.MinCostFlow

open Filter Topology

/-- The word size for `input` with constant `c`: `c` times the number of bits of
`len + max + 2`, where `len` is the length of the input and `max` is its largest number. Every
number of the input, and every address of the input, is less than `2 ^ wordSize c input` when
`c ≥ 1`. -/
@[expose] def wordSize (c : ℕ) (input : List ℕ) : ℕ :=
  c * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1)

/-- The time bound `K·n + (m+2)^{1+ε(m)}·log(U+2)·log(C+2)` for an instance with `n` vertices,
`m` edges, largest capacity or demand `U = I.maxCapacity` and largest cost `C = I.maxCost`. -/
@[expose] noncomputable def timeBound (K : ℝ) (ε : ℕ → ℝ) (I : Instance) : ℝ :=
  K * I.n + ((I.m : ℝ) + 2) ^ (1 + ε I.m) * Real.log ((I.maxCapacity : ℝ) + 2) *
    Real.log ((I.maxCost : ℝ) + 2)

/-- **Theorem 1.1 of [BCKLPPSS23]** on the word RAM of cslib-frontier: one deterministic program
computes an exact minimum-cost flow of every well-formed instance, or reports that none is
feasible, within `K·n + (m+2)^{1+o(1)}·log(U+2)·log(C+2)` instructions, on words of
`wordSize c` bits. -/
@[expose] def MinCostFlowStatement : Prop :=
  ∃ (r : ℕ) (P : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (c : ℕ) (K : ℝ)
    (ε : ℕ → ℝ),
    P.IsRandFree ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ I : Instance, I.IsValid → ∃ out time,
      Cslib.WordRAM.ExecutesList (wordSize c I.encode) P (.init I.encode) out time ∧
        I.IsCorrectAnswer out ∧ (time : ℝ) ≤ timeBound K ε I

end Papers.arxiv_2608_30945.MinCostFlow
