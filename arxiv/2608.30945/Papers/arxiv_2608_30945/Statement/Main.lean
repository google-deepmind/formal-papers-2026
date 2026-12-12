/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Time
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_2608_30945.Algorithm.GLPartition
public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.Statement.Instance
public import Papers.arxiv_2608_30945.Statement.Relaxed

/-!
# The theorems of the paper: statements

The statements of Theorems 1–8 of M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani and
S. Mohammadkhani, *Breaking the Exponential Barrier: The First Polynomial-Time Algorithm for the
Győri–Lovász Theorem* (arXiv:2608.30945v1).

## How the statements read the paper

* "`GLPartition(G, T, c, σ)` terminates in polynomial time and returns …" (Theorem 6): the function
  `Algorithm.glPartition`, which follows Algorithms 2 and 3 (see
  `Papers.arxiv_2608_30945.Algorithm.GLPartition` for how it reads the pseudocode). A multi-tape
  Turing machine computes it in polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime` of
  cslib-frontier) on the binary encoding of its input, and on every well-formed input that meets
  the hypotheses its run ends within the step budgets of the proof of Theorem 6 (it returns
  `some`) with the required partition.
* "There is a polynomial-time algorithm that partitions …" (Theorems 1–4): the algorithm of
  their proofs, `Algorithm.glSolve` for Theorems 1 and 2 (an assignment by a maximum flow, then
  `GLPartition`) and `Algorithm.glWeightedSolve` for Theorems 3 and 4 (`GLWeightedPartition`,
  Algorithm 4). A multi-tape Turing machine computes it in polynomial time on the binary encoding
  of the instance (`Papers.arxiv_2608_30945.Statement.Instance`), and on every well-formed instance
  that meets the hypotheses it returns a list that describes a partition with the required
  properties (`describesPartition`). This implies the existence of such an algorithm.
* "An `O(m log n)`-time algorithm" (Theorem 5): one deterministic program of cslib-frontier's word
  RAM `Cslib.WordRAM` with the standard instruction set, run on words of at least `k₀ (log N + 1)`
  bits for a fixed `k₀ > 0`, where `N` is the number of input words (the transdichotomous word
  size, so that a vertex fits in a word). The bound is `C (1 + n + m log n)` instructions. This is
  `O(m log n)` whenever some vertex is not a terminal: then the hypotheses give `m ≥ n/2` and
  `n ≥ 2` (each of the `n - k ≥ 1` non-terminals has out-degree at least `k ≥ 1`). When every
  vertex is a terminal, `m = 0`, while the output alone has `n` entries, so the summand `n` is
  needed there. Here `m` counts the entries of the out-neighbour lists.
* "Let `T = {t_1, …, t_k}` be a set of distinct terminals" and "`G` is `k`-`T`-connected":
  `k = |T|` is the length of the list of terminals, which are distinct in a well-formed instance.
* "`c_1, …, c_k` nonnegative integers with `∑_i c_i = |V \ T|`": the list of capacities sums to
  `|V \ T|`.
* `w_max` is `maxWeight`, and `c_t + w_max - 1` is computed in `ℕ`. It differs from the integer
  value only when `c_t = 0` and `w_max = 0`, that is, when every vertex is a terminal. The paper
  does not define `w_max` then, since it is a maximum over the empty set. The part weights are
  then `0`, which meets the bound `0` read in `ℕ`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset Turing.MultiTapeTM

universe u

/-- **Theorem 1.** Let `G = (V, E)` be a directed graph and `T = {t_1, …, t_k}` a set of distinct
terminals. Assume that `G` is `k`-`T`-connected and let `c_1, …, c_k` be nonnegative integers with
`∑_{i=1}^k c_i = |V \ T|`. Then there is a polynomial-time algorithm that partitions the vertices
into `V_1, …, V_k` such that `t_i ∈ V_i`, `|V_i| = c_i + 1`, and `G[V_i]` is connected to
`t_i`.

The algorithm is `Algorithm.glSolve` (proofs of Theorems 1 and 2). -/
@[expose] def Theorem1Statement : Prop :=
  ComputableInPolyTime Algorithm.glSolve encInstance (encList encNat) ∧
    ∀ I : Instance, I.IsValid →
      IsKTConnected I.graph I.terminalSet I.terminals.length →
      I.capacities.sum = (univ \ I.terminalSet).card →
      ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glSolve I) part ∧
        IsGLPartition I.graph I.terminalSet I.capacity part

/-- **Theorem 2.** Let `G = (V, E)` be a directed graph and `T = {t_1, …, t_k}` a set of distinct
terminals. Assume that `G` satisfies the Flow-Essential Assignment Condition and let
`c_1, …, c_k` be nonnegative integers with `∑_{i=1}^k c_i = |V \ T|`. Then there is a
polynomial-time algorithm that partitions the vertices into `V_1, …, V_k` such that `t_i ∈ V_i`,
`|V_i| = c_i + 1`, and `G[V_i]` is connected to `t_i`.

The Flow-Essential Assignment Condition (Definition 1.2) is taken with respect to the capacities
`c_1, …, c_k`. The algorithm is `Algorithm.glSolve` (proof of Theorem 2 in Section 4). -/
@[expose] def Theorem2Statement : Prop :=
  ComputableInPolyTime Algorithm.glSolve encInstance (encList encNat) ∧
    ∀ I : Instance, I.IsValid →
      SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity →
      I.capacities.sum = (univ \ I.terminalSet).card →
      ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glSolve I) part ∧
        IsGLPartition I.graph I.terminalSet I.capacity part

/-- The conclusion of Theorems 3–5: `part` is a partition `⟨V_t⟩_{t ∈ T}` with `t ∈ V_t`,
`G[V_t]` connected to `t`, and `∑_{v ∈ V_t \ T} w_v ≤ c_t + w_max - 1` for every terminal `t`. -/
@[expose] def IsWeightedPartition (I : WeightedInstance) (part : Fin I.n → Fin I.n) : Prop :=
  IsConnectedPartition I.graph I.terminalSet part ∧
    ∀ t ∈ I.terminalSet,
      partWeight I.terminalSet I.weight part t ≤ I.capacity t + maxWeight I.terminalSet I.weight - 1

/-- Every non-terminal has a positive integer weight (Section 2). -/
@[expose] def HasPositiveWeights (I : WeightedInstance) : Prop :=
  ∀ v, v ∉ I.terminalSet → 0 < I.weight v

/-- The total weight of the non-terminals is at most the total capacity of the terminals:
`∑_{v ∈ V \ T} w_v ≤ ∑_{t ∈ T} c_t`. -/
@[expose] def WeightFitsCapacity (I : WeightedInstance) : Prop :=
  ∑ v ∈ univ \ I.terminalSet, I.weight v ≤ ∑ t ∈ I.terminalSet, I.capacity t

/-- **Theorem 3.** Let `G` be a directed graph with terminal set `T`. Each non-terminal vertex `v`
has a positive integer weight `w_v`, and each terminal `t` has a nonnegative integer capacity
`c_t`, with `∑_{v ∈ V \ T} w_v ≤ ∑_{t ∈ T} c_t`. If `G` is `k`-`T`-connected, then there is a
polynomial-time algorithm that partitions `V(G)` into parts `⟨V_t⟩_{t ∈ T}` such that `t ∈ V_t`,
`G[V_t]` is connected to `t`, and `∑_{v ∈ V_t \ T} w_v ≤ c_t + w_max - 1` for every `t ∈ T`.

The algorithm is `Algorithm.glWeightedSolve` (proofs of Theorems 3 and 4). -/
@[expose] def Theorem3Statement : Prop :=
  ComputableInPolyTime Algorithm.glWeightedSolve encWeightedInstance (encList encNat) ∧
    ∀ I : WeightedInstance, I.IsValid → HasPositiveWeights I → WeightFitsCapacity I →
      IsKTConnected I.graph I.terminalSet I.terminals.length →
      ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glWeightedSolve I) part ∧
        IsWeightedPartition I part

/-- **Theorem 4.** Let `G` be a directed graph with terminal set `T`. Each non-terminal vertex `v`
has a positive integer weight `w_v`, and each terminal `t` has a nonnegative integer capacity
`c_t`. If `G` satisfies the Flow-Essential Split-Assignment Condition, then there is a
polynomial-time algorithm that partitions `V(G)` into parts `⟨V_t⟩_{t ∈ T}` such that `t ∈ V_t`,
`G[V_t]` is connected to `t`, and `∑_{v ∈ V_t \ T} w_v ≤ c_t + w_max - 1` for every `t ∈ T`.

The algorithm is `Algorithm.glWeightedSolve` (`GLWeightedPartition`, Algorithm 4). -/
@[expose] def Theorem4Statement : Prop :=
  ComputableInPolyTime Algorithm.glWeightedSolve encWeightedInstance (encList encNat) ∧
    ∀ I : WeightedInstance, I.IsValid → HasPositiveWeights I →
      SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight →
      ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glWeightedSolve I) part ∧
        IsWeightedPartition I part

/-- The hypotheses of Theorem 5 on a well-formed weighted instance: `D` is a directed acyclic
graph, the non-terminals have positive weights, `∑_{v ∈ V \ T} w_v ≤ ∑_{t ∈ T} c_t`, and `D` is
`k`-`T`-connected. -/
structure Theorem5Hypotheses (I : WeightedInstance) : Prop where
  /-- The instance is well formed. -/
  isValid : I.IsValid
  /-- `D` is acyclic. -/
  isAcyclic : I.graph.IsAcyclic
  /-- The non-terminals have positive weights. -/
  hasPositiveWeights : HasPositiveWeights I
  /-- The total weight is at most the total capacity. -/
  weightFitsCapacity : WeightFitsCapacity I
  /-- `D` is `k`-`T`-connected. -/
  isKTConnected : IsKTConnected I.graph I.terminalSet I.terminals.length

/-- The properties of a word-RAM program witnessing Theorem 5: positive word-width constant `k₀`,
determinism (`rand`-free), computing `f` on `I.words` within `time I w` instructions, the
`C * (1 + n + m log n)` instruction bound, and correctness of the output partition. -/
structure IsTheorem5Program {r : ℕ}
    (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ C : ℕ)
    (time : WeightedInstance → ℕ → ℕ) (f : WeightedInstance → List ℕ) : Prop where
  /-- The word-width constant `k₀` is positive. -/
  width_pos : 0 < k₀
  /-- The program uses no `rand` instruction. -/
  isRandFree : p.IsRandFree
  /-- The program computes `f` on `I.words` within `time I w` instructions whenever
  `Theorem5Hypotheses I` holds and `w ≥ logWidth k₀ I.words.length`. -/
  computes : p.ComputesListInTime (fun _ I => I.words) time
    (fun I w => Theorem5Hypotheses I ∧ Cslib.WordRAM.logWidth k₀ I.words.length ≤ w) f
  /-- The running time is at most `C * (1 + n + m log n)`. -/
  time_le : ∀ I w, Theorem5Hypotheses I → time I w ≤ C * (1 + I.n + I.m * Nat.log 2 I.n)
  /-- On every instance satisfying `Theorem5Hypotheses`, `f I` describes a weighted partition. -/
  correct : ∀ I, Theorem5Hypotheses I →
    ∃ part : Fin I.n → Fin I.n, describesPartition (f I) part ∧ IsWeightedPartition I part

/-- **Theorem 5.** Let `D = (V, E)` be a directed acyclic graph and `T = {t_1, …, t_k}` a set of
distinct terminals. Each non-terminal vertex `v` has a positive integer weight `w_v`, and each
terminal `t` has a nonnegative integer capacity `c_t`, with `∑_{v ∈ V \ T} w_v ≤ ∑_{t ∈ T} c_t`.
If `D` is `k`-`T`-connected, then there is an `O(m log n)`-time algorithm that partitions `V` into
`V_1, …, V_k` such that `t_i ∈ V_i`, `D[V_i]` is connected to `t_i`, and
`∑_{v ∈ V_i \ T} w_v ≤ c_{t_i} + w_max - 1` for every `i ∈ [k]`.

The algorithm is a deterministic program `p` of the word RAM. On every instance that meets the
hypotheses, at every word size `w` of at least `k₀ (log N + 1)` bits at which the input words fit,
`p` returns the list `f I` within `time I w ≤ C (1 + n + m log n)` instructions, and `f I`
describes such a partition. See the module docstring for the bound. -/
@[expose] def Theorem5Statement : Prop :=
  ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ C : ℕ)
    (time : WeightedInstance → ℕ → ℕ) (f : WeightedInstance → List ℕ),
    IsTheorem5Program p k₀ C time f

/-- The hypotheses of Corollary 6.1 on a well-formed instance: `D` is a directed acyclic graph,
`D` is `k`-`T`-connected, and `∑_{i=1}^k c_i = |V \ T|`. -/
structure Corollary61Hypotheses (I : Instance) : Prop where
  /-- The instance is well formed. -/
  isValid : I.IsValid
  /-- `D` is acyclic. -/
  isAcyclic : I.graph.IsAcyclic
  /-- `D` is `k`-`T`-connected. -/
  isKTConnected : IsKTConnected I.graph I.terminalSet I.terminals.length
  /-- The capacities sum to `|V \ T|`. -/
  capacities_sum : I.capacities.sum = (univ \ I.terminalSet).card

/-- The properties of a word-RAM program witnessing Corollary 6.1 on unweighted inputs `I.words`:
positive word-width constant `k₀`, determinism (`rand`-free), computing `f` within `time I w`
instructions, the `C * (1 + n + m log n)` instruction bound, and correctness of the output
partition. -/
structure IsCorollary61Program {r : ℕ}
    (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ C : ℕ)
    (time : Instance → ℕ → ℕ) (f : Instance → List ℕ) : Prop where
  /-- The word-width constant `k₀` is positive. -/
  width_pos : 0 < k₀
  /-- The program uses no `rand` instruction. -/
  isRandFree : p.IsRandFree
  /-- The program computes `f` on `I.words` within `time I w` instructions whenever
  `Corollary61Hypotheses I` holds and `w ≥ logWidth k₀ I.words.length`. -/
  computes : p.ComputesListInTime (fun _ I => I.words) time
    (fun I w => Corollary61Hypotheses I ∧ Cslib.WordRAM.logWidth k₀ I.words.length ≤ w) f
  /-- The running time is at most `C * (1 + n + m log n)`. -/
  time_le : ∀ I w, Corollary61Hypotheses I → time I w ≤ C * (1 + I.n + I.m * Nat.log 2 I.n)
  /-- On every instance satisfying `Corollary61Hypotheses`, `f I` describes a Győri–Lovász
  partition. -/
  correct : ∀ I, Corollary61Hypotheses I →
    ∃ part : Fin I.n → Fin I.n, describesPartition (f I) part ∧
      IsGLPartition I.graph I.terminalSet I.capacity part

/-- **Corollary 6.1.** Let `D = (V, E)` be a directed acyclic graph and let
`T = {t_1, …, t_k}` be a set of distinct terminals. Assume that `D` is `k`-`T`-connected, and let
`c_1, …, c_k` be nonnegative integers such that `∑_{i=1}^k c_i = |V \ T|`. Then there is an
`O(m log n)`-time algorithm that partitions `V` into `V_1, …, V_k` such that `t_i ∈ V_i`,
`|V_i| = c_i + 1`, and `D[V_i]` is connected to `t_i` for every `i ∈ [k]`.

As in Theorem 5, the algorithm is a deterministic program `p` of the word RAM, here reading the
unweighted instance `I.words`, and the bound is `C (1 + n + m log n)` instructions. -/
@[expose] def Corollary61Statement : Prop :=
  ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ C : ℕ)
    (time : Instance → ℕ → ℕ) (f : Instance → List ℕ),
    IsCorollary61Program p k₀ C time f

/-- The correctness conclusion of Theorem 6 on one valid assigned instance `x`:
`Algorithm.glPartition x` stops within its step budgets and returns a list describing a valid
Győri–Lovász partition of `x`. -/
structure IsGLPartitionOutput (x : AssignedInstance) (out : List ℕ)
    (part : Fin x.n → Fin x.n) : Prop where
  /-- `Algorithm.glPartition x` returns `some out`. -/
  glPartition_eq : Algorithm.glPartition x = some out
  /-- `out` describes `part`. -/
  describes : describesPartition out part
  /-- `part` is a valid Győri–Lovász partition of `x`. -/
  isGLPartition : IsGLPartition x.graph x.terminalSet x.capacity part

/-- **Theorem 6.** Let `(G, T, c, σ)` satisfy the Flow-Essential Assignment Condition. Then
`GLPartition(G, T, c, σ)` terminates in polynomial time and returns a partition `⟨V_1, …, V_k⟩`
such that, for every `i ∈ [k]`, `t_i ∈ V_i`, `|V_i| = c_i + 1`, and `G[V_i]` is connected to
`t_i`.

`GLPartition` is `Algorithm.glPartition`, and "`(G, T, c, σ)` satisfies the condition" means that
`σ` witnesses it (`IsFlowEssentialAssignment`). "Terminates in polynomial time" is read twice: a
Turing machine computes `glPartition` in polynomial time, and the run ends within the step
budgets of the proof (`glPartition` returns `some`). -/
structure Theorem6Statement : Prop where
  /-- `Algorithm.glPartition` runs in polynomial time on a multi-tape Turing machine. -/
  computableInPolyTime :
    ComputableInPolyTime Algorithm.glPartition encAssignedInstance (encOption (encList encNat))
  /-- On every valid assigned instance with a flow-essential assignment, `Algorithm.glPartition`
  returns a valid Győri–Lovász partition. -/
  correct :
    ∀ x : AssignedInstance, x.IsValid →
      IsFlowEssentialAssignment x.graph x.terminalSet x.capacity x.assignmentMap →
      ∃ out part, IsGLPartitionOutput x out part

/-- **Theorem 7** (the Győri–Lovász theorem under local connectivity). Let `G = (V, E)` be a
directed graph with terminal set `T = {t_1, …, t_k} ⊆ V`, and let `c_t ∈ ℕ` for all `t ∈ T`, with
`∑_{t ∈ T} c_t = |V \ T|`. If `G` satisfies the local connectivity condition with respect to `T`
and `c`, then there is a partition `⟨V_i⟩_{i ∈ [k]}` of `V` such that, for every `i ∈ [k]`,
`t_i ∈ V_i`, `|V_i \ {t_i}| = c_{t_i}`, and `G[V_i]` is connected to `t_i`. -/
@[expose] def Theorem7Statement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (c : V → ℕ),
    ∑ t ∈ T, c t = (univ \ T).card → SatisfiesLocalConnectivityCondition G T c →
    ∃ part : V → V, IsConnectedPartition G T part ∧ ∀ t ∈ T, ((partOf part t).erase t).card = c t

/-- Pairwise disjoint vertex sets `⟨V_t⟩_{t ∈ T}` with `t ∈ V_t`, `G[V_t]` connected to `t`, and
`|V_t \ {t}| = n_t` for every terminal `t` (the hypothesis and the conclusion of Theorem 8). -/
structure IsConnectedPacking {V : Type*} [DecidableEq V] (G : Digraph V) (T : Finset V)
    (S : V → Finset V) (n : V → ℕ) : Prop where
  /-- The sets of distinct terminals are disjoint. -/
  disjoint : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (S t) (S t')
  /-- Every terminal lies in its own set. -/
  self_mem : ∀ t ∈ T, t ∈ S t
  /-- `G[V_t]` is connected to `t`. -/
  connected : ∀ t ∈ T, IsConnectedTo G (S t : Set V) t
  /-- `|V_t \ {t}| = n_t`. -/
  card_erase : ∀ t ∈ T, ((S t).erase t).card = n t

/-- **Theorem 8.** Let `G = (V, E)` be a directed graph with terminal set `T = {t_1, …, t_k}` that
satisfies the local connectivity condition with respect to capacities `c`. Let `n_1, …, n_k` be
integers with `n_i ≤ c_{t_i}` for all `i` and `n_1 < c_{t_1}`. Let `V_1, …, V_k` be pairwise
disjoint vertex sets with `t_i ∈ V_i`, `G[V_i]` connected to `t_i`, and `|V_i \ {t_i}| = n_i`.
Then there are pairwise disjoint vertex sets `V'_1, …, V'_k` with `t_i ∈ V'_i`, `G[V'_i]`
connected to `t_i`, `|V'_1 \ {t_1}| = n_1 + 1`, and `|V'_i \ {t_i}| = n_i` for `i ≠ 1`.

The terminal `t_1` is the distinguished terminal `t₁`, and `n_t` stands for `n_i` at `t = t_i`.
The `n_i` are sizes of sets, so they are natural numbers. -/
@[expose] def Theorem8Statement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (c : V → ℕ)
    (t₁ : V) (n : V → ℕ) (S : V → Finset V),
    SatisfiesLocalConnectivityCondition G T c → t₁ ∈ T → (∀ t ∈ T, n t ≤ c t) → n t₁ < c t₁ →
    IsConnectedPacking G T S n →
    ∃ S' : V → Finset V, IsConnectedPacking G T S' (Function.update n t₁ (n t₁ + 1))

end Papers.arxiv_2608_30945

end
