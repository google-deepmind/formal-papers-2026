/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.AlmostLinearFlow
public import Papers.arxiv_2608_30945.Assign.MinCostSplit
public import Papers.arxiv_2608_30945.GLW.Oracles
public import Papers.arxiv_2608_30945.Statement.Main

/-!
# The almost-linear running times: statements

Three results of the paper bound running times with the minimum-cost flow algorithm of
[BCKLPPSS23]:

* Proposition 3.2: the terminals essential for one vertex, in `O((n+m)^{1+o(1)})` time;
* Proposition 3.6: a minimum-cost flow-essential split-assignment, in
  `O(n(n+m)^{1+o(1)} + (nk)^{1+o(1)} log(n w_max) log n)` time;
* Proposition 5.9: Algorithm 4 (`GLWeightedPartition`), in
  `O(nkm^{2+o(1)} + m(nk)^{1+o(1)} log(n w_max) log n)` time.

This file states them on the word RAM of cslib-frontier (`Cslib.WordRAM`), the machine of
`MinCostFlow.MinCostFlowStatement`, which is Theorem 1.1 of [BCKLPPSS23]. Each statement has that
theorem as its hypothesis. It is the only result the formalization assumes.

## How the statements read the paper

* "One can compute …" and "Algorithm 4 runs in … time": one deterministic program `p` of the
  word RAM with the standard instructions and no `rand` instruction. Its time is its number of
  instructions, the final `halt` included. The program follows the method of the proof: for
  Proposition 3.2 one call of the flow program on the vertex-splitting network, then a search of
  the residual graph; for Proposition 3.6 Proposition 3.2 for every non-terminal, then one call
  on the bipartite network; for Proposition 5.9 the four operations of Algorithm 4, with the tests
  of the proof. A call of the flow program runs the program of the hypothesis. The statements fix
  what `p` returns and how long it runs. Algorithm 4 chooses a saturating matching and a
  minimum-cost split-assignment, so its output is not unique. Proposition 5.9 says that `p`
  returns an output of Algorithm 4 (`IsAlgorithm4Output`): the output of
  `Algorithm.glWeightedSolveWith` for some matching and split-assignment oracles that meet the
  specifications `IsMatchingOracle` and `IsSplitAssignmentOracle` (every other choice of
  Algorithm 4 is fixed, as in Theorems 3 and 4).
* Words. As in Theorem 5, `p` runs at every word size `w` of at least `k₀ (log N + 1)` bits at
  which the input words fit, where `N` is the number of input words and `k₀ > 0` is fixed. The
  paper does not fix how numbers are given. Propositions 3.6 and 5.9 say that the time is
  polynomial "even if the weights are exponentially large", so there the weights, the capacities
  and the costs are written as [BCKLPPSS23] writes integers (`MinCostFlow.encodeInt`): in base
  `2 ^ ℓ`, where `ℓ` is the number of bits of the length `z` of the instance in bits
  (`limbWidth`). A number with more than `ℓ` bits then takes several words. Vertices, degrees and
  counts are less than `z`, and take one word each. In Proposition 3.2 every number is a vertex or
  a count, and every number is one word.
* The time bounds write `m + 2`, `n + 2`, `nk + 2` and `n w_max + 2` for `m`, `n`, `nk` and
  `n w_max`, and `n + 1`, `k + 1`, `m + 1` for the factors `n`, `k`, `m` of Proposition 5.9.
  This changes a bound by at most a constant factor when `n, k, m ≥ 1` and `w_max ≥ 1`, and keeps
  it positive in the other cases. A term `x^{1+o(1)}` is `(x+2)^{1+ε(x)}` with `ε(x) → 0`, as in
  `MinCostFlow.timeBound`. One function `ε` serves for all the terms of a bound.
* `w_max` is `maxWeight`, the largest weight of a non-terminal.

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Filter Topology Finset

/-! ## Numbers as words -/

/-- The number of binary digits of `x`, one for `0`. -/
@[expose] def numBits (x : ℕ) : ℕ :=
  Nat.log 2 x + 1

/-- The number `x` written in base `2 ^ ℓ` as [BCKLPPSS23] writes a nonnegative integer
(`MinCostFlow.encodeInt`): `0` for its sign, the number of digits, then the digits, least
significant first and with no leading zero digit. -/
@[expose] def encodeNum (ℓ x : ℕ) : List ℕ :=
  MinCostFlow.encodeInt ℓ x

/-! ## Proposition 3.2 -/

/-- An input of Proposition 3.2: a directed graph with terminals, and a vertex `v`. -/
structure EssentialInput where
  /-- The out-neighbours of the vertices `0, …, n - 1`. -/
  adj : List (List ℕ)
  /-- The terminals `t_1, …, t_k`. -/
  terminals : List ℕ
  /-- The vertex `v`. -/
  vertex : ℕ

namespace EssentialInput

variable (x : EssentialInput)

/-- The number `n` of vertices. -/
abbrev n : ℕ := x.adj.length

/-- The number `m` of edges, counted as entries of the out-neighbour lists. -/
@[expose] def m : ℕ := (x.adj.map List.length).sum

/-- The directed graph `G`. -/
@[expose] def graph : Digraph (Fin x.n) := graphOf x.adj

/-- The terminal set `T`. -/
@[expose] def terminalSet : Finset (Fin x.n) := terminalSetOf x.n x.terminals

/-- The input is well formed, terminals have no outgoing edges (Section 2), and `v` is a
non-terminal vertex. -/
structure IsValid : Prop where
  /-- Every out-neighbour is a vertex. -/
  adj_lt : ∀ l ∈ x.adj, ∀ u ∈ l, u < x.adj.length
  /-- The terminals are distinct. -/
  terminals_nodup : x.terminals.Nodup
  /-- The terminals are vertices. -/
  terminals_lt : ∀ t ∈ x.terminals, t < x.adj.length
  /-- Terminals have no outgoing edges. -/
  terminals_sink : ∀ t ∈ x.terminals, x.adj.getD t [] = []
  /-- `v` is a vertex. -/
  vertex_lt : x.vertex < x.adj.length
  /-- `v` is not a terminal. -/
  vertex_not_mem : x.vertex ∉ x.terminals

/-- The input words: `n`, `k`, `v`, the terminals, the out-degrees of the vertices
`0, …, n - 1`, and then their out-neighbour lists one after the other. -/
@[expose] def words : List ℕ :=
  x.n :: x.terminals.length :: x.vertex ::
    (x.terminals ++ x.adj.map List.length ++ x.adj.flatten)

/-- `out` lists the terminals essential for `v`, each once, in any order. -/
structure IsEssentialList (out : List ℕ) : Prop where
  /-- Each terminal is listed once. -/
  nodup : out.Nodup
  /-- The listed numbers are vertices. -/
  lt : ∀ t ∈ out, t < x.n
  /-- A vertex is listed exactly when it is a terminal essential for `v`. -/
  mem_iff : ∀ t v : Fin x.n, (v : ℕ) = x.vertex →
    ((t : ℕ) ∈ out ↔ IsEssential x.graph x.terminalSet t v)

end EssentialInput

/-- A successful run of a Proposition 3.2 word-RAM program `p` on input `x` at word size `w`,
producing output `out` in `time` instructions: `p` halts with `out`, `out` lists the terminals
essential for `x.vertex`, and `time` meets the `K (n + m + 2)^{1 + ε(n + m)}` bound. -/
structure EssentialRun {r : ℕ}
    (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (K : ℝ) (ε : ℕ → ℝ)
    (x : EssentialInput) (w : ℕ) (out : List ℕ) (time : ℕ) : Prop where
  /-- The program halts on `x.words` at word size `w` with output `out` in `time` instructions. -/
  executes : Cslib.WordRAM.ExecutesList w p (.init x.words) out time
  /-- The output lists the terminals essential for `x.vertex`. -/
  correct : x.IsEssentialList out
  /-- The instruction count is at most `K * (n + m + 2) ^ (1 + ε (n + m))`. -/
  time_le : (time : ℝ) ≤ K * ((x.n : ℝ) + x.m + 2) ^ (1 + ε (x.n + x.m))

/-- The properties of a word-RAM program witnessing Proposition 3.2: positive word-width constant
`k₀`, determinism (`rand`-free), `ε → 0`, and for every valid `EssentialInput` and word size `w`
at least `logWidth k₀ x.words.length` fitting `x.words`, a run meeting `EssentialRun`. -/
structure IsProposition32Program {r : ℕ}
    (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ : ℕ) (K : ℝ)
    (ε : ℕ → ℝ) : Prop where
  /-- The word-width constant `k₀` is positive. -/
  width_pos : 0 < k₀
  /-- The program uses no `rand` instruction. -/
  isRandFree : p.IsRandFree
  /-- The exponent overhead `ε` tends to `0`. -/
  tendsto : Tendsto ε atTop (𝓝 0)
  /-- On every valid input `x` and word size `w` with `w ≥ logWidth k₀ x.words.length` fitting
  `x.words`, the program executes to a correct essential-terminal list within the time bound. -/
  runs : ∀ x : EssentialInput, x.IsValid →
    ∀ w, Cslib.WordRAM.logWidth k₀ x.words.length ≤ w → Cslib.WordRAM.InputFits w x.words →
      ∃ out time, EssentialRun p K ε x w out time

/-- **Proposition 3.2** (computing essential terminals for one vertex). For a fixed vertex
`v ∈ V \ T`, the set of terminals essential for `v` can be computed using one maximum-flow
computation in a network with `O(n)` vertices and `O(n+m)` edges and linear-time postprocessing.
In particular, this takes `O((n+m)^{1+o(1)})` time using the maximum-flow algorithm of
[BCKLPPSS23].

The statement is the time bound, `K (n+m+2)^{1+ε(n+m)}` instructions with `ε → 0`, given
Theorem 1.1 of [BCKLPPSS23]. -/
@[expose] def Proposition32Statement : Prop :=
  MinCostFlow.MinCostFlowStatement →
    ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ : ℕ) (K : ℝ)
      (ε : ℕ → ℝ),
      IsProposition32Program p k₀ K ε

/-! ## Proposition 3.6 -/

/-- An input of Proposition 3.6: a weighted instance `(G, T, c, w)` and a cost function `crt`.
The cost `crt_v(t_i)` is the `i`-th entry of the `v`-th list of `costs`. -/
structure SplitCostInput where
  /-- The out-neighbours of the vertices `0, …, n - 1`. -/
  adj : List (List ℕ)
  /-- The terminals `t_1, …, t_k`. -/
  terminals : List ℕ
  /-- The capacities `c_1, …, c_k`. -/
  capacities : List ℕ
  /-- The weights of the vertices `0, …, n - 1`. -/
  weights : List ℕ
  /-- The costs: the `i`-th entry of the `v`-th list is `crt_v(t_i)`. -/
  costs : List (List ℕ)

namespace SplitCostInput

variable (x : SplitCostInput)

/-- The weighted instance `(G, T, c, w)`. -/
@[expose] def weighted : WeightedInstance :=
  ⟨x.adj, x.terminals, x.capacities, x.weights⟩

/-- The number `n` of vertices. -/
abbrev n : ℕ := x.adj.length

/-- The cost `crt_v(t)` of sending one unit of weight from `v` to the terminal `t`. -/
@[expose] def crt (v t : Fin x.n) : ℕ :=
  (x.costs.getD v []).getD (x.terminals.idxOf (t : ℕ)) 0

/-- The cost `∑_{v ∈ V \ T} ∑_{t ∈ T} α(v, t) crt_v(t)` of a split-assignment `α`. -/
@[expose] def cost (α : Fin x.n → Fin x.n → ℕ) : ℕ :=
  ∑ v ∈ univ \ x.weighted.terminalSet, ∑ t ∈ x.weighted.terminalSet, α v t * x.crt v t

/-- The hypotheses of Proposition 3.6: a well-formed weighted instance (Section 2: positive
weights, total weight at most the total capacity, terminals with no outgoing edges), one cost
per vertex and terminal, and `crt_v(t) ≤ |V|` for every non-terminal `v` and every terminal `t`
essential for `v`. -/
structure IsValid : Prop where
  /-- The weighted instance is well formed. -/
  isValid : x.weighted.IsValid
  /-- Terminals have no outgoing edges. -/
  terminals_sink : ∀ t ∈ x.terminals, x.adj.getD t [] = []
  /-- The non-terminals have positive weights. -/
  hasPositiveWeights : HasPositiveWeights x.weighted
  /-- The total weight is at most the total capacity. -/
  weightFitsCapacity : WeightFitsCapacity x.weighted
  /-- There is one list of costs per vertex. -/
  costs_length : x.costs.length = x.n
  /-- There is one cost per terminal in each list. -/
  costs_length_mem : ∀ l ∈ x.costs, l.length = x.terminals.length
  /-- `crt_v(t) ≤ |V|` for every non-terminal `v` and every terminal `t` essential for `v`. -/
  crt_le : ∀ v t : Fin x.n, IsEssential x.weighted.graph x.weighted.terminalSet t v →
    x.crt v t ≤ x.n

/-- The length `z` of the input in bits: the bits of `n`, `k`, the terminals, the capacities,
the weights, the costs, the out-degrees and the out-neighbours. -/
@[expose] def bitLength : ℕ :=
  numBits x.n + numBits x.terminals.length + (x.terminals.map numBits).sum +
    (x.capacities.map numBits).sum + (x.weights.map numBits).sum +
    (x.costs.map fun l => (l.map numBits).sum).sum +
    (x.adj.map fun l => numBits l.length + (l.map numBits).sum).sum

/-- The limb width `ℓ = ⌊log₂ z⌋ + 1`, the number of bits of `z = x.bitLength`. -/
@[expose] def limbWidth : ℕ :=
  Nat.log 2 x.bitLength + 1

/-- The input words: `ℓ`, `n`, `k`, the terminals, then the capacities, the weights and the costs
(the lists of costs one after the other) in base `2 ^ ℓ`, then the out-degrees of the vertices
`0, …, n - 1`, and then their out-neighbour lists one after the other. -/
@[expose] def words : List ℕ :=
  x.limbWidth :: x.n :: x.terminals.length ::
    (x.terminals ++ x.capacities.flatMap (encodeNum x.limbWidth) ++
      x.weights.flatMap (encodeNum x.limbWidth) ++
      x.costs.flatten.flatMap (encodeNum x.limbWidth) ++ x.adj.map List.length ++ x.adj.flatten)

/-- Infeasible answer for `SplitCostInput`: `out = [0]` and no flow-essential split-assignment
satisfies the Flow-Essential Split-Assignment Condition. -/
structure IsInfeasibleAnswer (out : List ℕ) : Prop where
  /-- The output is `[0]`. -/
  out_eq : out = [0]
  /-- No flow-essential split-assignment satisfies the condition. -/
  not_satisfies : ¬ SatisfiesSplitAssignmentCondition x.weighted.graph x.weighted.terminalSet
    x.weighted.capacity x.weighted.weight

/-- Feasible optimal answer for `SplitCostInput`: `α` is a minimum-cost flow-essential
split-assignment and `out` is `1` followed by its encoded entries in base `2 ^ ℓ`. -/
structure IsOptimalAnswer (out : List ℕ) (α : Fin x.n → Fin x.n → ℕ) : Prop where
  /-- `α` witnesses the Flow-Essential Split-Assignment Condition. -/
  isWitness : IsSplitAssignmentWitness x.weighted.graph x.weighted.terminalSet x.weighted.capacity
    x.weighted.weight α
  /-- `α` has minimum cost among all witnesses. -/
  cost_le : ∀ β, IsSplitAssignmentWitness x.weighted.graph x.weighted.terminalSet
    x.weighted.capacity x.weighted.weight β → x.cost α ≤ x.cost β
  /-- `out` is `1` followed by the encoded entries `α(v, t_i)`. -/
  out_eq : out = 1 :: (List.finRange x.n).flatMap fun v =>
    x.terminals.flatMap fun t =>
      encodeNum x.limbWidth (if h : t < x.n then α v ⟨t, h⟩ else 0)

/-- `out` is a correct answer. Either `out = [0]` and no flow-essential split-assignment satisfies
the Flow-Essential Split-Assignment Condition, or `out` is `1` followed by the values
`α(v, t_i)` of such a split-assignment `α` of minimum cost, for `v = 0, …, n - 1` and, for each
`v`, `i = 1, …, k`, each in base `2 ^ ℓ`. -/
@[expose] def IsCorrectAnswer (out : List ℕ) : Prop :=
  x.IsInfeasibleAnswer out ∨ ∃ α : Fin x.n → Fin x.n → ℕ, x.IsOptimalAnswer out α

end SplitCostInput

/-- A successful run of a Proposition 3.6 word-RAM program `p` on input `x` at word size `w`,
producing output `out` in `time` instructions: `p` halts with `out`, `out` is a correct
minimum-cost flow-essential split-assignment answer (or `[0]` when none exists), and `time` meets
the Proposition 3.6 bound. -/
structure SplitCostRun {r : ℕ}
    (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (K : ℝ) (ε : ℕ → ℝ)
    (x : SplitCostInput) (w : ℕ) (out : List ℕ) (time : ℕ) : Prop where
  /-- The program halts on `x.words` at word size `w` with output `out` in `time` instructions. -/
  executes : Cslib.WordRAM.ExecutesList w p (.init x.words) out time
  /-- The output is a correct answer for `x` (either `[0]` when infeasible or an encoded
  minimum-cost flow-essential split-assignment). -/
  correct : x.IsCorrectAnswer out
  /-- The instruction count meets the Proposition 3.6 running-time bound. -/
  time_le : (time : ℝ) ≤ K * (((x.n : ℝ) + 2) * ((x.n : ℝ) + x.weighted.m + 2) ^
      (1 + ε (x.n + x.weighted.m)) +
    ((x.n : ℝ) * x.terminals.length + 2) ^ (1 + ε (x.n * x.terminals.length)) *
      Real.log ((x.n : ℝ) * maxWeight x.weighted.terminalSet x.weighted.weight + 2) *
      Real.log ((x.n : ℝ) + 2))

/-- The properties of a word-RAM program witnessing Proposition 3.6: positive word-width constant
`k₀`, determinism (`rand`-free), `ε → 0`, and for every valid `SplitCostInput` and word size `w`
at least `logWidth k₀ x.words.length` fitting `x.words`, a run meeting `SplitCostRun`. -/
structure IsProposition36Program {r : ℕ}
    (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ : ℕ) (K : ℝ)
    (ε : ℕ → ℝ) : Prop where
  /-- The word-width constant `k₀` is positive. -/
  width_pos : 0 < k₀
  /-- The program uses no `rand` instruction. -/
  isRandFree : p.IsRandFree
  /-- The exponent overhead `ε` tends to `0`. -/
  tendsto : Tendsto ε atTop (𝓝 0)
  /-- On every valid input `x` and word size `w` with `w ≥ logWidth k₀ x.words.length` fitting
  `x.words`, the program executes to a correct answer within the time bound. -/
  runs : ∀ x : SplitCostInput, x.IsValid →
    ∀ w, Cslib.WordRAM.logWidth k₀ x.words.length ≤ w → Cslib.WordRAM.InputFits w x.words →
      ∃ out time, SplitCostRun p K ε x w out time

/-- **Proposition 3.6** (computing a minimum-cost flow-essential split-assignment). Let
`(G, T, c, w)` be a weighted instance, and let `crt` be a cost function such that
`crt_v(t) ≤ |V|` for every non-terminal vertex `v ∈ V \ T` and every terminal `t` essential for
`v`. Then one can either compute a flow-essential split-assignment `α` satisfying the
Flow-Essential Split-Assignment Condition and minimizing
`∑_{v ∈ V \ T} ∑_{t ∈ T} α(v, t) crt_v(t)`, or determine that no such split-assignment exists.
After computing, for each `v ∈ V \ T`, its set of essential terminals by applying
Proposition 3.2, this reduces to one minimum-cost flow computation in a bipartite network with
`O(nk)` edges. In particular, using the algorithm of [BCKLPPSS23], the total running time is
`O(n(n+m)^{1+o(1)} + (nk)^{1+o(1)} log(n w_max) log n)`.

The statement is the time bound
`K ((n+2)(n+m+2)^{1+ε(n+m)} + (nk+2)^{1+ε(nk)} log(n w_max + 2) log(n + 2))` with `ε → 0`, given
Theorem 1.1 of [BCKLPPSS23]. -/
@[expose] def Proposition36Statement : Prop :=
  MinCostFlow.MinCostFlowStatement →
    ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ : ℕ) (K : ℝ)
      (ε : ℕ → ℝ),
      IsProposition36Program p k₀ K ε

/-! ## Proposition 5.9 -/

namespace WeightedInstance

variable (I : WeightedInstance)

/-- The length `z` of the instance in bits: the bits of `n`, `k`, the terminals, the capacities,
the weights, the out-degrees and the out-neighbours. -/
@[expose] def bitLength : ℕ :=
  numBits I.n + numBits I.terminals.length + (I.terminals.map numBits).sum +
    (I.capacities.map numBits).sum + (I.weights.map numBits).sum +
    (I.adj.map fun l => numBits l.length + (l.map numBits).sum).sum

/-- The limb width `ℓ = ⌊log₂ z⌋ + 1`, the number of bits of `z = I.bitLength`. -/
@[expose] def limbWidth : ℕ :=
  Nat.log 2 I.bitLength + 1

/-- The input words of Proposition 5.9: `ℓ`, `n`, `k`, the terminals, then the capacities and the
weights in base `2 ^ ℓ`, then the out-degrees of the vertices `0, …, n - 1`, and then their
out-neighbour lists one after the other. -/
@[expose] def limbWords : List ℕ :=
  I.limbWidth :: I.n :: I.terminals.length ::
    (I.terminals ++ I.capacities.flatMap (encodeNum I.limbWidth) ++
      I.weights.flatMap (encodeNum I.limbWidth) ++ I.adj.map List.length ++ I.adj.flatten)

end WeightedInstance

/-- `out` is an output of Algorithm 4 (`GLWeightedPartition`) on `I`: the list that
`Algorithm.glWeightedSolveWith` returns for some matching oracle and some minimum-cost
split-assignment oracle that meet their specifications. The oracles are the two choices that
Algorithm 4 leaves open (a matching saturating the terminals and a minimum-cost
split-assignment). -/
@[expose] def IsAlgorithm4Output (I : WeightedInstance) (out : List ℕ) : Prop :=
  ∃ (matchOracle : Algorithm.MatchingOracle) (assignOracle : Algorithm.SplitAssignmentOracle),
    IsMatchingOracle matchOracle ∧ IsSplitAssignmentOracle assignOracle ∧
      out = Algorithm.glWeightedSolveWith matchOracle assignOracle I

/-- A successful run of a Proposition 5.9 word-RAM program `p` on weighted instance `I` at word
size `w`, producing output `out` in `time` instructions: `p` halts with `out`, `out` is an output
of Algorithm 4 (`GLWeightedPartition`), and `time` meets the Proposition 5.9 bound. -/
structure Algorithm4Run {r : ℕ}
    (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (K : ℝ) (ε : ℕ → ℝ)
    (I : WeightedInstance) (w : ℕ) (out : List ℕ) (time : ℕ) : Prop where
  /-- The program halts on `I.limbWords` at word size `w` with output `out` in `time`
  instructions. -/
  executes : Cslib.WordRAM.ExecutesList w p (.init I.limbWords) out time
  /-- The output is an output of Algorithm 4 (`GLWeightedPartition`) on `I`. -/
  correct : IsAlgorithm4Output I out
  /-- The instruction count meets the Proposition 5.9 running-time bound. -/
  time_le : (time : ℝ) ≤ K * (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) *
      ((I.m : ℝ) + 2) ^ (2 + ε I.m) +
    ((I.m : ℝ) + 1) * ((I.n : ℝ) * I.terminals.length + 2) ^
      (1 + ε (I.n * I.terminals.length)) *
      Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) *
      Real.log ((I.n : ℝ) + 2))

/-- The properties of a word-RAM program witnessing Proposition 5.9: positive word-width constant
`k₀`, determinism (`rand`-free), `ε → 0`, and for every valid weighted instance `I` with positive
weights and the Flow-Essential Split-Assignment Condition and every word size `w` at least
`logWidth k₀ I.limbWords.length` fitting `I.limbWords`, a run meeting `Algorithm4Run`. -/
structure IsProposition59Program {r : ℕ}
    (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ : ℕ) (K : ℝ)
    (ε : ℕ → ℝ) : Prop where
  /-- The word-width constant `k₀` is positive. -/
  width_pos : 0 < k₀
  /-- The program uses no `rand` instruction. -/
  isRandFree : p.IsRandFree
  /-- The exponent overhead `ε` tends to `0`. -/
  tendsto : Tendsto ε atTop (𝓝 0)
  /-- On every valid weighted instance `I` with positive weights and the Flow-Essential
  Split-Assignment Condition, and every word size `w` with `w ≥ logWidth k₀ I.limbWords.length`
  fitting `I.limbWords`, the program executes to an Algorithm 4 output within the time bound. -/
  runs : ∀ I : WeightedInstance, I.IsValid → HasPositiveWeights I →
    SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight →
    ∀ w, Cslib.WordRAM.logWidth k₀ I.limbWords.length ≤ w →
      Cslib.WordRAM.InputFits w I.limbWords →
      ∃ out time, Algorithm4Run p K ε I w out time

/-- **Proposition 5.9.** Algorithm 4 runs in
`O(nkm^{2+o(1)} + m(nk)^{1+o(1)} log(n w_max) log n)` time.

Algorithm 4 runs on the instances of Theorem 4. The statement is the time bound
`K ((n+1)(k+1)(m+2)^{2+ε(m)} + (m+1)(nk+2)^{1+ε(nk)} log(n w_max + 2) log(n + 2))` with `ε → 0`,
given Theorem 1.1 of [BCKLPPSS23], for a program that returns an output of Algorithm 4. -/
@[expose] def Proposition59Statement : Prop :=
  MinCostFlow.MinCostFlowStatement →
    ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ : ℕ) (K : ℝ)
      (ε : ℕ → ℝ),
      IsProposition59Program p k₀ K ε

end Papers.arxiv_2608_30945
