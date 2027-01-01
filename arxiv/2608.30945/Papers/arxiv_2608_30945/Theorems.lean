/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Main
public import Papers.arxiv_2608_30945.Statement.RunningTime
import Papers.arxiv_2608_30945.LocalConnectivity.Partition
import Papers.arxiv_2608_30945.DAGProgram.Program
import Papers.arxiv_2608_30945.GL.GLPartition
import Papers.arxiv_2608_30945.GL.Theorems
import Papers.arxiv_2608_30945.GLW.Correct
import Papers.arxiv_2608_30945.PolyAlg.GLPartition
import Papers.arxiv_2608_30945.PolyAlg.GLWeightedPartition
import Papers.arxiv_2608_30945.RAM.Essential.Proposition
import Papers.arxiv_2608_30945.RAM.SplitCost.Proposition
import Papers.arxiv_2608_30945.RAM.Step.Proposition

/-!
# The main theorems

All proved main theorems and word-RAM running-time propositions of the paper (Theorems 1–8,
Corollary 6.1, and Propositions 3.2, 3.6 and 5.9), collected in one file with each statement
written out in full in its type signature and checked against the corresponding `Statement.Main`
or `Statement.RunningTime` definition:

* `theorem_1` and `theorem_2`: the polynomial-time algorithm `Algorithm.glSolve` under
  `k`-`T`-connectivity and under the Flow-Essential Assignment Condition (`PolyAlg/GLPartition.lean`
  and `GL/Theorems.lean`).
* `theorem_3` and `theorem_4`: the weighted polynomial-time algorithm `Algorithm.glWeightedSolve`
  (`GLWeightedPartition`, Algorithm 4) under `k`-`T`-connectivity and under the Flow-Essential
  Split-Assignment Condition (`PolyAlg/GLWeightedPartition.lean` and `GLW/Correct.lean`).
* `theorem_5` and `corollary_6_1`: the `O(m log n)`-time word-RAM algorithms for `k`-`T`-connected
  DAGs (`DAGProgram/Program.lean`).
* `theorem_6`: `GLPartition` (Algorithm 2) from an initial flow-essential assignment
  (`PolyAlg/GLPartition.lean` and `GL/GLPartition.lean`).
* `theorem_7` and `theorem_8`: the Győri–Lovász theorem and its incremental step under the local
  connectivity condition (`LocalConnectivity/Partition.lean`).
* `proposition_3_2` and `proposition_3_6`: the almost-linear word-RAM running times for computing
  essential terminals and minimum-cost flow-essential split-assignments assuming
  `MinCostFlow.MinCostFlowStatement` (`RAM/Essential/Proposition.lean` and
  `RAM/SplitCost/Proposition.lean`).
* `proposition_5_9`: the almost-linear word-RAM running time of Algorithm 4
  (`GLWeightedPartition`) assuming `MinCostFlow.MinCostFlowStatement` (`RAM/Step/Proposition.lean`).

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset Turing.MultiTapeTM

universe u

/-- **Theorem 1.** On a `k`-`T`-connected directed graph with `∑ c_i = |V \ T|`, the
polynomial-time algorithm `Algorithm.glSolve` partitions the vertices into parts `V_1, …, V_k` with
`t_i ∈ V_i`, `|V_i| = c_i + 1` and `G[V_i]` connected to `t_i`. -/
theorem theorem_1 :
    ComputableInPolyTime Algorithm.glSolve encInstance (encList encNat) ∧
      ∀ I : Instance, I.IsValid →
        IsKTConnected I.graph I.terminalSet I.terminals.length →
        I.capacities.sum = (univ \ I.terminalSet).card →
        ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glSolve I) part ∧
          IsGLPartition I.graph I.terminalSet I.capacity part :=
  (⟨PolyTime.computableInPolyTime_glSolve, theorem_1_correct⟩ : Theorem1Statement)

/-- **Theorem 2.** Under the Flow-Essential Assignment Condition with `∑ c_i = |V \ T|`, the
polynomial-time algorithm `Algorithm.glSolve` partitions the vertices into parts `V_1, …, V_k` with
`t_i ∈ V_i`, `|V_i| = c_i + 1` and `G[V_i]` connected to `t_i`. -/
theorem theorem_2 :
    ComputableInPolyTime Algorithm.glSolve encInstance (encList encNat) ∧
      ∀ I : Instance, I.IsValid →
        SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity →
        I.capacities.sum = (univ \ I.terminalSet).card →
        ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glSolve I) part ∧
          IsGLPartition I.graph I.terminalSet I.capacity part :=
  (⟨PolyTime.computableInPolyTime_glSolve, theorem_2_correct⟩ : Theorem2Statement)

/-- **Theorem 3.** On a `k`-`T`-connected directed graph with positive weights and
`∑_{v ∈ V \ T} w_v ≤ ∑_{t ∈ T} c_t`, the polynomial-time algorithm `Algorithm.glWeightedSolve`
partitions `V` into parts `⟨V_t⟩_{t ∈ T}` with `t ∈ V_t`, `G[V_t]` connected to `t` and
`∑_{v ∈ V_t \ T} w_v ≤ c_t + w_max - 1`. -/
theorem theorem_3 :
    ComputableInPolyTime Algorithm.glWeightedSolve encWeightedInstance (encList encNat) ∧
      ∀ I : WeightedInstance, I.IsValid → HasPositiveWeights I → WeightFitsCapacity I →
        IsKTConnected I.graph I.terminalSet I.terminals.length →
        ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glWeightedSolve I) part ∧
          IsWeightedPartition I part :=
  (⟨PolyTime.computableInPolyTime_glWeightedSolve, theorem_3_correct⟩ : Theorem3Statement)

/-- **Theorem 4.** Under the Flow-Essential Split-Assignment Condition with positive weights, the
polynomial-time algorithm `Algorithm.glWeightedSolve` partitions `V` into parts `⟨V_t⟩_{t ∈ T}`
with `t ∈ V_t`, `G[V_t]` connected to `t` and `∑_{v ∈ V_t \ T} w_v ≤ c_t + w_max - 1`. -/
theorem theorem_4 :
    ComputableInPolyTime Algorithm.glWeightedSolve encWeightedInstance (encList encNat) ∧
      ∀ I : WeightedInstance, I.IsValid → HasPositiveWeights I →
        SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight →
        ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glWeightedSolve I) part ∧
          IsWeightedPartition I part :=
  (⟨PolyTime.computableInPolyTime_glWeightedSolve, theorem_4_correct⟩ : Theorem4Statement)

/-- **Theorem 5.** On a `k`-`T`-connected DAG with positive weights and
`∑_{v ∈ V \ T} w_v ≤ ∑_{t ∈ T} c_t`, a deterministic word-RAM program computes a weighted partition
with `∑_{v ∈ V_i \ T} w_v ≤ c_{t_i} + w_max - 1` in `O(1 + n + m log n)` instructions. -/
theorem theorem_5 :
    ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ C : ℕ)
      (time : WeightedInstance → ℕ → ℕ) (f : WeightedInstance → List ℕ),
      IsTheorem5Program p k₀ C time f :=
  DAGProgram.theorem_5

/-- **Corollary 6.1.** On a `k`-`T`-connected DAG with `∑ c_i = |V \ T|`, a deterministic word-RAM
program reading the unweighted input computes a partition into parts `V_i` with `t_i ∈ V_i`,
`|V_i| = c_i + 1` and `D[V_i]` connected to `t_i` in `O(1 + n + m log n)` instructions. -/
theorem corollary_6_1 :
    ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ C : ℕ)
      (time : Instance → ℕ → ℕ) (f : Instance → List ℕ),
      IsCorollary61Program p k₀ C time f :=
  DAGProgram.corollary_6_1

/-- **Theorem 6.** `Algorithm.glPartition` (`GLPartition`, Algorithm 2) runs in polynomial time
and, on an instance whose assignment witnesses the Flow-Essential Assignment Condition, returns a
partition into parts `V_1, …, V_k` with `t_i ∈ V_i`, `|V_i| = c_i + 1` and `G[V_i]` connected to
`t_i`. -/
theorem theorem_6 :
    ComputableInPolyTime Algorithm.glPartition encAssignedInstance (encOption (encList encNat)) ∧
      ∀ x : AssignedInstance, x.IsValid →
        IsFlowEssentialAssignment x.graph x.terminalSet x.capacity x.assignmentMap →
        ∃ out, Algorithm.glPartition x = some out ∧
          ∃ part : Fin x.n → Fin x.n, describesPartition out part ∧
            IsGLPartition x.graph x.terminalSet x.capacity part := by
  have h6 : Theorem6Statement :=
    ⟨PolyTime.computableInPolyTime_glPartition, fun x hv ha => by
      obtain ⟨out, hout, part, hdesc, hgl⟩ := theorem_6_correct x hv ha
      exact ⟨out, part, hout, hdesc, hgl⟩⟩
  refine ⟨h6.computableInPolyTime, fun x hv ha => ?_⟩
  obtain ⟨out, part, ho⟩ := h6.correct x hv ha
  exact ⟨out, ho.glPartition_eq, part, ho.describes, ho.isGLPartition⟩

/-- **Theorem 7** (the Győri–Lovász theorem under local connectivity). Under the local connectivity
condition with `∑_{t ∈ T} c_t = |V \ T|`, there is a connected partition `⟨V_t⟩_{t ∈ T}` of `V`
with `|V_t \ {t}| = c_t` for every `t ∈ T`. -/
theorem theorem_7 :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (c : V → ℕ),
      ∑ t ∈ T, c t = (univ \ T).card → SatisfiesLocalConnectivityCondition G T c →
      ∃ part : V → V, IsConnectedPartition G T part ∧
        ∀ t ∈ T, ((partOf part t).erase t).card = c t :=
  LocalConnectivity.theorem_7

/-- **Theorem 8** (incremental Győri–Lovász step under local connectivity). Under the local
connectivity condition, a connected packing with sizes `n_t ≤ c_t` and `n_{t₁} < c_{t₁}` can be
transformed into one whose size at `t₁` increases by `1` while all other sizes stay unchanged. -/
theorem theorem_8 :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (c : V → ℕ)
      (t₁ : V) (n : V → ℕ) (S : V → Finset V),
      SatisfiesLocalConnectivityCondition G T c → t₁ ∈ T → (∀ t ∈ T, n t ≤ c t) → n t₁ < c t₁ →
      IsConnectedPacking G T S n →
      ∃ S' : V → Finset V, IsConnectedPacking G T S' (Function.update n t₁ (n t₁ + 1)) :=
  LocalConnectivity.theorem_8

/-- **Proposition 3.2** (running time on the word RAM). Assuming Theorem 1.1 of [BCKLPPSS23]
(`MinCostFlow.MinCostFlowStatement`), a deterministic word-RAM program computes the terminals
essential for a fixed non-terminal `v` in `O((n + m)^{1 + o(1)})` instructions. -/
theorem proposition_3_2 :
    MinCostFlow.MinCostFlowStatement →
      ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ : ℕ) (K : ℝ)
        (ε : ℕ → ℝ),
        IsProposition32Program p k₀ K ε :=
  proposition_3_2_time

/-- **Proposition 3.6** (running time on the word RAM). Assuming Theorem 1.1 of [BCKLPPSS23]
(`MinCostFlow.MinCostFlowStatement`), a deterministic word-RAM program computes a minimum-cost
flow-essential split-assignment (or reports that none exists) in
`O(n(n + m)^{1 + o(1)} + (nk)^{1 + o(1)} log(n w_max) log n)` instructions. -/
theorem proposition_3_6 :
    MinCostFlow.MinCostFlowStatement →
      ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ : ℕ) (K : ℝ)
        (ε : ℕ → ℝ),
        IsProposition36Program p k₀ K ε :=
  proposition_3_6_time

/-- **Proposition 5.9** (running time on the word RAM). Assuming Theorem 1.1 of [BCKLPPSS23]
(`MinCostFlow.MinCostFlowStatement`), a deterministic word-RAM program runs Algorithm 4
(`GLWeightedPartition`) on every instance with positive weights that satisfies the Flow-Essential
Split-Assignment Condition, in `O(nkm^{2 + o(1)} + m(nk)^{1 + o(1)} log(n w_max) log n)`
instructions. -/
theorem proposition_5_9 :
    MinCostFlow.MinCostFlowStatement →
      ∃ (r : ℕ) (p : Cslib.WordRAM.Program Cslib.WordRAM.Basis.standard r) (k₀ : ℕ) (K : ℝ)
        (ε : ℕ → ℝ),
        IsProposition59Program p k₀ K ε :=
  (RAM.Step.proposition_5_9 : Proposition59Statement)

end Papers.arxiv_2608_30945

end
