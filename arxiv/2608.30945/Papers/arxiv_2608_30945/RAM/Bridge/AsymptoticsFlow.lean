/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsCore
public import Papers.arxiv_2608_30945.Statement.AlmostLinearFlow

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Flow-instance size predicates, per-call bounds, and Propositions 3.2 and 3.6

This file defines size-bound predicates for the three minimum-cost flow networks of
`Papers.arxiv_2608_30945.RAM.Bridge.Instances` (`EssentialFlowSize`,
`CompactEssentialFlowSize`, `SplitCostFlowSize`, `MatchingFlowSize`), proves per-call upper
bounds on `MinCostFlow.timeBound K ε I` for each family, and derives the asymptotic
running-time lemmas for Propositions 3.2 and 3.6 (`exists_prop32_time_bound` and
`exists_prop36_time_bound`).

Proposition 5.9 is proved in `Papers.arxiv_2608_30945.RAM.Bridge.Asymptotics`, which re-exports
this file and `AsymptoticsCore`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Filter Topology MinCostFlow

/-! ## Size hypotheses for the three flow instance families -/

/-- Size bounds satisfied by `essentialFlowInstance` on a graph with `n` vertices, `m` edges and
`k` terminals (`n' = 2n + 2`, `m' ≤ n + 2 + m + k`, `U' ≤ k + 1`, `C' = 1`). -/
structure EssentialFlowSize (I : MinCostFlow.Instance) (n m k : ℕ) : Prop where
  /-- Number of vertices in the vertex-splitting network. -/
  n_le : I.n ≤ 2 * n + 2
  /-- Number of arcs in the vertex-splitting network. -/
  m_le : I.m ≤ n + 2 + m + k
  /-- Maximum capacity or demand (`K = k + 1`). -/
  cap_le : I.maxCapacity ≤ k + 1
  /-- Maximum absolute cost (`1` on the return arc, `0` elsewhere). -/
  cost_le : I.maxCost ≤ 1

/-- Size bounds for `essentialFlowInstance` on a compacted subgraph in Operation (iii) of
Algorithm 4, where `k' ≤ m' ≤ m` and `n' ≤ k' + m' ≤ 2m`. -/
structure CompactEssentialFlowSize (I : MinCostFlow.Instance) (m : ℕ) : Prop where
  /-- Number of vertices in the compacted vertex-splitting network. -/
  n_le : I.n ≤ 4 * m + 2
  /-- Number of arcs in the compacted vertex-splitting network. -/
  m_le : I.m ≤ 4 * m + 2
  /-- Maximum capacity or demand (`k' + 1 ≤ m + 1`). -/
  cap_le : I.maxCapacity ≤ m + 1
  /-- Maximum absolute cost (`1` on the return arc, `0` elsewhere). -/
  cost_le : I.maxCost ≤ 1

/-- Convert `EssentialFlowSize I n' m' k'` on a subgraph satisfying `n' ≤ 2m`, `m' ≤ m`, `k' ≤ m`
into `CompactEssentialFlowSize I m`. -/
theorem EssentialFlowSize.toCompact {I : MinCostFlow.Instance} {n' m' k' m : ℕ}
    (h : EssentialFlowSize I n' m' k') (hn' : n' ≤ 2 * m) (hm' : m' ≤ m) (hk' : k' ≤ m) :
    CompactEssentialFlowSize I m :=
  ⟨by have := h.n_le; omega, by have := h.m_le; omega,
   by have := h.cap_le; omega, h.cost_le⟩

/-- Size bounds satisfied by `splitCostFlowInstance` on a weighted graph with `n` vertices, `k`
terminals and maximum non-terminal weight `wMax` (`n' = n + 2`, `m' ≤ n + nk + k`,
`U' ≤ n w_max` via `min c_t W`, `C' ≤ n`). -/
structure SplitCostFlowSize (I : MinCostFlow.Instance) (n k wMax : ℕ) : Prop where
  /-- Number of vertices in the bipartite flow network. -/
  n_le : I.n ≤ n + 2
  /-- Number of arcs in the bipartite flow network. -/
  m_le : I.m ≤ n + n * k + k
  /-- Maximum capacity or demand (at most `W ≤ n * wMax`). -/
  cap_le : I.maxCapacity ≤ n * wMax
  /-- Maximum absolute arc cost (`crt_v(t) ≤ n`). -/
  cost_le : I.maxCost ≤ n

/-- Size bounds satisfied by `matchingFlowInstance` in the matching tests of Proposition 5.9
(every terminal in `S` has a neighboring pre-terminal so `|S|, |PT(G, S)| ≤ m`, unit capacities
except the return arc of capacity `|S| ≤ k`, and cost `1` on the return arc). -/
structure MatchingFlowSize (I : MinCostFlow.Instance) (n m k : ℕ) : Prop where
  /-- Number of vertices in the matching flow network. -/
  n_le : I.n ≤ n + 2
  /-- Number of arcs in the matching flow network (`≤ 3m + 1`). -/
  m_le : I.m ≤ 3 * m + 1
  /-- Maximum capacity (unit capacities except the return arc `≤ k`). -/
  cap_le : I.maxCapacity ≤ k + 1
  /-- Maximum absolute cost (`1` on the return arc, `0` elsewhere). -/
  cost_le : I.maxCost ≤ 1

/-! ## Shared algebraic helpers -/

/-- Bound `K * a` by `max K 0 * b` whenever `a ≤ b`. -/
private theorem linear_term_le {K : ℝ} {a b : ℕ} (hab : a ≤ b) :
    K * (a : ℝ) ≤ max K 0 * (b : ℝ) := by
  have h1 : K * (a : ℝ) ≤ max K 0 * (a : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left K 0) (Nat.cast_nonneg a)
  have h2 : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_max_right K 0))

/-- Bound `Real.log (c + 2)` by `Real.log 3` whenever `c ≤ 1`. -/
private theorem log_le_log_three {c : ℕ} (hc : c ≤ 1) :
    Real.log ((c : ℝ) + 2) ≤ Real.log 3 := by
  have h : (c : ℝ) + 2 ≤ 3 := by
    have : c + 2 ≤ 3 := by omega
    exact_mod_cast this
  exact Real.log_le_log (by positivity) h

/-- Bound `Real.log (u + 2)` by `2 * Real.log (k + 2)` whenever `u ≤ k + 1`. -/
private theorem log_add_two_le_two_mul_log {u k : ℕ} (hu : u ≤ k + 1) :
    Real.log ((u : ℝ) + 2) ≤ 2 * Real.log ((k : ℝ) + 2) := by
  have h1 : u + 2 ≤ (k + 2) ^ 2 := by
    have : (k + 2) ^ 2 = k * k + 4 * k + 4 := by ring
    omega
  have h1R : (u : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ 2 := by exact_mod_cast h1
  calc Real.log ((u : ℝ) + 2) ≤ Real.log (((k : ℝ) + 2) ^ 2) :=
        Real.log_le_log (by positivity) h1R
    _ = ((2 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2) := Real.log_pow _ 2
    _ = 2 * Real.log ((k : ℝ) + 2) := by norm_num

/-- Absorb `(a + 2) * (log (u + 2) + log (v + 2))` into
`(2 / log 2) * ((a + 2) ^ (1 + e) * log (u + 2) * log (v + 2))` whenever `0 ≤ e`. -/
theorem mul_log_add_log_le {a u v : ℕ} {e : ℝ} (he : 0 ≤ e) :
    ((a : ℝ) + 2) * (Real.log ((u : ℝ) + 2) + Real.log ((v : ℝ) + 2)) ≤
      (2 * (Real.log 2)⁻¹) *
        (((a : ℝ) + 2) ^ (1 + e) * Real.log ((u : ℝ) + 2) * Real.log ((v : ℝ) + 2)) := by
  have hLu : 0 < Real.log ((u : ℝ) + 2) := log_add_two_pos u
  have hLv : 0 < Real.log ((v : ℝ) + 2) := log_add_two_pos v
  have h1 : Real.log ((u : ℝ) + 2) ≤
      (Real.log 2)⁻¹ * (Real.log ((u : ℝ) + 2) * Real.log ((v : ℝ) + 2)) := by
    have h := le_mul_of_one_le_right (le_of_lt hLu) (one_le_inv_log_two_mul_log v)
    linarith
  have h2 : Real.log ((v : ℝ) + 2) ≤
      (Real.log 2)⁻¹ * (Real.log ((u : ℝ) + 2) * Real.log ((v : ℝ) + 2)) := by
    have h := le_mul_of_one_le_left (le_of_lt hLv) (one_le_inv_log_two_mul_log u)
    linarith
  have hr := add_two_le_rpow_one_add a he
  have hsum : Real.log ((u : ℝ) + 2) + Real.log ((v : ℝ) + 2) ≤
      (2 * (Real.log 2)⁻¹) * (Real.log ((u : ℝ) + 2) * Real.log ((v : ℝ) + 2)) := by linarith
  have hm1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (a : ℝ) + 2)
  have hprod_nn : 0 ≤ (2 * (Real.log 2)⁻¹) *
      (Real.log ((u : ℝ) + 2) * Real.log ((v : ℝ) + 2)) :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (le_of_lt (Real.log_pos (by norm_num)))))
      (mul_nonneg (le_of_lt hLu) (le_of_lt hLv))
  have hm2 := mul_le_mul_of_nonneg_right hr hprod_nn
  linarith

/-- Generic single-call `timeBound` bound when `I.n ≤ c * (x + 2)`, `I.m ≤ a * x + b`,
`I.maxCapacity ≤ x + 1`, and `I.maxCost ≤ 1`. -/
private theorem exists_timeBound_unit_cost {K : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (c a b : ℕ) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness (fun K' ε' =>
      ∀ (I : MinCostFlow.Instance) (x : ℕ),
        I.n ≤ c * (x + 2) → I.m ≤ a * x + b → I.maxCapacity ≤ x + 1 → I.maxCost ≤ 1 →
        timeBound K ε I ≤ K' * ((x : ℝ) + 2) ^ (1 + ε' x)) K' ε' := by
  obtain ⟨K₁, ε₁, h₁⟩ := exists_rpow_change_of_var hε a b
  let Klog : ℝ := (2 * (1 + 1 + 1 + 2 : ℕ) : ℝ) * Real.log 3
  let K' : ℝ := max 1 ((c : ℝ) * max K 0 + K₁ * Klog)
  let ε' : ℕ → ℝ := fun x => ε₁ x + logExp x
  have hε'_nn : ∀ x, 0 ≤ ε' x := fun x => add_nonneg (h₁.nonneg x) (logExp_nonneg x)
  have hε'_t : Tendsto ε' atTop (𝓝 0) := tendsto_add_zero_of_tendsto h₁.tendsto tendsto_logExp
  refine ⟨K', ε', le_max_left _ _, hε'_nn, hε'_t, fun I x hn hm hcap hcost => ?_⟩
  have hlin : K * (I.n : ℝ) ≤ (c : ℝ) * max K 0 * ((x : ℝ) + 2) ^ (1 + ε' x) := by
    have hK := linear_term_le (K := K) hn
    have hcast : ((c * (x + 2) : ℕ) : ℝ) = (c : ℝ) * ((x : ℝ) + 2) := by push_cast; ring
    rw [hcast] at hK
    have hr := add_two_le_rpow_one_add x (hε'_nn x)
    have hnn : 0 ≤ (c : ℝ) * max K 0 := mul_nonneg (Nat.cast_nonneg c) (le_max_right K 0)
    calc K * (I.n : ℝ) ≤ (c : ℝ) * max K 0 * ((x : ℝ) + 2) := by linarith
      _ ≤ (c : ℝ) * max K 0 * ((x : ℝ) + 2) ^ (1 + ε' x) := mul_le_mul_of_nonneg_left hr hnn
  have hcap' : I.maxCapacity ≤ 1 * x ^ 1 + 1 := by simp only [pow_one, one_mul]; exact hcap
  have hpow := h₁.bound x I.m hm
  have hlogU : Real.log ((I.maxCapacity : ℝ) + 2) ≤
      (2 * (1 + 1 + 1 + 2 : ℕ) : ℝ) * ((x : ℝ) + 2) ^ logExp x := log_poly_le_rpow hcap'
  have hlogC : Real.log ((I.maxCost : ℝ) + 2) ≤ Real.log 3 := log_le_log_three hcost
  have hnn1 : 0 ≤ K₁ * ((x : ℝ) + 2) ^ (1 + ε₁ x) :=
    mul_nonneg h₁.nonneg_const (Real.rpow_nonneg (by positivity) _)
  have hnn2 : 0 ≤ (2 * (1 + 1 + 1 + 2 : ℕ) : ℝ) * ((x : ℝ) + 2) ^ logExp x :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have h1 := mul_le_mul hpow hlogU (le_of_lt (log_add_two_pos _)) hnn1
  have h2 := mul_le_mul h1 hlogC (le_of_lt (log_add_two_pos _)) (mul_nonneg hnn1 hnn2)
  have hrpow : ((x : ℝ) + 2) ^ (1 + ε₁ x) * ((x : ℝ) + 2) ^ logExp x =
      ((x : ℝ) + 2) ^ (1 + ε' x) := by
    rw [rpow_mul_rpow_add_two, add_assoc]
  have hmain : ((I.m : ℝ) + 2) ^ (1 + ε I.m) * Real.log ((I.maxCapacity : ℝ) + 2) *
      Real.log ((I.maxCost : ℝ) + 2) ≤ (K₁ * Klog) * ((x : ℝ) + 2) ^ (1 + ε' x) := by
    calc ((I.m : ℝ) + 2) ^ (1 + ε I.m) * Real.log ((I.maxCapacity : ℝ) + 2) *
          Real.log ((I.maxCost : ℝ) + 2)
        ≤ (K₁ * ((x : ℝ) + 2) ^ (1 + ε₁ x)) *
            ((2 * (1 + 1 + 1 + 2 : ℕ) : ℝ) * ((x : ℝ) + 2) ^ logExp x) * Real.log 3 := h2
      _ = (K₁ * Klog) * (((x : ℝ) + 2) ^ (1 + ε₁ x) * ((x : ℝ) + 2) ^ logExp x) := by ring
      _ = (K₁ * Klog) * ((x : ℝ) + 2) ^ (1 + ε' x) := by rw [hrpow]
  have hsum : timeBound K ε I ≤ ((c : ℝ) * max K 0 + K₁ * Klog) * ((x : ℝ) + 2) ^ (1 + ε' x) := by
    dsimp only [timeBound]
    linarith
  exact le_trans hsum (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (by positivity) _))

/-! ## Single-call `timeBound` lemmas -/

/-- Per-call bound on `MinCostFlow.timeBound K ε I` for `EssentialFlowSize I n m k` with `k ≤ n`:
bounded by `K' * (n + m + 2) ^ (1 + ε' (n + m))`. -/
theorem exists_timeBound_essential {K : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness (fun K' ε' =>
      ∀ (I : MinCostFlow.Instance) (n m k : ℕ), k ≤ n → EssentialFlowSize I n m k →
        timeBound K ε I ≤ K' * ((n : ℝ) + m + 2) ^ (1 + ε' (n + m))) K' ε' := by
  obtain ⟨K', ε', h⟩ := exists_timeBound_unit_cost (K := K) hε 2 2 2
  refine ⟨K', ε', h.one_le, h.nonneg, h.tendsto, fun I n m k hk hsz => ?_⟩
  have hn : I.n ≤ 2 * (n + m + 2) := by have := hsz.n_le; omega
  have hm : I.m ≤ 2 * (n + m) + 2 := by have := hsz.m_le; omega
  have hcap : I.maxCapacity ≤ (n + m) + 1 := by have := hsz.cap_le; omega
  have hb := h.bound I (n + m) hn hm hcap hsz.cost_le
  have hbase : (((n + m : ℕ) : ℝ) + 2) = (n : ℝ) + m + 2 := by push_cast; ring
  rwa [hbase] at hb

/-- Per-call bound on `MinCostFlow.timeBound K ε I` for `CompactEssentialFlowSize I m`
(Operation (iii) of Proposition 5.9): bounded by `K' * (m + 2) ^ (1 + ε' m)`. -/
theorem exists_timeBound_essential_compact {K : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness (fun K' ε' =>
      ∀ (I : MinCostFlow.Instance) (m : ℕ), CompactEssentialFlowSize I m →
        timeBound K ε I ≤ K' * ((m : ℝ) + 2) ^ (1 + ε' m)) K' ε' := by
  obtain ⟨K', ε', h⟩ := exists_timeBound_unit_cost (K := K) hε 4 4 2
  refine ⟨K', ε', h.one_le, h.nonneg, h.tendsto, fun I m hsz => ?_⟩
  have hn : I.n ≤ 4 * (m + 2) := by have := hsz.n_le; omega
  exact h.bound I m hn hsz.m_le hsz.cap_le hsz.cost_le

/-- Helper bounding `K * I.n` for `SplitCostFlowSize` against the split-cost target term. -/
private theorem splitCost_linear_le {K : ℝ} {I : MinCostFlow.Instance} {n k wMax : ℕ} {e : ℝ}
    (he : 0 ≤ e) (hn : I.n ≤ n * k + 2) :
    K * (I.n : ℝ) ≤ (max K 0 * (Real.log 2)⁻¹ * (Real.log 2)⁻¹) *
      (((n : ℝ) * k + 2) ^ (1 + e) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) := by
  have hK := linear_term_le (K := K) hn
  have hcast : ((n * k + 2 : ℕ) : ℝ) = ((n * k : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hK
  have hr := add_two_le_rpow_one_add (n * k) he
  have hL1 : 1 ≤ (Real.log 2)⁻¹ * Real.log ((n : ℝ) * wMax + 2) := by
    simpa only [Nat.cast_mul] using one_le_inv_log_two_mul_log (n * wMax)
  have hL2 : 1 ≤ (Real.log 2)⁻¹ * Real.log ((n : ℝ) + 2) := one_le_inv_log_two_mul_log n
  have hnn1 : 0 ≤ max K 0 * (((n * k : ℕ) : ℝ) + 2) ^ (1 + e) :=
    mul_nonneg (le_max_right K 0) (Real.rpow_nonneg (by positivity) _)
  have hstep1 : K * (I.n : ℝ) ≤ max K 0 * (((n * k : ℕ) : ℝ) + 2) ^ (1 + e) :=
    le_trans hK (mul_le_mul_of_nonneg_left hr (le_max_right K 0))
  have ha := le_mul_of_one_le_right hnn1 hL1
  have hb := le_mul_of_one_le_right (le_trans hnn1 ha) hL2
  have hstep2 := le_trans (le_trans hstep1 ha) hb
  have hbase : ((n * k : ℕ) : ℝ) = (n : ℝ) * k := Nat.cast_mul n k
  rw [hbase] at hstep2
  linarith

/-- Per-call bound on `MinCostFlow.timeBound K ε I` for `SplitCostFlowSize I n k wMax`
(Propositions 3.6 and 5.9). Requires `k ≤ n` and `n ≤ n * k` (i.e. `n = 0 ∨ 1 ≤ k`, which holds
for every valid instance with positive non-terminal weights). -/
theorem exists_timeBound_splitCost {K : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness (fun K' ε' =>
      ∀ (I : MinCostFlow.Instance) (n k wMax : ℕ), k ≤ n → n ≤ n * k →
        SplitCostFlowSize I n k wMax →
        timeBound K ε I ≤ K' * (((n : ℝ) * k + 2) ^ (1 + ε' (n * k)) *
          Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2))) K' ε' := by
  obtain ⟨K₁, ε₁, h₁⟩ := exists_rpow_change_of_var hε 3 0
  let Klin : ℝ := max K 0 * (Real.log 2)⁻¹ * (Real.log 2)⁻¹
  let K' : ℝ := max 1 (Klin + K₁)
  refine ⟨K', ε₁, le_max_left _ _, h₁.nonneg, h₁.tendsto, fun I n k wMax hk hnk hsz => ?_⟩
  have hm : I.m ≤ 3 * (n * k) + 0 := by have := hsz.m_le; omega
  have hn : I.n ≤ n * k + 2 := by have := hsz.n_le; omega
  have hlin := splitCost_linear_le (K := K) (wMax := wMax) (h₁.nonneg (n * k)) hn
  have hpow := h₁.bound (n * k) I.m hm
  have hlogU : Real.log ((I.maxCapacity : ℝ) + 2) ≤ Real.log ((n : ℝ) * wMax + 2) := by
    have h : (I.maxCapacity : ℝ) + 2 ≤ ((n * wMax : ℕ) : ℝ) + 2 := by
      have := hsz.cap_le; exact_mod_cast Nat.add_le_add_right this 2
    simpa only [Nat.cast_mul] using Real.log_le_log (by positivity) h
  have hlogC : Real.log ((I.maxCost : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) := by
    have h : (I.maxCost : ℝ) + 2 ≤ (n : ℝ) + 2 := by
      have := hsz.cost_le; exact_mod_cast Nat.add_le_add_right this 2
    exact Real.log_le_log (by positivity) h
  have hlogU_pos : 0 < Real.log ((n : ℝ) * wMax + 2) := by
    simpa only [Nat.cast_mul] using log_add_two_pos (n * wMax)
  have hlogC_pos : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
  have h1 := mul_le_mul hpow hlogU (le_of_lt (log_add_two_pos _))
    (mul_nonneg h₁.nonneg_const (Real.rpow_nonneg (by positivity) _))
  have h2 := mul_le_mul h1 hlogC (le_of_lt (log_add_two_pos _))
    (mul_nonneg (mul_nonneg h₁.nonneg_const (Real.rpow_nonneg (by positivity) _))
      (le_of_lt hlogU_pos))
  have hbase : ((n * k : ℕ) : ℝ) = (n : ℝ) * k := Nat.cast_mul n k
  rw [hbase] at h2
  have hsum : timeBound K ε I ≤ (Klin + K₁) * (((n : ℝ) * k + 2) ^ (1 + ε₁ (n * k)) *
      Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) := by
    dsimp only [timeBound, Klin]
    linarith
  exact le_trans hsum (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt hlogU_pos))
      (le_of_lt hlogC_pos)))

/-- Per-call bound on `MinCostFlow.timeBound K ε I` for `MatchingFlowSize I n m k`
(matching tests of Proposition 5.9). -/
theorem exists_timeBound_matching {K : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness (fun K' ε' =>
      ∀ (I : MinCostFlow.Instance) (n m k : ℕ), MatchingFlowSize I n m k →
        timeBound K ε I ≤ K' * (((n : ℝ) + 2) +
          ((m : ℝ) + 2) ^ (1 + ε' m) * Real.log ((k : ℝ) + 2))) K' ε' := by
  obtain ⟨K₁, ε₁, h₁⟩ := exists_rpow_change_of_var hε 3 1
  let Kmain : ℝ := 2 * Real.log 3 * K₁
  let K' : ℝ := max 1 (max (max K 0) Kmain)
  have hK_le : max K 0 ≤ K' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKm_le : Kmain ≤ K' := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K', ε₁, le_max_left _ _, h₁.nonneg, h₁.tendsto, fun I n m k hsz => ?_⟩
  have hlin : K * (I.n : ℝ) ≤ max K 0 * ((n : ℝ) + 2) := by
    have hK := linear_term_le (K := K) hsz.n_le
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hK
  have hpow : ((I.m : ℝ) + 2) ^ (1 + ε I.m) ≤ K₁ * ((m : ℝ) + 2) ^ (1 + ε₁ m) :=
    h₁.bound m I.m hsz.m_le
  have hlogU : Real.log ((I.maxCapacity : ℝ) + 2) ≤ 2 * Real.log ((k : ℝ) + 2) :=
    log_add_two_le_two_mul_log hsz.cap_le
  have hlogC : Real.log ((I.maxCost : ℝ) + 2) ≤ Real.log 3 := log_le_log_three hsz.cost_le
  have hlogk_pos : 0 < Real.log ((k : ℝ) + 2) := log_add_two_pos k
  have h1 := mul_le_mul hpow hlogU (le_of_lt (log_add_two_pos _))
    (mul_nonneg h₁.nonneg_const (Real.rpow_nonneg (by positivity) _))
  have h2 := mul_le_mul h1 hlogC (le_of_lt (log_add_two_pos _))
    (mul_nonneg (mul_nonneg h₁.nonneg_const (Real.rpow_nonneg (by positivity) _)) (by positivity))
  have hmain : ((I.m : ℝ) + 2) ^ (1 + ε I.m) * Real.log ((I.maxCapacity : ℝ) + 2) *
      Real.log ((I.maxCost : ℝ) + 2) ≤
      Kmain * (((m : ℝ) + 2) ^ (1 + ε₁ m) * Real.log ((k : ℝ) + 2)) := by
    calc ((I.m : ℝ) + 2) ^ (1 + ε I.m) * Real.log ((I.maxCapacity : ℝ) + 2) *
          Real.log ((I.maxCost : ℝ) + 2)
        ≤ (K₁ * ((m : ℝ) + 2) ^ (1 + ε₁ m)) * (2 * Real.log ((k : ℝ) + 2)) * Real.log 3 := h2
      _ = Kmain * (((m : ℝ) + 2) ^ (1 + ε₁ m) * Real.log ((k : ℝ) + 2)) := by ring
  have h1' := le_trans hlin (mul_le_mul_of_nonneg_right hK_le (by positivity))
  have h2' := le_trans hmain (mul_le_mul_of_nonneg_right hKm_le
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt hlogk_pos)))
  dsimp only [timeBound]
  linarith

/-- Stronger per-call bound for a matching flow instance when `I.maxCapacity ≤ m + 1`:
the logarithmic factor is directly absorbed into `(m + 2) ^ (1 + ε' m)`. -/
theorem exists_timeBound_matching_cap_le_m {K : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness (fun K' ε' =>
      ∀ (I : MinCostFlow.Instance) (n m : ℕ),
        I.n ≤ n + 2 → I.m ≤ 3 * m + 1 → I.maxCapacity ≤ m + 1 → I.maxCost ≤ 1 →
        timeBound K ε I ≤ K' * (((n : ℝ) + 2) + ((m : ℝ) + 2) ^ (1 + ε' m))) K' ε' := by
  obtain ⟨K₁, ε₁, h₁⟩ := exists_timeBound_matching (K := K) hε
  let K' : ℝ := max 1 (2 * K₁)
  let ε' : ℕ → ℝ := fun x => ε₁ x + logExp x
  have hε'_nn : ∀ x, 0 ≤ ε' x := fun x => add_nonneg (h₁.nonneg x) (logExp_nonneg x)
  have hε'_t : Tendsto ε' atTop (𝓝 0) := tendsto_add_zero_of_tendsto h₁.tendsto tendsto_logExp
  refine ⟨K', ε', le_max_left _ _, hε'_nn, hε'_t, fun I n m hn hm hcap hcost => ?_⟩
  have hbase := h₁.bound I n m m ⟨hn, hm, hcap, hcost⟩
  have hlog := log_add_two_le_rpow m
  have hrpow : ((m : ℝ) + 2) ^ (1 + ε₁ m) * Real.log ((m : ℝ) + 2) ≤
      2 * ((m : ℝ) + 2) ^ (1 + ε' m) := by
    have hmul := mul_le_mul_of_nonneg_left hlog
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2) (1 + ε₁ m))
    have heq : ((m : ℝ) + 2) ^ (1 + ε₁ m) * (2 * ((m : ℝ) + 2) ^ logExp m) =
        2 * ((m : ℝ) + 2) ^ (1 + ε' m) := by
      calc ((m : ℝ) + 2) ^ (1 + ε₁ m) * (2 * ((m : ℝ) + 2) ^ logExp m)
          = 2 * (((m : ℝ) + 2) ^ (1 + ε₁ m) * ((m : ℝ) + 2) ^ logExp m) := by ring
        _ = 2 * ((m : ℝ) + 2) ^ (1 + ε' m) := by rw [rpow_mul_rpow_add_two, add_assoc]
    rwa [heq] at hmul
  have h2K₁ : 2 * K₁ ≤ K' := le_max_right _ _
  have hstep : K₁ * (((n : ℝ) + 2) + ((m : ℝ) + 2) ^ (1 + ε₁ m) * Real.log ((m : ℝ) + 2)) ≤
      (2 * K₁) * (((n : ℝ) + 2) + ((m : ℝ) + 2) ^ (1 + ε' m)) := by
    have hnn : 0 ≤ (n : ℝ) + 2 := by positivity
    have h := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((n : ℝ) + 2)) hrpow) h₁.nonneg_const
    linarith [mul_nonneg h₁.nonneg_const hnn]
  exact le_trans (le_trans hbase hstep) (mul_le_mul_of_nonneg_right h2K₁
    (add_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)))

/-! ## Asymptotic bounds for Propositions 3.2 and 3.6 -/

/-- Asymptotic bound for **Proposition 3.2**: one flow call on an essential-terminal network
(`n' ≤ 2n + 2`, `m' ≤ n + 2 + m + k`, `U' ≤ k + 1`, `C' ≤ 1`) plus `O(n + m + 1)` linear work
is bounded by `K' * (n + m + 2) ^ (1 + ε' (n + m))`. -/
theorem exists_prop32_time_bound {K C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness (fun K' ε' =>
      ∀ (I : MinCostFlow.Instance) (n m k : ℕ), k ≤ n → EssentialFlowSize I n m k →
        C₁ * timeBound K ε I + C₂ * ((n : ℝ) + m + 1) ≤
          K' * ((n : ℝ) + m + 2) ^ (1 + ε' (n + m))) K' ε' := by
  obtain ⟨K₁, ε₁, h₁⟩ := exists_timeBound_essential (K := K) hε
  let K' : ℝ := max 1 (C₁ * K₁ + C₂)
  refine ⟨K', ε₁, le_max_left _ _, h₁.nonneg, h₁.tendsto, fun I n m k hk hsz => ?_⟩
  have hflow := mul_le_mul_of_nonneg_left (h₁.bound I n m k hk hsz) hC₁
  have hlin : (n : ℝ) + m + 1 ≤ ((n : ℝ) + m + 2) ^ (1 + ε₁ (n + m)) := by
    have hbase : (((n + m : ℕ) : ℝ) + 2) = (n : ℝ) + m + 2 := by push_cast; ring
    have hr := add_two_le_rpow_one_add (n + m) (h₁.nonneg (n + m))
    rw [hbase] at hr
    linarith
  have hlin' := mul_le_mul_of_nonneg_left hlin hC₂
  have hsum : C₁ * timeBound K ε I + C₂ * ((n : ℝ) + m + 1) ≤
      (C₁ * K₁ + C₂) * ((n : ℝ) + m + 2) ^ (1 + ε₁ (n + m)) := by linarith
  exact le_trans hsum (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (by positivity) _))

/-- Helper bounding the sum of at most `n` essential-terminal calls in Proposition 3.6. -/
private theorem prop36_ess_sum_le {K K₁ : ℝ} {ε ε₁ ε' : ℕ → ℝ}
    (hK₁ : 0 ≤ K₁) (hε₁ : ∀ x, ε₁ x ≤ ε' x)
    (hbound : ∀ I n m k, k ≤ n → EssentialFlowSize I n m k →
      timeBound K ε I ≤ K₁ * ((n : ℝ) + m + 2) ^ (1 + ε₁ (n + m)))
    {essCalls : List MinCostFlow.Instance} {n m k : ℕ}
    (hk : k ≤ n) (hlen : essCalls.length ≤ n)
    (hess : ∀ I ∈ essCalls, EssentialFlowSize I n m k) :
    (essCalls.map (timeBound K ε)).sum ≤
      K₁ * (((n : ℝ) + 2) * ((n : ℝ) + m + 2) ^ (1 + ε' (n + m))) := by
  have hsum := list_sum_le_length_mul essCalls (timeBound K ε)
    (fun I hI => hbound I n m k hk (hess I hI))
  have hlenR : (essCalls.length : ℝ) ≤ (n : ℝ) + 2 := by
    have : essCalls.length ≤ n + 2 := by omega
    exact_mod_cast this
  have hexp : ((n : ℝ) + m + 2) ^ (1 + ε₁ (n + m)) ≤ ((n : ℝ) + m + 2) ^ (1 + ε' (n + m)) := by
    have hbase : (((n + m : ℕ) : ℝ) + 2) = (n : ℝ) + m + 2 := by push_cast; ring
    rw [← hbase]
    exact rpow_mono_exp (n + m) (add_le_add (le_refl (1 : ℝ)) (hε₁ (n + m)))
  have h1 := mul_le_mul hlenR (mul_le_mul_of_nonneg_left hexp hK₁)
    (mul_nonneg hK₁ (Real.rpow_nonneg (by positivity) _)) (by positivity)
  linarith [le_trans hsum h1]

/-- Helper lifting `exists_timeBound_splitCost` to a larger exponent `ε' ≥ ε₂`. -/
private theorem prop36_split_lift {K K₂ : ℝ} {ε ε₂ ε' : ℕ → ℝ}
    (hK₂ : 0 ≤ K₂) (hε₂ : ∀ x, ε₂ x ≤ ε' x)
    (hbound : ∀ I n k wMax, k ≤ n → n ≤ n * k → SplitCostFlowSize I n k wMax →
      timeBound K ε I ≤ K₂ * (((n : ℝ) * k + 2) ^ (1 + ε₂ (n * k)) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)))
    {I_split : MinCostFlow.Instance} {n k wMax : ℕ}
    (hk : k ≤ n) (hnk : n ≤ n * k) (hsplit : SplitCostFlowSize I_split n k wMax) :
    timeBound K ε I_split ≤
      K₂ * (((n : ℝ) * k + 2) ^ (1 + ε' (n * k)) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) := by
  have hs := hbound I_split n k wMax hk hnk hsplit
  have hexp : ((n : ℝ) * k + 2) ^ (1 + ε₂ (n * k)) ≤ ((n : ℝ) * k + 2) ^ (1 + ε' (n * k)) := by
    have hbase : (((n * k : ℕ) : ℝ) + 2) = (n : ℝ) * k + 2 := by push_cast; ring
    rw [← hbase]
    exact rpow_mono_exp (n * k) (add_le_add (le_refl (1 : ℝ)) (hε₂ (n * k)))
  have hlogs_nn : 0 ≤ Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2) :=
    mul_nonneg (le_of_lt (by simpa only [Nat.cast_mul] using log_add_two_pos (n * wMax)))
      (le_of_lt (log_add_two_pos n))
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hlogs_nn) hK₂
  linarith

/-- Asymptotic bound for **Proposition 3.6**: at most `n` essential-terminal flow calls plus one
min-cost split-assignment flow call plus linear and multi-word overhead is bounded by
`K' * ((n + 2) * (n + m + 2) ^ (1 + ε' (n + m)) +`
`(nk + 2) ^ (1 + ε' (nk)) * log (n wMax + 2) * log (n + 2))`. -/
theorem exists_prop36_time_bound {K C₁ C₂ C₃ : ℝ} {ε : ℕ → ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness (fun K' ε' =>
      ∀ (essCalls : List MinCostFlow.Instance) (I_split : MinCostFlow.Instance)
        (n m k wMax : ℕ),
        k ≤ n → n ≤ n * k →
        essCalls.length ≤ n →
        (∀ I ∈ essCalls, EssentialFlowSize I n m k) →
        SplitCostFlowSize I_split n k wMax →
        C₁ * ((essCalls.map (timeBound K ε)).sum + timeBound K ε I_split) +
          C₂ * ((n : ℝ) + 2) * ((n : ℝ) + m + 2) +
          C₃ * ((n : ℝ) * k + 2) *
            (Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2)) ≤
          K' * (((n : ℝ) + 2) * ((n : ℝ) + m + 2) ^ (1 + ε' (n + m)) +
            ((n : ℝ) * k + 2) ^ (1 + ε' (n * k)) *
              Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2))) K' ε' := by
  obtain ⟨K₁, ε₁, h₁⟩ := exists_timeBound_essential (K := K) hε
  obtain ⟨K₂, ε₂, h₂⟩ := exists_timeBound_splitCost (K := K) hε
  let ε' : ℕ → ℝ := fun x => max (ε₁ x) (ε₂ x)
  have hε'_nn : ∀ x, 0 ≤ ε' x := fun x => le_trans (h₁.nonneg x) (le_max_left _ _)
  have hε'_t : Tendsto ε' atTop (𝓝 0) := tendsto_max_zero_of_tendsto h₁.tendsto h₂.tendsto
  let Ka : ℝ := C₁ * K₁ + C₂
  let Kb : ℝ := C₁ * K₂ + C₃ * (2 * (Real.log 2)⁻¹)
  let K' : ℝ := max 1 (max Ka Kb)
  refine ⟨K', ε', le_max_left _ _, hε'_nn, hε'_t,
    fun essCalls I_split n m k wMax hk hnk hlen hess hsplit => ?_⟩
  let A : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + m + 2) ^ (1 + ε' (n + m))
  let B : ℝ := ((n : ℝ) * k + 2) ^ (1 + ε' (n * k)) *
    Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (le_of_lt (by simpa only [Nat.cast_mul] using log_add_two_pos (n * wMax))))
    (le_of_lt (log_add_two_pos n))
  have hess_sum : (essCalls.map (timeBound K ε)).sum ≤ K₁ * A :=
    prop36_ess_sum_le h₁.nonneg_const (fun x => le_max_left _ _) h₁.bound hk hlen hess
  have hsplit_le : timeBound K ε I_split ≤ K₂ * B :=
    prop36_split_lift h₂.nonneg_const (fun x => le_max_right _ _) h₂.bound hk hnk hsplit
  have hlinA : ((n : ℝ) + 2) * ((n : ℝ) + m + 2) ≤ A := by
    have hbase : (((n + m : ℕ) : ℝ) + 2) = (n : ℝ) + m + 2 := by push_cast; ring
    have hr := add_two_le_rpow_one_add (n + m) (hε'_nn (n + m))
    rw [hbase] at hr
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hlinB : ((n : ℝ) * k + 2) *
      (Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2)) ≤ (2 * (Real.log 2)⁻¹) * B := by
    have h := mul_log_add_log_le (a := n * k) (u := n * wMax) (v := n) (hε'_nn (n * k))
    simpa only [Nat.cast_mul] using h
  have hKa : Ka ≤ K' := le_trans (le_max_left Ka Kb) (le_max_right _ _)
  have hKb : Kb ≤ K' := le_trans (le_max_right Ka Kb) (le_max_right _ _)
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hess_sum hsplit_le) hC₁
  have h2 := mul_le_mul_of_nonneg_left hlinA hC₂
  have h3 := mul_le_mul_of_nonneg_left hlinB hC₃
  have ha := mul_le_mul_of_nonneg_right hKa hA_nn
  have hb := mul_le_mul_of_nonneg_right hKb hB_nn
  dsimp only [Ka, Kb] at ha hb
  linarith

end Papers.arxiv_2608_30945.RAM
