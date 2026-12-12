/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsFlow
public import Papers.arxiv_2608_30945.RAM.Bridge.Essential
public import Papers.arxiv_2608_30945.RAM.Bridge.SplitCost
public import Papers.arxiv_2608_30945.RAM.SplitCost.NetworkMath
public import Papers.arxiv_2608_30945.Statement.RunningTime

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.IO.InputDefs

/-!
# `SplitCostInput` and `GLWState` bounds for Proposition 3.6 and Algorithm 4

Specializes the general flow-network bounds of `RAM/SplitCost/NetworkMath.lean` to
`SplitCostInput` (Proposition 3.6) and `Algorithm.GLWState` (Proposition 5.9):

* `splitCostInput_n_eq_zero_or_terminals_pos`, `splitCostInput_n_le_mul_k`: `n ≤ n * k` and `k ≤ n`.
* `splitCostInput_splitCostFlowSize`, `splitCostInput_essentialFlowSize`,
  `glwState_splitCostFlowSize`: `SplitCostFlowSize` and `EssentialFlowSize` witnesses for
  `exists_prop36_time_bound`.
* `splitCostInput_bitLength_le_two_mul_sq`, `splitCostInput_two_pow_limbWidth_le`,
  `splitCostInput_totalWeight_le`, `splitCostInput_totalWeight_numBits_le`,
  `splitCostInput_splitCost_encode_size_le_cube`, `splitCostInput_essential_encode_size_le_sq`:
  polynomial bounds in `x.words.length` used to choose the word-width multiplier `k₀` for
  Proposition 3.6.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open MinCostFlow Lib Finset

/-! ## Specializations to `SplitCostInput` -/

/-- In a valid `SplitCostInput`, either `n = 0` or there is at least one terminal (`1 ≤ k`).
Hence `x.n ≤ x.n * x.terminals.length` always holds. -/
theorem splitCostInput_n_eq_zero_or_terminals_pos {x : SplitCostInput} (hx : x.IsValid) :
    x.n = 0 ∨ 1 ≤ x.terminals.length := by
  by_cases hk : x.terminals.length = 0
  · left
    have hts : x.terminals = [] := List.eq_nil_of_length_eq_zero hk
    have hT : x.weighted.terminalSet = ∅ := by
      ext v
      unfold WeightedInstance.terminalSet terminalSetOf
      rw [Finset.mem_filter]
      have hts' : x.weighted.terminals = [] := hts
      simp only [Finset.mem_univ, true_and, hts', List.not_mem_nil, Finset.notMem_empty]
    have hfit := hx.weightFitsCapacity
    rw [WeightFitsCapacity, hT, Finset.sum_empty, Finset.sdiff_empty] at hfit
    have hzero : ∑ v : Fin x.n, x.weighted.weight v = 0 := Nat.eq_zero_of_le_zero hfit
    by_contra hn
    have hv0 : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin x.n) ∉ x.weighted.terminalSet := by
      rw [hT]; exact Finset.notMem_empty _
    have hpos := hx.hasPositiveWeights ⟨0, Nat.pos_of_ne_zero hn⟩ hv0
    have hle : x.weighted.weight ⟨0, Nat.pos_of_ne_zero hn⟩ ≤
        ∑ v : Fin x.n, x.weighted.weight v :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  · right; omega

/-- Every valid `SplitCostInput` satisfies `x.n ≤ x.n * x.terminals.length` and
`x.terminals.length ≤ x.n`. -/
theorem splitCostInput_n_le_mul_k {x : SplitCostInput} (hx : x.IsValid) :
    x.n ≤ x.n * x.terminals.length ∧ x.terminals.length ≤ x.n := by
  refine ⟨?_, length_le_of_nodup_lt hx.isValid.data.terminals_nodup hx.isValid.data.terminals_lt⟩
  rcases splitCostInput_n_eq_zero_or_terminals_pos hx with hn0 | hk1
  · rw [hn0, zero_mul]
  · exact Nat.le_mul_of_pos_right _ hk1

/-- Every non-terminal weight of a `SplitCostInput` is at most `maxWeight`. -/
theorem splitCostInput_weight_le_maxWeight {x : SplitCostInput} {v : ℕ}
    (hv : v ∈ splitCostInputNonterminals x) :
    x.weights.getD v 0 ≤ maxWeight x.weighted.terminalSet x.weighted.weight := by
  obtain ⟨hv_r, hv_nt⟩ := List.mem_filter.mp hv
  have hv_lt : v < x.n := List.mem_range.mp hv_r
  let vf : Fin x.weighted.n := ⟨v, hv_lt⟩
  have hmem : vf ∈ univ.filter (· ∉ x.weighted.terminalSet) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold WeightedInstance.terminalSet terminalSetOf
    rw [Finset.mem_filter]
    intro h
    exact (decide_eq_true_iff.mp hv_nt) h.right
  exact Finset.le_sup (f := x.weighted.weight) hmem

/-- `SplitCostFlowSize` witness for `splitCostInputInstance x ess` on a valid `SplitCostInput`. -/
theorem splitCostInput_splitCostFlowSize {x : SplitCostInput} (hx : x.IsValid) {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    SplitCostFlowSize (splitCostInputInstance x ess) x.n x.terminals.length
      (maxWeight x.weighted.terminalSet x.weighted.weight) := by
  have hnv : SplitCostNetValid x.n (splitCostInputNonterminals x) x.terminals x.capacities ess :=
    { ps_nodup := List.nodup_range.filter _
      ts_nodup := hx.isValid.data.terminals_nodup
      disj := fun _ hvp htt => (decide_eq_true_iff.mp (List.mem_filter.mp hvp).right) htt
      ps_lt := fun _ hvp => List.mem_range.mp (List.mem_filter.mp hvp).left
      ts_lt := hx.isValid.data.terminals_lt
      caps_length := hx.isValid.data.capacities_length
      ess_nodup := hess_nd
      ess_subset := hess_sub }
  exact splitCostFlowSize_of_netValid hnv
    (fun v hv => splitCostInput_weight_le_maxWeight hv)
    (fun v hv t ht => by
      obtain ⟨hv_lt, ht_lt, he⟩ := hess_ess v hv t ht
      exact hx.crt_le ⟨v, hv_lt⟩ ⟨t, ht_lt⟩ he)

/-- `EssentialFlowSize` witness for `essentialFlowInstance x.adj x.terminals v`. -/
theorem splitCostInput_essentialFlowSize (x : SplitCostInput) (v : ℕ) :
    EssentialFlowSize (essentialFlowInstance x.adj x.terminals v)
      x.n x.weighted.m x.terminals.length where
  n_le := le_rfl
  m_le := by
    rw [essentialFlowInstance_m]
    unfold WeightedInstance.m SplitCostInput.weighted SplitCostInput.n
    dsimp only
    omega
  cap_le := essentialFlowInstance_maxCapacity_le x.adj x.terminals v
  cost_le := essentialFlowInstance_maxCost_le x.adj x.terminals v

/-- Helper: adjacency-list bit contribution in `SplitCostInput.bitLength`. -/
private theorem splitCostInput_adj_bits_le {x : SplitCostInput} (hx : x.IsValid)
    (hn_bl : x.n ≤ x.bitLength) :
    (x.adj.map fun l => numBits l.length + (l.map numBits).sum).sum ≤
      x.limbWidth * ((x.adj.map List.length).length + x.adj.flatten.length) := by
  have hnb_le : ∀ a, a ≤ x.bitLength → numBits a ≤ x.limbWidth := fun a ha => by
    unfold numBits SplitCostInput.limbWidth
    have := Nat.log_mono_right (b := 2) ha
    omega
  have hlen_bl : ∀ l ∈ x.adj, l.length ≤ x.bitLength := fun l hl => by
    have h1 : 1 * l.length ≤ (l.map numBits).sum :=
      mul_le_sum_map numBits l 1 fun a _ => one_le_numBits a
    have h2 := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun r : List ℕ => numBits r.length + (r.map numBits).sum) hl)
    unfold SplitCostInput.bitLength; omega
  have h1 : (x.adj.map fun l => numBits l.length).sum ≤ x.adj.length * x.limbWidth :=
    sum_map_le_mul (fun l => numBits l.length) x.adj x.limbWidth fun l hl =>
      hnb_le l.length (hlen_bl l hl)
  have h2 : (x.adj.map fun l => (l.map numBits).sum).sum ≤ x.adj.flatten.length * x.limbWidth := by
    rw [sum_map_sum_eq_sum_flatten]
    refine sum_map_le_mul numBits x.adj.flatten x.limbWidth fun u hu => ?_
    obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
    exact hnb_le u ((hx.isValid.data.adj_lt l hl u hul).le.trans hn_bl)
  have hadd : ∀ (ls : List (List ℕ)),
      (ls.map fun l => numBits l.length + (l.map numBits).sum).sum =
      (ls.map fun l => numBits l.length).sum + (ls.map fun l => (l.map numBits).sum).sum := by
    intro ls; induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.map_cons, List.sum_cons]; omega
  rw [hadd, List.length_map]
  nlinarith

/-- For every valid `SplitCostInput`, `x.bitLength ≤ x.limbWidth * x.words.length`. -/
theorem splitCostInput_bitLength_le_limbWidth_mul_words {x : SplitCostInput} (hx : x.IsValid) :
    x.bitLength ≤ x.limbWidth * x.words.length := by
  have hℓ : 1 ≤ x.limbWidth := by unfold SplitCostInput.limbWidth; omega
  have hnb_le : ∀ a, a ≤ x.bitLength → numBits a ≤ x.limbWidth := fun a ha => by
    unfold numBits SplitCostInput.limbWidth
    have := Nat.log_mono_right (b := 2) ha
    omega
  have hn_bl : x.n ≤ x.bitLength := by
    have hw : 1 * x.weights.length ≤ (x.weights.map numBits).sum :=
      mul_le_sum_map numBits x.weights 1 fun a _ => one_le_numBits a
    have hwlen : x.weights.length = x.n := hx.isValid.weights_length
    rw [hwlen, one_mul] at hw
    unfold SplitCostInput.bitLength; omega
  have hk_bl : x.terminals.length ≤ x.bitLength := by
    have ht : 1 * x.terminals.length ≤ (x.terminals.map numBits).sum :=
      mul_le_sum_map numBits x.terminals 1 fun a _ => one_le_numBits a
    rw [one_mul] at ht; unfold SplitCostInput.bitLength; omega
  have hterms : (x.terminals.map numBits).sum ≤ x.limbWidth * x.terminals.length := by
    have := sum_map_le_mul numBits x.terminals x.limbWidth fun t ht =>
      hnb_le t ((hx.isValid.data.terminals_lt t ht).le.trans hn_bl)
    rw [mul_comm] at this; exact this
  have hcaps : (x.capacities.map numBits).sum ≤
      x.limbWidth * (x.capacities.flatMap (encodeNum x.limbWidth)).length :=
    sum_map_le_mul_length_flatMap numBits (encodeNum x.limbWidth) x.limbWidth x.capacities
      fun a _ => numBits_le_mul_encodeNum_length hℓ
  have hweights : (x.weights.map numBits).sum ≤
      x.limbWidth * (x.weights.flatMap (encodeNum x.limbWidth)).length :=
    sum_map_le_mul_length_flatMap numBits (encodeNum x.limbWidth) x.limbWidth x.weights
      fun a _ => numBits_le_mul_encodeNum_length hℓ
  have hcosts : (x.costs.map fun l => (l.map numBits).sum).sum ≤
      x.limbWidth * (x.costs.flatten.flatMap (encodeNum x.limbWidth)).length := by
    rw [sum_map_sum_eq_sum_flatten]
    exact sum_map_le_mul_length_flatMap numBits (encodeNum x.limbWidth) x.limbWidth x.costs.flatten
      fun a _ => numBits_le_mul_encodeNum_length hℓ
  have hadj := splitCostInput_adj_bits_le hx hn_bl
  have hn_nb := hnb_le x.n hn_bl
  have hk_nb := hnb_le x.terminals.length hk_bl
  unfold SplitCostInput.bitLength
  simp only [SplitCostInput.words, List.length_cons, List.length_append]
  nlinarith

/-- Quadratic bound `x.bitLength ≤ 2 * x.words.length ^ 2` for every valid `SplitCostInput`. -/
theorem splitCostInput_bitLength_le_two_mul_sq {x : SplitCostInput} (hx : x.IsValid) :
    x.bitLength ≤ 2 * x.words.length ^ 2 := by
  have hL : 3 ≤ x.words.length := by
    have := RAM.IO.SplitCostInput.words_length_ge hx; omega
  exact le_two_mul_sq_of_le_log_mul hL (splitCostInput_bitLength_le_limbWidth_mul_words hx)

/-- `2 ^ x.limbWidth ≤ 4 * x.words.length ^ 2` for every valid `SplitCostInput`. -/
theorem splitCostInput_two_pow_limbWidth_le {x : SplitCostInput} (hx : x.IsValid) :
    2 ^ x.limbWidth ≤ 4 * x.words.length ^ 2 := by
  have hbl := splitCostInput_bitLength_le_two_mul_sq hx
  have hpos : x.bitLength ≠ 0 := by
    unfold SplitCostInput.bitLength
    have := one_le_numBits x.n
    omega
  have hpow : 2 ^ Nat.log 2 x.bitLength ≤ x.bitLength := Nat.pow_log_le_self 2 hpos
  unfold SplitCostInput.limbWidth
  rw [Nat.pow_succ]
  omega

/-- Total non-terminal weight of `x` is at most `x.n * maxWeight`. -/
theorem splitCostInput_totalWeight_le (x : SplitCostInput) :
    ((splitCostInputNonterminals x).map fun v => x.weights.getD v 0).sum ≤
      x.n * maxWeight x.weighted.terminalSet x.weighted.weight := by
  have hlen : (splitCostInputNonterminals x).length ≤ x.n := by
    unfold splitCostInputNonterminals
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  exact (sum_map_le_mul (fun v => x.weights.getD v 0) _ _ fun v hv =>
    splitCostInput_weight_le_maxWeight hv).trans (Nat.mul_le_mul_right _ hlen)

/-- `numBits W ≤ 4 * x.words.length ^ 2` for the total non-terminal weight `W` of a valid
`SplitCostInput`. -/
theorem splitCostInput_totalWeight_numBits_le {x : SplitCostInput} (hx : x.IsValid) :
    numBits ((splitCostInputNonterminals x).map fun v => x.weights.getD v 0).sum ≤
      4 * x.words.length ^ 2 := by
  have hL : 3 ≤ x.words.length := by have := RAM.IO.SplitCostInput.words_length_ge hx; omega
  have hW_le := splitCostInput_totalWeight_le x
  have hnb_mul := numBits_mul_le x.n (maxWeight x.weighted.terminalSet x.weighted.weight)
  have hbl := splitCostInput_bitLength_le_two_mul_sq hx
  have hn_le : numBits x.n ≤ 2 * x.words.length ^ 2 :=
    (by unfold SplitCostInput.bitLength; omega : numBits x.n ≤ x.bitLength).trans hbl
  have hwmax_le : numBits (maxWeight x.weighted.terminalSet x.weighted.weight) ≤
      2 * x.words.length ^ 2 := by
    by_cases hne : (univ.filter (· ∉ x.weighted.terminalSet)).Nonempty
    · obtain ⟨v, _, hsup⟩ := Finset.exists_mem_eq_sup _ hne x.weighted.weight
      have hv_w : x.weighted.weight v ∈ x.weights := by
        unfold WeightedInstance.weight SplitCostInput.weighted
        dsimp only
        have hvlt : v.1 < x.weights.length := by
          have hwlen : x.weights.length = x.adj.length := hx.isValid.weights_length
          have hv2 : v.1 < x.adj.length := v.isLt
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some]
        exact List.getElem_mem hvlt
      have h1 : numBits (x.weighted.weight v) ≤ x.bitLength := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := numBits) hv_w)
        unfold SplitCostInput.bitLength; omega
      rw [maxWeight, hsup]
      exact h1.trans hbl
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [maxWeight, hne, Finset.sup_empty, Nat.bot_eq_zero]
      simp only [numBits, Nat.log_zero_right]
      nlinarith
  exact (numBits_mono hW_le).trans (hnb_mul.trans (by omega))

/-- Polynomial bound on the bit length of `splitCostInputInstance x ess` in terms of
`L = x.words.length`: `I.bitLength ≤ 14 * L ^ 3`. -/
theorem splitCostInput_splitCost_bitLength_le_cube {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    (splitCostInputInstance x ess).bitLength ≤ 14 * x.words.length ^ 3 := by
  set I := splitCostInputInstance x ess
  set W := ((splitCostInputNonterminals x).map fun v => x.weights.getD v 0).sum
  set L := x.words.length
  have hge := RAM.IO.SplitCostInput.words_length_ge hx
  have hL : 3 ≤ L := by omega
  have hval : I.IsValid := splitCostInputInstance_isValid hx hess_nd hess_sub
  have hcrt : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      (x.costs.getD v []).getD (x.terminals.idxOf t) 0 ≤ x.n := by
    intro v hv t ht
    obtain ⟨hv_lt, ht_lt, he⟩ := hess_ess v hv t ht
    exact hx.crt_le ⟨v, hv_lt⟩ ⟨t, ht_lt⟩ he
  have hbl : I.bitLength ≤ intBits ((x.n : ℤ) + 2) + intBits (I.m : ℤ) +
      I.m * (2 * intBits ((x.n : ℤ) + 2) + 2 + intBits (W : ℤ) + intBits (x.n : ℤ)) +
      2 * x.n + 2 * intBits (W : ℤ) := splitCostFlowInstance_bitLength_le hval hcrt
  have hsz : SplitCostFlowSize I x.n x.terminals.length
      (maxWeight x.weighted.terminalSet x.weighted.weight) :=
    splitCostInput_splitCostFlowSize hx hess_nd hess_sub hess_ess
  have hm_le : I.m + 3 ≤ L := by have := hsz.m_le; omega
  have hint_n2 : intBits (x.n + 2 : ℕ) ≤ L := by
    have hlog : Nat.log 2 (x.n + 2) < x.n + 2 := Nat.log_lt_self 2 (by omega)
    unfold intBits; simp only [Int.natAbs_natCast]; omega
  have hint_m : intBits (I.m : ℤ) ≤ L := by
    have hlog : Nat.log 2 I.m ≤ I.m := Nat.log_le_self 2 I.m
    unfold intBits; simp only [Int.natAbs_natCast]; omega
  have hint_n : intBits (x.n : ℤ) ≤ L :=
    (intBits_mono (by simp only [Int.natAbs_natCast]; omega)).trans hint_n2
  have hW_bits : numBits W ≤ 4 * L ^ 2 := splitCostInput_totalWeight_numBits_le hx
  have hint_W : intBits (W : ℤ) ≤ 4 * L ^ 2 + 1 := by
    rw [intBits_eq_numBits_succ]; simp only [Int.natAbs_natCast]; omega
  have hcast : ((x.n + 2 : ℕ) : ℤ) = (x.n : ℤ) + 2 := by omega
  rw [hcast] at hint_n2
  have h1 : 2 * intBits ((x.n : ℤ) + 2) + 2 + intBits (W : ℤ) + intBits (x.n : ℤ) ≤ 6 * L ^ 2 := by
    nlinarith
  have h2 : I.m * (2 * intBits ((x.n : ℤ) + 2) + 2 + intBits (W : ℤ) + intBits (x.n : ℤ)) ≤
      L * (6 * L ^ 2) := Nat.mul_le_mul (by omega) h1
  nlinarith

/-- Polynomial bound on `I.encode.length + I.encode.foldr max 0 + 2` for `splitCostInputInstance`:
at most `64 * x.words.length ^ 3`. -/
theorem splitCostInput_splitCost_encode_size_le_cube {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    let I := splitCostInputInstance x ess
    I.encode.length + I.encode.foldr max 0 + 2 ≤ 64 * x.words.length ^ 3 := by
  intro I
  have hval : I.IsValid := splitCostInputInstance_isValid hx hess_nd hess_sub
  have hsz := instance_encode_size_le hval
  have hbl : I.bitLength ≤ 14 * x.words.length ^ 3 :=
    splitCostInput_splitCost_bitLength_le_cube hx hess_nd hess_sub hess_ess
  have hL : 3 ≤ x.words.length := by have := RAM.IO.SplitCostInput.words_length_ge hx; omega
  have hcube : 1 ≤ x.words.length ^ 3 := Nat.one_le_pow 3 _ (by omega)
  omega

/-- Helper: any integer `0 ≤ a ≤ L` with `1 ≤ L` satisfies `intBits a ≤ L + 1`. -/
private theorem intBits_nat_le_succ {a L : ℕ} (hL : 1 ≤ L) (ha : a ≤ L) :
    intBits (a : ℤ) ≤ L + 1 := by
  unfold intBits; simp only [Int.natAbs_natCast]
  by_cases ha0 : a = 0
  · rw [ha0, Nat.log_zero_right]; omega
  · have := Nat.log_lt_self 2 ha0; omega

/-- Helper: every edge `e` of a valid instance with `n, maxCapacity, maxCost ≤ L` (`1 ≤ L`) has
`Edge.bits e ≤ 5 * (L + 1)`. -/
private theorem edge_bits_le_five_mul {I : MinCostFlow.Instance} {L : ℕ} (hL : 1 ≤ L)
    (hval : I.IsValid) (hn : I.n ≤ L) (hcap : I.maxCapacity ≤ L) (hcost : I.maxCost ≤ L)
    {e : Edge} (he : e ∈ I.edges) : Edge.bits e ≤ 5 * (L + 1) := by
  have hends := hval.left e he
  have ht := intBits_nat_le_succ hL (hends.left.le.trans hn)
  have hh := intBits_nat_le_succ hL (hends.right.le.trans hn)
  have hmem_cap : max e.lower.natAbs e.upper.natAbs ≤ I.maxCapacity :=
    mem_le_foldr_max (List.mem_append_left _ (List.mem_map_of_mem he))
  have hl : intBits e.lower ≤ L + 1 := by
    have := intBits_nat_le_succ hL ((le_max_left _ _).trans (hmem_cap.trans hcap))
    simpa only [intBits, Int.natAbs_natCast] using this
  have hu : intBits e.upper ≤ L + 1 := by
    have := intBits_nat_le_succ hL ((le_max_right _ _).trans (hmem_cap.trans hcap))
    simpa only [intBits, Int.natAbs_natCast] using this
  have hmem_c : e.cost.natAbs ≤ I.maxCost :=
    mem_le_foldr_max (List.mem_map_of_mem (f := fun e' : Edge => e'.cost.natAbs) he)
  have hc : intBits e.cost ≤ L + 1 := by
    have := intBits_nat_le_succ hL (hmem_c.trans hcost)
    simpa only [intBits, Int.natAbs_natCast] using this
  unfold Edge.bits; omega

/-- Polynomial bound on `I.encode.length + I.encode.foldr max 0 + 2` for any
`essentialFlowInstance x.adj x.terminals v` built from a valid `SplitCostInput`:
at most `64 * x.words.length ^ 2`. -/
theorem splitCostInput_essential_encode_size_le_sq {x : SplitCostInput} (hx : x.IsValid)
    {v : ℕ} (hv : v < x.n) :
    let I := essentialFlowInstance x.adj x.terminals v
    I.encode.length + I.encode.foldr max 0 + 2 ≤ 64 * x.words.length ^ 2 := by
  intro I
  set L := x.words.length
  have hge := RAM.IO.SplitCostInput.words_length_ge hx
  have hL : 3 ≤ L := by omega
  have hval : I.IsValid :=
    essentialFlowInstance_isValid hx.isValid.data.adj_lt hx.isValid.data.terminals_lt hv
  have hsz : EssentialFlowSize I x.n x.weighted.m x.terminals.length :=
    splitCostInput_essentialFlowSize x v
  have hn_le : I.n ≤ L := by have := hsz.n_le; omega
  have hm_le : I.m ≤ L := by have := hsz.m_le; omega
  have hcap_le : I.maxCapacity ≤ L := by have := hsz.cap_le; omega
  have hcost_le : I.maxCost ≤ L := by have := hsz.cost_le; omega
  have hdem : (I.demand.map intBits).sum ≤ 2 * L := by
    have h1 := sum_map_le_mul intBits I.demand 2 fun d hd => by
      have h0 : d = 0 := List.eq_of_mem_replicate hd
      rw [h0]; simp only [intBits, Int.natAbs_zero, Nat.log_zero_right, le_refl]
    rw [hval.right] at h1; omega
  have hbl : I.bitLength ≤ 12 * L ^ 2 := by
    have hesum : (I.edges.map Edge.bits).sum ≤ I.m * (5 * (L + 1)) :=
      sum_map_le_mul Edge.bits I.edges (5 * (L + 1))
        fun e he => edge_bits_le_five_mul (by omega) hval hn_le hcap_le hcost_le he
    have h1 := intBits_nat_le_succ (by omega) hn_le
    have h2 := intBits_nat_le_succ (by omega) hm_le
    unfold MinCostFlow.Instance.bitLength
    nlinarith
  have hsz_le := instance_encode_size_le hval
  have hsq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
  omega

/-! ## Specialization to `Algorithm.GLWState` (for Algorithm 4 / Proposition 5.9) -/

/-- `SplitCostFlowSize` witness for `splitCostLiveInstance S crt ess` on a valid `GLWState`. -/
theorem glwState_splitCostFlowSize {S : Algorithm.GLWState} (hS : IsValidWState S)
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {wMax : ℕ}
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals)
    (hw : ∀ v ∈ S.nonterminals, S.weights.getD v 0 ≤ wMax)
    (hcrt : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, crt v t ≤ S.adj.length) :
    SplitCostFlowSize (splitCostLiveInstance S crt ess) S.adj.length S.terminals.length wMax :=
  splitCostFlowSize_of_netValid
    { ps_nodup := hS.alive_nodup.filter _
      ts_nodup := hS.terminals_nodup
      disj := fun _ hvp htt => (decide_eq_true_iff.mp (List.mem_filter.mp hvp).right) htt
      ps_lt := fun v hvp => hS.alive_lt v (List.mem_filter.mp hvp).left
      ts_lt := fun t htt => hS.alive_lt t (hS.terminals_subset t htt)
      caps_length := hS.capacities_length
      ess_nodup := hess_nd
      ess_subset := hess_sub }
    hw hcrt

end Papers.arxiv_2608_30945.RAM.SplitCost

end
