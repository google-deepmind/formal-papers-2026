/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2608_30945.RAM.IO.Scan

/-!
# Input layout lemmas and parsed-memory predicates for Propositions 3.6 and 5.9

This file provides the pure layout, length, and block-decomposition lemmas for
`WeightedInstance.limbWords` and `SplitCostInput.words`, together with the memory predicates
`ParsedWeighted` and `ParsedSplitCost` (and their framing theorems) used by
`RAM/IO/InputWeighted.lean` and `RAM/IO/Input.lean`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.IO

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## Word-width and length bounds -/

/-- Fitting `2 * N + 2` in `w`-bit words forces `1 ≤ w`. -/
theorem one_le_w_of_fits {w N : ℕ} (hfit : Fits w (2 * N + 2)) : 1 ≤ w := by
  have h1 : 1 < 2 ^ w := by rw [← fits_iff]; exact hfit.of_le (by omega)
  by_contra h0; push Not at h0
  have hw0 : w = 0 := by omega
  rw [hw0] at h1; omega

/-- For any input of length `N ≥ 3`, word width `w ≥ logWidth 2 N` fits `3 * N + 6`. -/
theorem fits_three_mul_add_six_of_logWidth {N w : ℕ} (hN : 3 ≤ N) (hw : logWidth 2 N ≤ w) :
    Fits w (3 * N + 6) := by
  have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have h2 : (N + 1) * (N + 1) ≤ 2 ^ (2 * (Nat.log 2 N + 1)) := by
    rw [Nat.mul_comm 2, Nat.pow_mul, Nat.pow_two]
    exact Nat.mul_le_mul h1 h1
  have h3 : 2 ^ (2 * (Nat.log 2 N + 1)) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (by simpa only [logWidth] using hw)
  have h4 : 3 * N + 6 < (N + 1) * (N + 1) := by nlinarith
  rw [fits_iff]
  omega

/-- Exact length of `WeightedInstance.limbWords`. -/
theorem WeightedInstance.limbWords_length_eq (I : WeightedInstance) :
    I.limbWords.length =
      3 + I.terminals.length + (I.capacities.flatMap (encodeNum I.limbWidth)).length +
        (I.weights.flatMap (encodeNum I.limbWidth)).length + I.n + I.m := by
  simp only [WeightedInstance.limbWords, WeightedInstance.n, WeightedInstance.m, List.length_cons,
    List.length_append, List.length_map, List.length_flatten]
  omega

/-- Lower bound on `I.limbWords.length` in terms of `k`, `n`, and `m`. -/
theorem WeightedInstance.limbWords_length_ge {I : WeightedInstance} (hI : I.IsValid) :
    3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ I.limbWords.length := by
  have hlen := WeightedInstance.limbWords_length_eq I
  have hc := two_mul_length_le_flatMap_encodeNum I.limbWidth I.capacities
  have hw := two_mul_length_le_flatMap_encodeNum I.limbWidth I.weights
  have hcl : I.capacities.length = I.terminals.length := hI.data.capacities_length
  have hwl : I.weights.length = I.n := hI.weights_length
  omega

/-- Frontier upper bound after `ParseWeighted` plus `BuildGraph`. -/
theorem WeightedInstance.parsedWithGraph_fr_le {I : WeightedInstance} (hI : I.IsValid) :
    I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1) +
        graphSize I.n I.terminals.length I.m ≤ 3 * I.limbWords.length + 6 := by
  have hge := WeightedInstance.limbWords_length_ge hI
  unfold graphSize
  omega

/-- Flatten length of a rectangular list of lists (`x.costs`). -/
private theorem length_flatten_of_forall_length {α : Type*} {ll : List (List α)} {k : ℕ}
    (h : ∀ l ∈ ll, l.length = k) : ll.flatten.length = ll.length * k := by
  induction ll with
  | nil => simp only [List.flatten_nil, List.length_nil, Nat.zero_mul]
  | cons row rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h row List.mem_cons_self, ih (fun l hl => h l (List.mem_cons_of_mem row hl)),
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Entry `(v, i)` of a rectangular flattened list of lists. -/
private theorem getElem_flatten_of_forall_length {α : Type*} {ll : List (List α)} {k v i : ℕ}
    (h : ∀ l ∈ ll, l.length = k) (hv : v < ll.length) (hi : i < k) :
    ll.flatten[v * k + i]'(by rw [length_flatten_of_forall_length h]; nlinarith) =
      (ll[v]'hv)[i]'(by rw [h _ (List.getElem_mem hv)]; exact hi) := by
  have hsplit : ll = ll.take v ++ ll[v] :: ll.drop (v + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hflat : ll.flatten = (ll.take v).flatten ++ ll[v] ++ (ll.drop (v + 1)).flatten := by
    conv_lhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  have htake_len : (ll.take v).flatten.length = v * k := by
    rw [length_flatten_of_forall_length (fun l hl => h l (List.mem_of_mem_take hl)),
      List.length_take, min_eq_left hv.le]
  have hrow_len : ll[v].length = k := h _ (List.getElem_mem hv)
  conv_lhs => simp only [hflat]
  rw [List.getElem_append_left (by rw [List.length_append, htake_len, hrow_len]; omega),
    List.getElem_append_right (by omega)]
  simp only [htake_len, Nat.add_sub_cancel_left]

/-- `x.costs.flatten.length = x.n * x.terminals.length` for every valid `SplitCostInput`. -/
theorem SplitCostInput.length_costs_flatten {x : SplitCostInput} (hx : x.IsValid) :
    x.costs.flatten.length = x.n * x.terminals.length := by
  rw [length_flatten_of_forall_length hx.costs_length_mem, hx.costs_length]

/-- Entry `v * k + i` of `x.costs.flatten` equals `(x.costs[v])[i]`. -/
theorem SplitCostInput.getElem_costs_flatten {x : SplitCostInput} (hx : x.IsValid)
    {v i : ℕ} (hv : v < x.n) (hi : i < x.terminals.length) :
    x.costs.flatten[v * x.terminals.length + i]'(by
        rw [SplitCostInput.length_costs_flatten hx]; nlinarith) =
      (x.costs[v]'(by rw [hx.costs_length]; exact hv))[i]'(by
        rw [hx.costs_length_mem _ (List.getElem_mem _)]; exact hi) :=
  getElem_flatten_of_forall_length hx.costs_length_mem (by rw [hx.costs_length]; exact hv) hi

/-- For a valid `SplitCostInput`, `x.crt v t_i` equals `x.costs[v][i]`. -/
theorem SplitCostInput.crt_eq_getElem_costs {x : SplitCostInput} (hx : x.IsValid)
    {v i : ℕ} (hv : v < x.n) (hi : i < x.terminals.length) :
    x.crt ⟨v, hv⟩ ⟨x.terminals[i], hx.isValid.data.terminals_lt _ (List.getElem_mem hi)⟩ =
      (x.costs[v]'(by rw [hx.costs_length]; exact hv))[i]'(by
        rw [hx.costs_length_mem _ (List.getElem_mem _)]; exact hi) := by
  unfold SplitCostInput.crt
  have hv' : v < x.costs.length := by rw [hx.costs_length]; exact hv
  have hi' : i < (x.costs[v]'hv').length := by
    rw [hx.costs_length_mem _ (List.getElem_mem hv')]; exact hi
  have hidx : x.terminals.idxOf x.terminals[i] = i :=
    List.Nodup.idxOf_getElem hx.isValid.data.terminals_nodup i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some,
    hidx, List.getElem?_eq_getElem hi']

/-- Exact length of `SplitCostInput.words`. -/
theorem SplitCostInput.words_length_eq (x : SplitCostInput) :
    x.words.length =
      3 + x.terminals.length + (x.capacities.flatMap (encodeNum x.limbWidth)).length +
        (x.weights.flatMap (encodeNum x.limbWidth)).length +
        (x.costs.flatten.flatMap (encodeNum x.limbWidth)).length + x.n + x.weighted.m := by
  simp only [SplitCostInput.words, SplitCostInput.n, SplitCostInput.weighted, WeightedInstance.m,
    List.length_cons, List.length_append, List.length_map, List.length_flatten]
  omega

/-- Lower bound on `x.words.length` in terms of `k`, `n`, `n * k`, and `m`. -/
theorem SplitCostInput.words_length_ge {x : SplitCostInput} (hx : x.IsValid) :
    3 + 3 * x.terminals.length + 3 * x.n + 2 * (x.n * x.terminals.length) + x.weighted.m ≤
      x.words.length := by
  have hlen := SplitCostInput.words_length_eq x
  have hc := two_mul_length_le_flatMap_encodeNum x.limbWidth x.capacities
  have hw := two_mul_length_le_flatMap_encodeNum x.limbWidth x.weights
  have hct := two_mul_length_le_flatMap_encodeNum x.limbWidth x.costs.flatten
  have hcl : x.capacities.length = x.terminals.length := hx.isValid.data.capacities_length
  have hwl : x.weights.length = x.n := hx.isValid.weights_length
  have hctl : x.costs.flatten.length = x.n * x.terminals.length :=
    SplitCostInput.length_costs_flatten hx
  omega

/-- Frontier upper bound after `ParseSplitCost` plus `BuildGraph`. -/
theorem SplitCostInput.parsedWithGraph_fr_le {x : SplitCostInput} (hx : x.IsValid) :
    x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length + (x.n + 1) +
        graphSize x.n x.terminals.length x.weighted.m ≤ 3 * x.words.length + 6 := by
  have hge := SplitCostInput.words_length_ge hx
  unfold graphSize
  omega

/-! ## Input block decompositions -/

/-- Block decomposition of `Data.init I.limbWords` into header, terminals, capacities, weights,
out-degrees, and flattened out-neighbours. -/
structure LimbWordsBlocks (I : WeightedInstance) (mem : ℕ → ℕ) : Prop where
  /-- Cell `0` holds `I.limbWords.length`. -/
  len_eq : mem 0 = I.limbWords.length
  /-- Cell `1` holds `I.limbWidth`. -/
  ell_eq : mem 1 = I.limbWidth
  /-- Cell `2` holds `I.n`. -/
  n_eq : mem 2 = I.n
  /-- Cell `3` holds `I.terminals.length`. -/
  k_eq : mem 3 = I.terminals.length
  /-- Cells starting at `4` hold `I.terminals`. -/
  terms : Block.HoldsList 4 I.terminals mem
  /-- Encoded capacities block. -/
  caps : Block.HoldsList (4 + I.terminals.length)
    (I.capacities.flatMap (encodeNum I.limbWidth)) mem
  /-- Encoded weights block. -/
  weights : Block.HoldsList
    (4 + I.terminals.length + (I.capacities.flatMap (encodeNum I.limbWidth)).length)
    (I.weights.flatMap (encodeNum I.limbWidth)) mem
  /-- Out-degrees block. -/
  degs : Block.HoldsList
    (4 + I.terminals.length + (I.capacities.flatMap (encodeNum I.limbWidth)).length +
      (I.weights.flatMap (encodeNum I.limbWidth)).length)
    (I.adj.map List.length) mem
  /-- Flattened out-neighbours block. -/
  adjs : Block.HoldsList
    (4 + I.terminals.length + (I.capacities.flatMap (encodeNum I.limbWidth)).length +
      (I.weights.flatMap (encodeNum I.limbWidth)).length + I.n)
    I.adj.flatten mem

/-- `Data.init I.limbWords` decomposes into `LimbWordsBlocks`. -/
theorem limbWordsBlocks_init {r : ℕ} (I : WeightedInstance) :
    LimbWordsBlocks I (Data.init I.limbWords : Data r).mem := by
  have hinit : Block.HoldsList 1 I.limbWords (Data.init I.limbWords : Data r).mem :=
    Block.holdsList_init I.limbWords
  unfold WeightedInstance.limbWords at hinit
  rw [Block.holdsList_cons_iff, Block.holdsList_cons_iff, Block.holdsList_cons_iff] at hinit
  obtain ⟨h1, h2, h3, hrest⟩ := hinit
  rw [Block.holdsList_append_iff, Block.holdsList_append_iff, Block.holdsList_append_iff,
    Block.holdsList_append_iff] at hrest
  obtain ⟨⟨⟨⟨ht, hc⟩, hw⟩, hd⟩, ha⟩ := hrest
  simp only [List.length_append, List.length_map, ← Nat.add_assoc] at ht hc hw hd ha
  exact ⟨rfl, h1, h2, h3, ht, hc, hw, hd, ha⟩

/-- Block decomposition of `Data.init x.words` into header, terminals, capacities, weights,
costs, out-degrees, and flattened out-neighbours. -/
structure SplitWordsBlocks (x : SplitCostInput) (mem : ℕ → ℕ) : Prop where
  /-- Cell `0` holds `x.words.length`. -/
  len_eq : mem 0 = x.words.length
  /-- Cell `1` holds `x.limbWidth`. -/
  ell_eq : mem 1 = x.limbWidth
  /-- Cell `2` holds `x.n`. -/
  n_eq : mem 2 = x.n
  /-- Cell `3` holds `x.terminals.length`. -/
  k_eq : mem 3 = x.terminals.length
  /-- Cells starting at `4` hold `x.terminals`. -/
  terms : Block.HoldsList 4 x.terminals mem
  /-- Encoded capacities block. -/
  caps : Block.HoldsList (4 + x.terminals.length)
    (x.capacities.flatMap (encodeNum x.limbWidth)) mem
  /-- Encoded weights block. -/
  weights : Block.HoldsList
    (4 + x.terminals.length + (x.capacities.flatMap (encodeNum x.limbWidth)).length)
    (x.weights.flatMap (encodeNum x.limbWidth)) mem
  /-- Encoded flattened costs block. -/
  costs : Block.HoldsList
    (4 + x.terminals.length + (x.capacities.flatMap (encodeNum x.limbWidth)).length +
      (x.weights.flatMap (encodeNum x.limbWidth)).length)
    (x.costs.flatten.flatMap (encodeNum x.limbWidth)) mem
  /-- Out-degrees block. -/
  degs : Block.HoldsList
    (4 + x.terminals.length + (x.capacities.flatMap (encodeNum x.limbWidth)).length +
      (x.weights.flatMap (encodeNum x.limbWidth)).length +
      (x.costs.flatten.flatMap (encodeNum x.limbWidth)).length)
    (x.adj.map List.length) mem
  /-- Flattened out-neighbours block. -/
  adjs : Block.HoldsList
    (4 + x.terminals.length + (x.capacities.flatMap (encodeNum x.limbWidth)).length +
      (x.weights.flatMap (encodeNum x.limbWidth)).length +
      (x.costs.flatten.flatMap (encodeNum x.limbWidth)).length + x.n)
    x.adj.flatten mem

/-- `Data.init x.words` decomposes into `SplitWordsBlocks`. -/
theorem splitWordsBlocks_init {r : ℕ} (x : SplitCostInput) :
    SplitWordsBlocks x (Data.init x.words : Data r).mem := by
  have hinit : Block.HoldsList 1 x.words (Data.init x.words : Data r).mem :=
    Block.holdsList_init x.words
  unfold SplitCostInput.words at hinit
  rw [Block.holdsList_cons_iff, Block.holdsList_cons_iff, Block.holdsList_cons_iff] at hinit
  obtain ⟨h1, h2, h3, hrest⟩ := hinit
  rw [Block.holdsList_append_iff, Block.holdsList_append_iff, Block.holdsList_append_iff,
    Block.holdsList_append_iff, Block.holdsList_append_iff] at hrest
  obtain ⟨⟨⟨⟨⟨ht, hc⟩, hw⟩, hct⟩, hd⟩, ha⟩ := hrest
  simp only [List.length_append, List.length_map, ← Nat.add_assoc] at ht hc hw hct hd ha
  exact ⟨rfl, h1, h2, h3, ht, hc, hw, hct, hd, ha⟩

/-- Direct neighbour lookup from contiguous `adj.flatten` and `fwdOffset` arrays. -/
theorem adj_at_of_blocks {mem : ℕ → ℕ} {adj : List (List ℕ)} {offA adjA : ℕ}
    (hoffs : ∀ u, u ≤ adj.length → mem (offA + u) = fwdOffset adj u)
    (hadjs : Block.HoldsList adjA adj.flatten mem)
    {u j : ℕ} (hu : u < adj.length) (hj : j < adj[u].length) :
    mem (adjA + mem (offA + u) + j) = adj[u][j] := by
  rw [hoffs u hu.le, Nat.add_assoc]
  have he : fwdOffset adj u + j < adj.flatten.length := by
    rw [length_flatten_eq_edgeCount]
    have h1 := fwdOffset_succ hu
    have h2 := fwdOffset_le_edgeCount adj (u + 1)
    omega
  rw [hadjs.get _ he, getElem_flatten_fwdOffset hu hj]

/-! ## Parsed memory predicates and framing -/

/-- Parsed representation of a `WeightedInstance` in memory, with all parsed arrays and held
numbers lying strictly below `bound`. -/
structure ParsedWeighted (I : WeightedInstance) (mem : ℕ → ℕ)
    (ellV nV kV mV termA capA wtA degA offA adjA bound : ℕ) : Prop where
  /-- `ellV = I.limbWidth`. -/
  ell_eq : ellV = I.limbWidth
  /-- `nV = I.n`. -/
  n_eq : nV = I.n
  /-- `kV = I.terminals.length`. -/
  k_eq : kV = I.terminals.length
  /-- `mV = I.m`. -/
  m_eq : mV = I.m
  /-- Contiguous terminal list at `termA`. -/
  terms : Block.HoldsList termA I.terminals mem
  /-- Entry `i` of `capA` points to `HoldsNum` of `I.capacities[i]`. -/
  caps : ∀ i (hi : i < I.capacities.length),
    HoldsNum mem (mem (capA + i)) I.limbWidth I.capacities[i]
  /-- Each capacity number lies strictly below `bound`. -/
  caps_below : ∀ i (hi : i < I.capacities.length),
    mem (capA + i) + 2 + numDigits I.limbWidth I.capacities[i] ≤ bound
  /-- Entry `v` of `wtA` points to `HoldsNum` of `I.weights[v]`. -/
  weights : ∀ v (hv : v < I.weights.length),
    HoldsNum mem (mem (wtA + v)) I.limbWidth I.weights[v]
  /-- Each weight number lies strictly below `bound`. -/
  weights_below : ∀ v (hv : v < I.weights.length),
    mem (wtA + v) + 2 + numDigits I.limbWidth I.weights[v] ≤ bound
  /-- Contiguous out-degree array at `degA`. -/
  degs : Block.HoldsList degA (I.adj.map List.length) mem
  /-- CSR prefix-sum offsets at `offA`. -/
  offs : ∀ u, u ≤ I.n → mem (offA + u) = fwdOffset I.adj u
  /-- Contiguous flattened out-neighbour list at `adjA`. -/
  adjs : Block.HoldsList adjA I.adj.flatten mem
  /-- Direct lookup of the `j`-th out-neighbour of vertex `u`. -/
  adj_at : ∀ u j (hu : u < I.n) (hj : j < I.adj[u].length),
    mem (adjA + mem (offA + u) + j) = I.adj[u][j]
  /-- Terminal array lies below `bound`. -/
  term_end_le : termA + I.terminals.length ≤ bound
  /-- Capacity index array lies below `bound`. -/
  cap_end_le : capA + I.capacities.length ≤ bound
  /-- Weight index array lies below `bound`. -/
  wt_end_le : wtA + I.weights.length ≤ bound
  /-- Out-degree array lies below `bound`. -/
  deg_end_le : degA + I.n ≤ bound
  /-- Offset array lies below `bound`. -/
  off_end_le : offA + (I.n + 1) ≤ bound
  /-- Flattened neighbour list lies below `bound`. -/
  adj_end_le : adjA + I.m ≤ bound

/-- Framing for `ParsedWeighted`: writes at or above `bound` preserve every parsed field and raise
the bound to any `bound' ≥ bound`. -/
theorem ParsedWeighted.frame {I : WeightedInstance} {mem₀ mem : ℕ → ℕ}
    {ellV nV kV mV termA capA wtA degA offA adjA bound lo hi bound' : ℕ}
    (hp : ParsedWeighted I mem₀ ellV nV kV mV termA capA wtA degA offA adjA bound)
    (hf : MemUnchangedOutside mem₀ mem lo hi) (hlo : bound ≤ lo) (hbb : bound ≤ bound') :
    ParsedWeighted I mem ellV nV kV mV termA capA wtA degA offA adjA bound' := by
  have hoffs : ∀ u, u ≤ I.n → mem (offA + u) = fwdOffset I.adj u := fun u hu =>
    (hf.eq_of_lt (by have := hp.off_end_le; omega)).trans (hp.offs u hu)
  have hadjs : Block.HoldsList adjA I.adj.flatten mem :=
    holdsList_of_memUnchangedOutside_left hp.adjs hf
      (by rw [length_flatten_eq_edgeCount]; exact le_trans hp.adj_end_le hlo)
  refine ⟨hp.ell_eq, hp.n_eq, hp.k_eq, hp.m_eq,
    holdsList_of_memUnchangedOutside_left hp.terms hf (le_trans hp.term_end_le hlo),
    fun i hi => ?_, fun i hi => ?_, fun v hv => ?_, fun v hv => ?_,
    holdsList_of_memUnchangedOutside_left hp.degs hf
      (by simp only [List.length_map]; exact le_trans hp.deg_end_le hlo),
    hoffs, hadjs, fun u j hu hj => adj_at_of_blocks hoffs hadjs hu hj,
    le_trans hp.term_end_le hbb, le_trans hp.cap_end_le hbb, le_trans hp.wt_end_le hbb,
    le_trans hp.deg_end_le hbb, le_trans hp.off_end_le hbb, le_trans hp.adj_end_le hbb⟩
  · rw [hf.eq_of_lt (by have := hp.cap_end_le; omega)]
    exact (hp.caps i hi).of_memUnchangedOutside_left hf (le_trans (hp.caps_below i hi) hlo)
  · rw [hf.eq_of_lt (by have := hp.cap_end_le; omega)]
    exact le_trans (hp.caps_below i hi) hbb
  · rw [hf.eq_of_lt (by have := hp.wt_end_le; omega)]
    exact (hp.weights v hv).of_memUnchangedOutside_left hf (le_trans (hp.weights_below v hv) hlo)
  · rw [hf.eq_of_lt (by have := hp.wt_end_le; omega)]
    exact le_trans (hp.weights_below v hv) hbb

/-- Parsed representation of a `SplitCostInput` in memory, extending `ParsedWeighted` with the
`n * k` cost address array `costA`. -/
structure ParsedSplitCost (x : SplitCostInput) (mem : ℕ → ℕ)
    (ellV nV kV mV termA capA wtA costA degA offA adjA bound : ℕ) : Prop where
  /-- `ellV = x.limbWidth`. -/
  ell_eq : ellV = x.limbWidth
  /-- `nV = x.n`. -/
  n_eq : nV = x.n
  /-- `kV = x.terminals.length`. -/
  k_eq : kV = x.terminals.length
  /-- `mV = x.weighted.m`. -/
  m_eq : mV = x.weighted.m
  /-- Contiguous terminal list at `termA`. -/
  terms : Block.HoldsList termA x.terminals mem
  /-- Entry `i` of `capA` points to `HoldsNum` of `x.capacities[i]`. -/
  caps : ∀ i (hi : i < x.capacities.length),
    HoldsNum mem (mem (capA + i)) x.limbWidth x.capacities[i]
  /-- Each capacity number lies strictly below `bound`. -/
  caps_below : ∀ i (hi : i < x.capacities.length),
    mem (capA + i) + 2 + numDigits x.limbWidth x.capacities[i] ≤ bound
  /-- Entry `v` of `wtA` points to `HoldsNum` of `x.weights[v]`. -/
  weights : ∀ v (hv : v < x.weights.length),
    HoldsNum mem (mem (wtA + v)) x.limbWidth x.weights[v]
  /-- Each weight number lies strictly below `bound`. -/
  weights_below : ∀ v (hv : v < x.weights.length),
    mem (wtA + v) + 2 + numDigits x.limbWidth x.weights[v] ≤ bound
  /-- Entry `v * k + i` of `costA` points to `HoldsNum` of `x.costs.flatten[v * k + i]`. -/
  costs_flat : ∀ j (hj : j < x.costs.flatten.length),
    HoldsNum mem (mem (costA + j)) x.limbWidth x.costs.flatten[j]
  /-- Each cost number lies strictly below `bound`. -/
  costs_below : ∀ j (hj : j < x.costs.flatten.length),
    mem (costA + j) + 2 + numDigits x.limbWidth x.costs.flatten[j] ≤ bound
  /-- Contiguous out-degree array at `degA`. -/
  degs : Block.HoldsList degA (x.adj.map List.length) mem
  /-- CSR prefix-sum offsets at `offA`. -/
  offs : ∀ u, u ≤ x.n → mem (offA + u) = fwdOffset x.adj u
  /-- Contiguous flattened out-neighbour list at `adjA`. -/
  adjs : Block.HoldsList adjA x.adj.flatten mem
  /-- Direct lookup of the `j`-th out-neighbour of vertex `u`. -/
  adj_at : ∀ u j (hu : u < x.n) (hj : j < x.adj[u].length),
    mem (adjA + mem (offA + u) + j) = x.adj[u][j]
  /-- Terminal array lies below `bound`. -/
  term_end_le : termA + x.terminals.length ≤ bound
  /-- Capacity index array lies below `bound`. -/
  cap_end_le : capA + x.capacities.length ≤ bound
  /-- Weight index array lies below `bound`. -/
  wt_end_le : wtA + x.weights.length ≤ bound
  /-- Cost index array lies below `bound`. -/
  cost_end_le : costA + x.costs.flatten.length ≤ bound
  /-- Out-degree array lies below `bound`. -/
  deg_end_le : degA + x.n ≤ bound
  /-- Offset array lies below `bound`. -/
  off_end_le : offA + (x.n + 1) ≤ bound
  /-- Flattened neighbour list lies below `bound`. -/
  adj_end_le : adjA + x.weighted.m ≤ bound

/-- Entry `v * k + i` of `costA` in a `ParsedSplitCost` holds `x.crt v t_i`. -/
theorem ParsedSplitCost.holds_crt {x : SplitCostInput} {mem : ℕ → ℕ}
    {ellV nV kV mV termA capA wtA costA degA offA adjA bound : ℕ}
    (hp : ParsedSplitCost x mem ellV nV kV mV termA capA wtA costA degA offA adjA bound)
    (hx : x.IsValid) {v i : ℕ} (hv : v < x.n) (hi : i < x.terminals.length) :
    HoldsNum mem (mem (costA + (v * x.terminals.length + i))) x.limbWidth
      (x.crt ⟨v, hv⟩ ⟨x.terminals[i], hx.isValid.data.terminals_lt _ (List.getElem_mem hi)⟩) := by
  have hidx : v * x.terminals.length + i < x.costs.flatten.length := by
    rw [SplitCostInput.length_costs_flatten hx]; nlinarith
  have hc := hp.costs_flat (v * x.terminals.length + i) hidx
  rwa [SplitCostInput.getElem_costs_flatten hx hv hi,
    ← SplitCostInput.crt_eq_getElem_costs hx hv hi] at hc

/-- Framing for `ParsedSplitCost`: writes at or above `bound` preserve every parsed field and raise
the bound to any `bound' ≥ bound`. -/
theorem ParsedSplitCost.frame {x : SplitCostInput} {mem₀ mem : ℕ → ℕ}
    {ellV nV kV mV termA capA wtA costA degA offA adjA bound lo hi bound' : ℕ}
    (hp : ParsedSplitCost x mem₀ ellV nV kV mV termA capA wtA costA degA offA adjA bound)
    (hf : MemUnchangedOutside mem₀ mem lo hi) (hlo : bound ≤ lo) (hbb : bound ≤ bound') :
    ParsedSplitCost x mem ellV nV kV mV termA capA wtA costA degA offA adjA bound' := by
  have hoffs : ∀ u, u ≤ x.n → mem (offA + u) = fwdOffset x.adj u := fun u hu =>
    (hf.eq_of_lt (by have := hp.off_end_le; omega)).trans (hp.offs u hu)
  have hadjs : Block.HoldsList adjA x.adj.flatten mem :=
    holdsList_of_memUnchangedOutside_left hp.adjs hf
      (by rw [length_flatten_eq_edgeCount]; exact le_trans hp.adj_end_le hlo)
  refine ⟨hp.ell_eq, hp.n_eq, hp.k_eq, hp.m_eq,
    holdsList_of_memUnchangedOutside_left hp.terms hf (le_trans hp.term_end_le hlo),
    fun i hi => ?_, fun i hi => ?_, fun v hv => ?_, fun v hv => ?_,
    fun j hj => ?_, fun j hj => ?_,
    holdsList_of_memUnchangedOutside_left hp.degs hf
      (by simp only [List.length_map]; exact le_trans hp.deg_end_le hlo),
    hoffs, hadjs, fun u j hu hj => adj_at_of_blocks hoffs hadjs hu hj,
    le_trans hp.term_end_le hbb, le_trans hp.cap_end_le hbb, le_trans hp.wt_end_le hbb,
    le_trans hp.cost_end_le hbb, le_trans hp.deg_end_le hbb, le_trans hp.off_end_le hbb,
    le_trans hp.adj_end_le hbb⟩
  · rw [hf.eq_of_lt (by have := hp.cap_end_le; omega)]
    exact (hp.caps i hi).of_memUnchangedOutside_left hf (le_trans (hp.caps_below i hi) hlo)
  · rw [hf.eq_of_lt (by have := hp.cap_end_le; omega)]
    exact le_trans (hp.caps_below i hi) hbb
  · rw [hf.eq_of_lt (by have := hp.wt_end_le; omega)]
    exact (hp.weights v hv).of_memUnchangedOutside_left hf (le_trans (hp.weights_below v hv) hlo)
  · rw [hf.eq_of_lt (by have := hp.wt_end_le; omega)]
    exact le_trans (hp.weights_below v hv) hbb
  · rw [hf.eq_of_lt (by have := hp.cost_end_le; omega)]
    exact (hp.costs_flat j hj).of_memUnchangedOutside_left hf (le_trans (hp.costs_below j hj) hlo)
  · rw [hf.eq_of_lt (by have := hp.cost_end_le; omega)]
    exact le_trans (hp.costs_below j hj) hbb

end Papers.arxiv_2608_30945.RAM.IO
