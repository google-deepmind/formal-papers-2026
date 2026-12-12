/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsFlow
public import Papers.arxiv_2608_30945.RAM.Bridge.Instances
public import Papers.arxiv_2608_30945.RAM.Essential.Layout
public import Papers.arxiv_2608_30945.RAM.Weighted.Layout
import Mathlib.Data.Nat.Digits.Lemmas
import Papers.arxiv_2608_30945.RAM.Call.Oracle
import Papers.arxiv_2608_30945.RAM.Essential.NetworkMath

/-!
# Arithmetic and encoding properties of `matchingFlowInstance`

Pure mathematical lemmas characterizing `matchingFlowInstance adj ps ts`
(`Papers.arxiv_2608_30945.RAM.Bridge.Instances`) for the word-RAM matching network writer
(`Network.lean`), decoder (`Decode.lean`), matching routine (`Routine.lean`), and Hall-deficient
set routine (`HallSet.lean`):

* Exact edge count `ps.length + midEdgeCount adj ps ts + ts.length + 1`, validity, capacity and
  cost bounds, and `MatchingFlowSize`.
* Closed-form formula for `bitLength` in terms of `Nat.log 2` of vertices `< n + 2`, edge count,
  and `ts.length`, plus the single-digit limb bound `max 1 ts.length < 2 ^ limbWidth`.
* Exact 9-word / 10-word edge encodings, 2-word zero demand encodings, and exact encoding length
  `I.encode.length` (strictly less than `I.bitLength`).
* Bridge from `HoldsGraph` (`RAM/Essential/Layout.lean`) to `Weighted.HoldsCSR`
  (`RAM/Weighted/Layout.lean`).

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open MinCostFlow

/-! ## CSR bridge between `HoldsGraph` and `Weighted.HoldsCSR` -/

/-- `Weighted.csrOffset` coincides with `fwdOffset`. -/
theorem csrOffset_eq_fwdOffset (adj : List (List ℕ)) (u : ℕ) :
    Weighted.csrOffset adj u = fwdOffset adj u := rfl

/-- `Algorithm.numEdges` coincides with `edgeCount`. -/
theorem numEdges_eq_edgeCount (adj : List (List ℕ)) :
    Algorithm.numEdges adj = edgeCount adj := rfl

/-- A graph held as `HoldsGraph` exposes its adjacency lists as `Weighted.HoldsCSR`. -/
theorem holdsCSR_of_holdsGraph {mem : ℕ → ℕ} {g : ℕ} {adj : List (List ℕ)} {ts' : List ℕ}
    (hg : HoldsGraph mem g adj ts') :
    Weighted.HoldsCSR mem (offAddr g adj.length ts'.length) (tgtAddr g adj.length ts'.length)
      adj where
  off u hu := hg.offsets u hu
  edge u hu j hj := by
    have haddr : tgtAddr g adj.length ts'.length + Weighted.csrOffset adj u + j =
        tgtAddr g adj.length ts'.length + (fwdOffset adj u + j) := by
      rw [csrOffset_eq_fwdOffset]; omega
    rw [haddr]
    exact hg.target_at hu hj

/-! ## Edge count, degree sums, validity, and `MatchingFlowSize` -/

/-- Number of middle arcs `(p, t)` with `p ∈ ps` and `t ∈ (adj.getD p []).filter (· ∈ ts)`. -/
@[expose] def midEdgeCount (adj : List (List ℕ)) (ps ts : List ℕ) : ℕ :=
  (ps.map fun p => ((adj.getD p []).filter (· ∈ ts)).length).sum

/-- Total out-degree summed over all vertices in `ps`. -/
@[expose] def psDegSum (adj : List (List ℕ)) (ps : List ℕ) : ℕ :=
  (ps.map fun p => (adj.getD p []).length).sum

/-- `midEdgeCount adj ps ts ≤ psDegSum adj ps`. -/
theorem midEdgeCount_le_psDegSum (adj : List (List ℕ)) (ps ts : List ℕ) :
    midEdgeCount adj ps ts ≤ psDegSum adj ps := by
  unfold midEdgeCount psDegSum
  induction ps with
  | nil => exact le_rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (List.length_filter_le _ _) ih

/-- Summing `f u` over a duplicate-free list of indices `< n` is at most summing over
`List.range n`. -/
private theorem sum_map_le_sum_range {l : List ℕ} {n : ℕ} (hl : l.Nodup)
    (hlt : ∀ u ∈ l, u < n) (f : ℕ → ℕ) :
    (l.map f).sum ≤ ((List.range n).map f).sum := by
  have hl_sum : ∀ l : List ℕ, l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
    intro l hl
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, List.toFinset_nil, Finset.sum_empty]
    | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
      have ha' : a ∉ rest.toFinset := by simpa only [List.mem_toFinset] using ha
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha',
        ih hrest]
  have hr_sum : ∀ m : ℕ, ((List.range m).map f).sum = ∑ x ∈ Finset.range m, f x := by
    intro m
    induction m with
    | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero,
        Finset.sum_empty]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]
  have hsub : l.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  rw [hl_sum l hl, hr_sum n]
  exact Finset.sum_le_sum_of_subset hsub

/-- `((List.range adj.length).map fun u => (adj.getD u []).length).sum = edgeCount adj`. -/
private theorem sum_range_deg_eq_edgeCount (adj : List (List ℕ)) :
    ((List.range adj.length).map fun u => (adj.getD u []).length).sum = edgeCount adj := by
  unfold edgeCount
  congr 1
  refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun i hi _ => ?_
  have hi' : i < adj.length := by simpa only [List.length_map, List.length_range] using hi
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]

/-- For a duplicate-free list `ps` of vertices `< adj.length`, `psDegSum adj ps ≤ edgeCount adj`. -/
theorem psDegSum_le_edgeCount {adj : List (List ℕ)} {ps : List ℕ}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) :
    psDegSum adj ps ≤ edgeCount adj := by
  unfold psDegSum
  rw [← sum_range_deg_eq_edgeCount adj]
  exact sum_map_le_sum_range hps hps_lt _

/-- For a duplicate-free list `ps` of vertices `< adj.length`, `midEdgeCount adj ps ts ≤
edgeCount adj`. -/
theorem midEdgeCount_le_edgeCount {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) :
    midEdgeCount adj ps ts ≤ edgeCount adj :=
  le_trans (midEdgeCount_le_psDegSum adj ps ts) (psDegSum_le_edgeCount hps hps_lt)

/-- Exact number of edges of `matchingFlowInstance adj ps ts`. -/
theorem matchingFlowInstance_m (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).m =
      ps.length + midEdgeCount adj ps ts + ts.length + 1 := by
  have hmid : (ps.flatMap fun p =>
      ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0).length =
      midEdgeCount adj ps ts := by
    rw [List.length_flatMap]
    unfold midEdgeCount
    congr 1
    exact List.map_congr_left fun p _ => List.length_map _
  unfold MinCostFlow.Instance.m matchingFlowInstance
  dsimp only
  simp only [List.length_append, List.length_map, List.length_singleton, hmid]

/-- `matchingFlowInstance adj ps ts` is a valid `MinCostFlow.Instance` whenever every entry of `ps`
and `ts` is `< adj.length`. -/
theorem matchingFlowInstance_isValid {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    (matchingFlowInstance adj ps ts).IsValid := by
  refine ⟨?_, by simp only [matchingFlowInstance, List.length_replicate]⟩
  intro e he
  simp only [matchingFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_singleton] at he
  rcases he with ((⟨p, hp, rfl⟩ | ⟨p, hp, t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | rfl
  · have := hps_lt p hp; simp only [arc, matchingFlowInstance]; omega
  · have hp' := hps_lt p hp
    have ht' := hts_lt t (of_decide_eq_true (List.mem_filter.mp ht).right)
    simp only [arc, matchingFlowInstance]; omega
  · have := hts_lt t ht; simp only [arc, matchingFlowInstance]; omega
  · simp only [arc, matchingFlowInstance]; omega

/-- Maximum capacity or demand of `matchingFlowInstance adj ps ts` is at most `max 1 ts.length`. -/
theorem matchingFlowInstance_maxCapacity_le (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).maxCapacity ≤ max 1 ts.length := by
  unfold Instance.maxCapacity
  refine RAM.foldr_max_le_of_forall fun x hx => ?_
  simp only [matchingFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_singleton, List.mem_replicate] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨d, ⟨_, rfl⟩, rfl⟩
  · rcases he with ((⟨p, _, rfl⟩ | ⟨p, _, t, _, rfl⟩) | ⟨t, _, rfl⟩) | rfl <;>
      simp only [arc, Int.natAbs_zero, Int.natAbs_natCast] <;> omega
  · simp only [Int.natAbs_zero]; exact Nat.zero_le _

/-- Maximum absolute edge cost of `matchingFlowInstance adj ps ts` is at most `1`. -/
theorem matchingFlowInstance_maxCost_le (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).maxCost ≤ 1 := by
  unfold Instance.maxCost
  refine RAM.foldr_max_le_of_forall fun x hx => ?_
  simp only [matchingFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_singleton] at hx
  rcases hx with ⟨e, he, rfl⟩
  rcases he with ((⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl <;>
    simp only [arc, Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_one] <;> omega

/-- `matchingFlowInstance adj ps ts` satisfies `MatchingFlowSize` when `ps`, `ts`, and `adj` obey
the size bounds of Proposition 5.9. -/
theorem matchingFlowSize_of_bounds {adj : List (List ℕ)} {ps ts : List ℕ} {n m k : ℕ}
    (hn : adj.length ≤ n) (hm : edgeCount adj ≤ m) (hps : ps.Nodup)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hps_len : ps.length ≤ m)
    (hts_len : ts.length ≤ m) (hts_k : ts.length ≤ k) :
    MatchingFlowSize (matchingFlowInstance adj ps ts) n m k where
  n_le := by simp only [matchingFlowInstance]; omega
  m_le := by
    rw [matchingFlowInstance_m]
    have hmid := midEdgeCount_le_edgeCount (ts := ts) hps hps_lt
    omega
  cap_le := le_trans (matchingFlowInstance_maxCapacity_le adj ps ts) (by omega)
  cost_le := matchingFlowInstance_maxCost_le adj ps ts

/-! ## Closed-form `bitLength` and limb-width bounds -/

/-- Sum of `Nat.log 2 x` over `x ∈ l`. -/
@[expose] def listLogSum (l : List ℕ) : ℕ :=
  (l.map (Nat.log 2)).sum

/-- Sum of `Nat.log 2 p + Nat.log 2 t` over all middle arcs `(p, t)`. -/
@[expose] def midLogSum (adj : List (List ℕ)) (ps ts : List ℕ) : ℕ :=
  (ps.flatMap fun p =>
    ((adj.getD p []).filter (· ∈ ts)).map fun t => Nat.log 2 p + Nat.log 2 t).sum

/-- Bit-length contribution of one unit-capacity arc with cost `0` or `-1`. -/
private theorem edgeBits_arc (a b u : ℕ) (c : ℤ) (hc : c = 0 ∨ c = -1) :
    (arc a b u c).bits = Nat.log 2 a + Nat.log 2 b + Nat.log 2 u + 10 := by
  have hc' : intBits c = 2 := by rcases hc with rfl | rfl <;> decide
  have hz : intBits 0 = 2 := by decide
  unfold Edge.bits arc
  rw [hc', hz]
  simp only [intBits, Int.natAbs_natCast]
  omega

/-- Sum of a pointwise sum over a list splits into the sum of sums. -/
private theorem sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Sum of a constant function `c` over a list `l` equals `l.length * c`. -/
private theorem sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Total encoded bit length of the source arcs `(s, p)` for `p ∈ ps`. -/
private theorem srcArcs_bits_sum (n : ℕ) (ps : List ℕ) :
    ((ps.map fun p => arc n p 1 0).map Edge.bits).sum =
      ps.length * (Nat.log 2 n + 10) + listLogSum ps := by
  rw [List.map_map]
  have hpt : (ps.map (Edge.bits ∘ fun p => arc n p 1 0)) =
      ps.map (fun p => (Nat.log 2 n + 10) + Nat.log 2 p) := by
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, edgeBits_arc _ _ _ _ (.inl rfl), Nat.log_one_right]
    omega
  rw [hpt, sum_map_add, sum_map_const, listLogSum]

/-- Total encoded bit length of the middle-layer arcs `(p, t)` between `ps` and `ts`. -/
private theorem midArcs_bits_sum (adj : List (List ℕ)) (ps ts : List ℕ) :
    ((ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0).map
      Edge.bits).sum = 10 * midEdgeCount adj ps ts + midLogSum adj ps ts := by
  unfold midEdgeCount midLogSum
  induction ps with
  | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]
    have hrow : (((adj.getD p []).filter (· ∈ ts)).map (fun t => arc p t 1 0) |>.map
        Edge.bits).sum =
        10 * ((adj.getD p []).filter (· ∈ ts)).length +
          (((adj.getD p []).filter (· ∈ ts)).map fun t => Nat.log 2 p + Nat.log 2 t).sum := by
      rw [List.map_map]
      have hpt : (((adj.getD p []).filter (· ∈ ts)).map (Edge.bits ∘ fun t => arc p t 1 0)) =
          ((adj.getD p []).filter (· ∈ ts)).map fun t => 10 + (Nat.log 2 p + Nat.log 2 t) := by
        refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_apply, edgeBits_arc _ _ _ _ (.inl rfl), Nat.log_one_right]
        omega
      rw [hpt, sum_map_add, sum_map_const]
      omega
    rw [hrow, Nat.mul_add]
    omega

/-- Total encoded bit length of the sink arcs `(t, sink)` for `t ∈ ts`. -/
private theorem sinkArcs_bits_sum (n : ℕ) (ts : List ℕ) :
    ((ts.map fun t => arc t (n + 1) 1 0).map Edge.bits).sum =
      ts.length * (Nat.log 2 (n + 1) + 10) + listLogSum ts := by
  rw [List.map_map]
  have hpt : (ts.map (Edge.bits ∘ fun t => arc t (n + 1) 1 0)) =
      ts.map (fun t => (Nat.log 2 (n + 1) + 10) + Nat.log 2 t) := by
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, edgeBits_arc _ _ _ _ (.inl rfl), Nat.log_one_right]
    omega
  rw [hpt, sum_map_add, sum_map_const, listLogSum]

/-- Exact closed-form formula for `(matchingFlowInstance adj ps ts).bitLength`. -/
theorem matchingFlowInstance_bitLength (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).bitLength =
      (Nat.log 2 (adj.length + 2) + 2) +
      (Nat.log 2 (ps.length + midEdgeCount adj ps ts + ts.length + 1) + 2) +
      (ps.length * (Nat.log 2 adj.length + 10) + listLogSum ps) +
      (10 * midEdgeCount adj ps ts + midLogSum adj ps ts) +
      (ts.length * (Nat.log 2 (adj.length + 1) + 10) + listLogSum ts) +
      (Nat.log 2 (adj.length + 1) + Nat.log 2 adj.length + Nat.log 2 ts.length + 10) +
      2 * (adj.length + 2) := by
  have hm := matchingFlowInstance_m adj ps ts
  unfold Instance.bitLength
  rw [hm]
  simp only [matchingFlowInstance, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton, srcArcs_bits_sum, midArcs_bits_sum, sinkArcs_bits_sum]
  have hret := edgeBits_arc (adj.length + 1) adj.length ts.length (-1) (.inr rfl)
  have hdem : ((List.replicate (adj.length + 2) (0 : ℤ)).map intBits).sum =
      2 * (adj.length + 2) := by
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
    have h0 : intBits 0 = 2 := by decide
    rw [h0]; omega
  have hint1 : intBits ((adj.length + 2 : ℕ) : ℤ) = Nat.log 2 (adj.length + 2) + 2 := rfl
  have hint2 : intBits ((ps.length + midEdgeCount adj ps ts + ts.length + 1 : ℕ) : ℤ) =
      Nat.log 2 (ps.length + midEdgeCount adj ps ts + ts.length + 1) + 2 := rfl
  rw [hret, hdem, hint1, hint2]
  omega

/-- `bitLength` is at least `18 + 10 * ts.length`. -/
theorem matchingFlowInstance_bitLength_ge (adj : List (List ℕ)) (ps ts : List ℕ) :
    18 + 10 * ts.length ≤ (matchingFlowInstance adj ps ts).bitLength := by
  rw [matchingFlowInstance_bitLength]
  have hts : 10 * ts.length ≤ ts.length * (Nat.log 2 (adj.length + 1) + 10) := by
    calc 10 * ts.length = ts.length * 10 := Nat.mul_comm _ _
      _ ≤ ts.length * (Nat.log 2 (adj.length + 1) + 10) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  omega

/-- `limbWidth` is at least `5`. -/
theorem five_le_matchingFlowInstance_limbWidth (adj : List (List ℕ)) (ps ts : List ℕ) :
    5 ≤ (matchingFlowInstance adj ps ts).limbWidth := by
  unfold Instance.limbWidth
  have hge := matchingFlowInstance_bitLength_ge adj ps ts
  have hlog : 4 ≤ Nat.log 2 (matchingFlowInstance adj ps ts).bitLength :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  omega

/-- `1 < 2 ^ limbWidth` and `ts.length < 2 ^ limbWidth` for `matchingFlowInstance`. -/
theorem lt_two_pow_matching_limbWidth (adj : List (List ℕ)) (ps ts : List ℕ) :
    1 < 2 ^ (matchingFlowInstance adj ps ts).limbWidth ∧
      ts.length < 2 ^ (matchingFlowInstance adj ps ts).limbWidth := by
  have hlt : (matchingFlowInstance adj ps ts).bitLength <
      2 ^ (matchingFlowInstance adj ps ts).limbWidth :=
    Nat.lt_pow_succ_log_self (by decide) _
  have hge := matchingFlowInstance_bitLength_ge adj ps ts
  omega

/-! ## Exact word-level encoding of `matchingFlowInstance` -/

/-- Encoding of `0 : ℤ` is `[0, 0]` (delegates to `RAM.encodeInt_zero`). -/
theorem encodeInt_zero (k : ℕ) : encodeInt k 0 = [0, 0] :=
  RAM.encodeInt_zero k

/-- Encoding of a positive natural number `x < 2 ^ k` is `[0, 1, x]`. -/
theorem encodeInt_nat_pos {k x : ℕ} (hx_pos : 0 < x) (hx_lt : x < 2 ^ k) :
    encodeInt k (x : ℤ) = [0, 1, x] := by
  unfold encodeInt
  have hnn : ¬ ((x : ℤ) < 0) := by omega
  have hdig : Nat.digits (2 ^ k) x = [x] :=
    Nat.digits_of_lt (2 ^ k) x (by omega) hx_lt
  simp only [hnn, ↓reduceIte, Int.natAbs_natCast, hdig, List.length_singleton]

/-- Encoding of `1 : ℤ` when `1 < 2 ^ k` is `[0, 1, 1]`. -/
theorem encodeInt_one {k : ℕ} (hk : 1 < 2 ^ k) : encodeInt k 1 = [0, 1, 1] :=
  encodeInt_nat_pos (by decide) hk

/-- Encoding of `-1 : ℤ` when `1 < 2 ^ k` is `[1, 1, 1]`
(delegates to `RAM.encodeInt_neg_one`). -/
theorem encodeInt_neg_one {k : ℕ} (hk : 1 < 2 ^ k) : encodeInt k (-1) = [1, 1, 1] :=
  RAM.encodeInt_neg_one (by
    cases k with
    | zero => simp only [pow_zero, lt_self_iff_false] at hk
    | succ _ => omega)

/-- Encoding of a unit-capacity zero-cost arc `arc a b 1 0` when `1 < 2 ^ k`. -/
theorem edgeEncode_unit_arc {k : ℕ} (hk : 1 < 2 ^ k) (a b : ℕ) :
    (arc a b 1 0).encode k = [a, b, 0, 0, 0, 1, 1, 0, 0] := by
  simp only [Edge.encode, arc, Nat.cast_one, encodeInt_zero, encodeInt_one hk, List.cons_append,
    List.nil_append]

/-- Encoding of the return arc `arc (n + 1) n tLen (-1)` when `1 < 2 ^ k` and `tLen < 2 ^ k`. -/
theorem edgeEncode_return_arc {k n tLen : ℕ} (h1 : 1 < 2 ^ k) (ht : tLen < 2 ^ k) :
    (arc (n + 1) n tLen (-1)).encode k =
      if tLen = 0 then [n + 1, n, 0, 0, 0, 0, 1, 1, 1]
      else [n + 1, n, 0, 0, 0, 1, tLen, 1, 1, 1] := by
  simp only [Edge.encode, arc, encodeInt_zero, encodeInt_neg_one h1]
  by_cases hz : tLen = 0
  · subst hz
    simp only [↓reduceIte, Nat.cast_zero, encodeInt_zero, List.cons_append, List.nil_append]
  · simp only [hz, ↓reduceIte, encodeInt_nat_pos (Nat.pos_of_ne_zero hz) ht, List.cons_append,
      List.nil_append]

/-- Helper: flatMap length of unit-arc encodings is `9 * l.length`. -/
private theorem length_flatMap_unitArc {w : ℕ} (h1 : 1 < 2 ^ w) (l : List MinCostFlow.Edge)
    (h : ∀ e ∈ l, ∃ a b, e = arc a b 1 0) :
    (l.flatMap (Edge.encode w)).length = 9 * l.length := by
  rw [List.length_flatMap]
  have hmap : (l.map fun e => (Edge.encode w e).length) = l.map fun _ => 9 :=
    List.map_congr_left fun e he => by
      obtain ⟨a, b, rfl⟩ := h e he; rw [edgeEncode_unit_arc h1]; rfl
  rw [hmap, sum_map_const, Nat.mul_comm]

/-- Exact length of `(matchingFlowInstance adj ps ts).encode`. -/
theorem matchingFlowInstance_encode_length (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).encode.length =
      2 * adj.length + 9 * (ps.length + midEdgeCount adj ps ts + ts.length) +
        (if ts.length = 0 then 16 else 17) := by
  set I := matchingFlowInstance adj ps ts
  obtain ⟨h1, htl⟩ := lt_two_pow_matching_limbWidth adj ps ts
  have hsrc := length_flatMap_unitArc h1 (ps.map fun p => arc adj.length p 1 0) fun e he => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact ⟨adj.length, p, rfl⟩
  rw [List.length_map] at hsrc
  have hmid := length_flatMap_unitArc h1 (ps.flatMap fun p =>
      ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0) fun e he => by
    obtain ⟨p, _, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he'; exact ⟨p, t, rfl⟩
  have hmid_len : (ps.flatMap fun p =>
      ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0).length =
      midEdgeCount adj ps ts := by
    rw [List.length_flatMap]; unfold midEdgeCount; congr 1
    exact List.map_congr_left fun p _ => List.length_map _
  rw [hmid_len] at hmid
  have hsink := length_flatMap_unitArc h1 (ts.map fun t => arc t (adj.length + 1) 1 0)
    fun e he => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he; exact ⟨t, adj.length + 1, rfl⟩
  rw [List.length_map] at hsink
  have hret : (Edge.encode I.limbWidth (arc (adj.length + 1) adj.length ts.length (-1))).length =
      if ts.length = 0 then 9 else 10 := by
    rw [edgeEncode_return_arc h1 htl]; split_ifs <;> rfl
  have hdem : ((List.replicate (adj.length + 2) (0 : ℤ)).flatMap
      (encodeInt I.limbWidth)).length = 2 * (adj.length + 2) := by
    rw [List.length_flatMap, List.map_replicate, encodeInt_zero, List.sum_replicate, smul_eq_mul]
    simp only [List.length_cons, List.length_nil]; omega
  have hIenc : I.encode = I.limbWidth :: I.n :: I.m ::
      (I.edges.flatMap (Edge.encode I.limbWidth) ++ I.demand.flatMap (encodeInt I.limbWidth)) := rfl
  rw [show (matchingFlowInstance adj ps ts).encode = I.encode from rfl, hIenc]
  simp only [List.length_cons, List.length_append]
  have hedges : I.edges.flatMap (Edge.encode I.limbWidth) =
      (ps.map fun p => arc adj.length p 1 0).flatMap (Edge.encode I.limbWidth) ++
      (ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0).flatMap
        (Edge.encode I.limbWidth) ++
      (ts.map fun t => arc t (adj.length + 1) 1 0).flatMap (Edge.encode I.limbWidth) ++
      Edge.encode I.limbWidth (arc (adj.length + 1) adj.length ts.length (-1)) := by
    simp only [I, matchingFlowInstance, List.flatMap_append, List.flatMap_singleton]
  rw [hedges, List.length_append, List.length_append, List.length_append, hsrc, hmid, hsink, hret]
  have hdem' : (I.demand.flatMap (encodeInt I.limbWidth)).length = 2 * (adj.length + 2) := hdem
  rw [hdem']; split_ifs <;> omega

/-- The word length of `(matchingFlowInstance adj ps ts).encode` is strictly less than
`(matchingFlowInstance adj ps ts).bitLength`. -/
theorem matchingFlowInstance_encode_length_lt_bitLength (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).encode.length <
      (matchingFlowInstance adj ps ts).bitLength := by
  rw [matchingFlowInstance_encode_length, matchingFlowInstance_bitLength]
  have hps : 10 * ps.length ≤ ps.length * (Nat.log 2 adj.length + 10) := by
    calc 10 * ps.length = ps.length * 10 := Nat.mul_comm _ _
      _ ≤ ps.length * (Nat.log 2 adj.length + 10) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hts : 10 * ts.length ≤ ts.length * (Nat.log 2 (adj.length + 1) + 10) := by
    calc 10 * ts.length = ts.length * 10 := Nat.mul_comm _ _
      _ ≤ ts.length * (Nat.log 2 (adj.length + 1) + 10) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  split_ifs with hz
  · omega
  · have hpos : 1 ≤ ts.length := Nat.pos_of_ne_zero hz
    omega

/-- Helper: bounds `listLogSum l ≤ l.length * L` when every element has `Nat.log 2 x ≤ L`. -/
private theorem listLogSum_le_mul {l : List ℕ} {L : ℕ} (hl : ∀ x ∈ l, Nat.log 2 x ≤ L) :
    listLogSum l ≤ l.length * L := by
  unfold listLogSum
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, le_refl]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hl a List.mem_cons_self
    have hr := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Helper: bounds `midLogSum adj ps ts ≤ 2 * midEdgeCount adj ps ts * L`. -/
private theorem midLogSum_le_mul {adj : List (List ℕ)} {ps ts : List ℕ} {L : ℕ}
    (hps : ∀ p ∈ ps, Nat.log 2 p ≤ L) (hts : ∀ t ∈ ts, Nat.log 2 t ≤ L) :
    midLogSum adj ps ts ≤ 2 * midEdgeCount adj ps ts * L := by
  unfold midLogSum midEdgeCount
  induction ps with
  | nil => simp only [List.flatMap_nil, List.sum_nil, List.map_nil, Nat.mul_zero, Nat.zero_mul,
      le_refl]
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons]
    have hp := hps p List.mem_cons_self
    have hrow : ∀ r : List ℕ, (∀ t ∈ r, t ∈ ts) →
        (r.map fun t => Nat.log 2 p + Nat.log 2 t).sum ≤ 2 * r.length * L := by
      intro r hr; induction r with
      | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.zero_mul,
          le_refl]
      | cons t rt ihr =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ht := hts t (hr t List.mem_cons_self)
        have hrt := ihr fun x hx => hr x (List.mem_cons_of_mem t hx)
        nlinarith
    have h1 := hrow ((adj.getD p []).filter (· ∈ ts)) fun t ht =>
      of_decide_eq_true (List.mem_filter.mp ht).right
    have h2 := ih fun x hx => hps x (List.mem_cons_of_mem p hx)
    nlinarith

/-- Useful polynomial upper bound on `I.bitLength` when `ps`, `ts` have elements `< n`. -/
theorem matchingFlowInstance_bitLength_le {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    (matchingFlowInstance adj ps ts).bitLength ≤
      (2 * adj.length + 10 * (ps.length + midEdgeCount adj ps ts + ts.length) + 18) +
        (2 * (ps.length + midEdgeCount adj ps ts + ts.length) + 5) *
          Nat.log 2 (adj.length + ps.length + midEdgeCount adj ps ts + ts.length + 2) := by
  set n := adj.length; set em := midEdgeCount adj ps ts
  set L := Nat.log 2 (n + ps.length + em + ts.length + 2)
  have hlog_le : ∀ x, x ≤ n + ps.length + em + ts.length + 2 → Nat.log 2 x ≤ L :=
    fun _ hx => Nat.log_mono_right hx
  have hps_log := listLogSum_le_mul (l := ps) (L := L) fun p hp =>
    hlog_le p (by have := hps_lt p hp; omega)
  have hts_log := listLogSum_le_mul (l := ts) (L := L) fun t ht =>
    hlog_le t (by have := hts_lt t ht; omega)
  have hmid_log := midLogSum_le_mul (adj := adj) (L := L)
    (fun p hp => hlog_le p (by have := hps_lt p hp; omega))
    (fun t ht => hlog_le t (by have := hts_lt t ht; omega))
  rw [matchingFlowInstance_bitLength]
  have h1 : Nat.log 2 (n + 2) ≤ L := hlog_le _ (by omega)
  have h2 : Nat.log 2 (ps.length + em + ts.length + 1) ≤ L := hlog_le _ (by omega)
  have h3 : Nat.log 2 n ≤ L := hlog_le _ (by omega)
  have h4 : Nat.log 2 (n + 1) ≤ L := hlog_le _ (by omega)
  have h5 : Nat.log 2 ts.length ≤ L := hlog_le _ (by omega)
  have h6 : ps.length * (Nat.log 2 n + 10) ≤ 10 * ps.length + ps.length * L := by nlinarith
  have h7 : ts.length * (Nat.log 2 (n + 1) + 10) ≤ 10 * ts.length + ts.length * L := by nlinarith
  nlinarith

/-- Every word in `(matchingFlowInstance adj ps ts).encode` is at most
`max limbWidth (max (adj.length + 2) m)`. -/
theorem matchingFlowInstance_encode_foldr_max_le {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    (matchingFlowInstance adj ps ts).encode.foldr max 0 ≤
      max (matchingFlowInstance adj ps ts).limbWidth
        (max (adj.length + 2) (matchingFlowInstance adj ps ts).m) := by
  set I := matchingFlowInstance adj ps ts
  set B := max I.limbWidth (max (adj.length + 2) I.m)
  obtain ⟨h1, htl⟩ := lt_two_pow_matching_limbWidth adj ps ts
  have hm : I.m = ps.length + midEdgeCount adj ps ts + ts.length + 1 :=
    matchingFlowInstance_m adj ps ts
  refine RAM.foldr_max_le_of_forall fun x hx => ?_
  have hIenc : I.encode = I.limbWidth :: I.n :: I.m ::
      (I.edges.flatMap (Edge.encode I.limbWidth) ++ I.demand.flatMap (encodeInt I.limbWidth)) := rfl
  rw [show (matchingFlowInstance adj ps ts).encode = I.encode from rfl, hIenc] at hx
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap] at hx
  rcases hx with rfl | rfl | rfl | ⟨e, he, hxe⟩ | ⟨d, hd, hxd⟩
  · exact le_max_left _ _
  · simp only [I, matchingFlowInstance]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · simp only [I, matchingFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_singleton] at he
    rcases he with ((⟨p, hp, rfl⟩ | ⟨p, hp, t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | rfl
    · rw [edgeEncode_unit_arc h1] at hxe
      have hp' := hps_lt p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe
      rcases hxe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [edgeEncode_unit_arc h1] at hxe
      have hp' := hps_lt p hp
      have ht' := hts_lt t (of_decide_eq_true (List.mem_filter.mp ht).right)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe
      rcases hxe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [edgeEncode_unit_arc h1] at hxe
      have ht' := hts_lt t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe
      rcases hxe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [edgeEncode_return_arc h1 htl] at hxe
      split_ifs at hxe
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe
        rcases hxe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe
        rcases hxe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [I, matchingFlowInstance, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩
    rw [encodeInt_zero] at hxd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxd
    rcases hxd with rfl | rfl <;> omega

end Papers.arxiv_2608_30945.RAM.Matching

end
