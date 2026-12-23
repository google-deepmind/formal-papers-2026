/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Bridge.Instances
public import Papers.arxiv_2608_30945.RAM.Essential.Layout
import Mathlib.Data.Nat.Digits.Lemmas
import Papers.arxiv_2608_30945.RAM.Bridge.Essential

/-!
# Arithmetic and encoding properties of `essentialFlowInstance`

Pure mathematical lemmas characterizing `essentialFlowInstance adj ts v`
(`RAM/Bridge/Instances.lean`) for the word-RAM network writer (`RAM/Essential/Network.lean`) and
(`RAM/Essential/Reach.lean`):

* Exact edge count `n + 1 + m + k + 1` and validity of `essentialFlowInstance`.
* Closed-form formula for `bitLength` in terms of `Nat.log 2` of node indices `< 2 * n + 2` and
  `Nat.log 2 (k + 1)`, plus lower bound `10 * (k + 2) ≤ bitLength` and polynomial upper bound
  `bitLength ≤ 16 * (n + m + k + 2) ^ 2`.
* Single-digit limb bound `k + 1 < 2 ^ limbWidth`, yielding exact 9-word / 10-word encodings for
  every edge, `[0, 0]` for every demand, and total encoding length `13 * n + 9 * m + 9 * k + 26`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open MinCostFlow

/-! ## Exact `bitLength` formula -/

private theorem intBits_nat (x : ℕ) : intBits (x : ℤ) = Nat.log 2 x + 2 := rfl

private theorem intBits_zero : intBits 0 = 2 := by decide

private theorem intBits_one : intBits 1 = 2 := by decide

private theorem intBits_neg_one : intBits (-1) = 2 := by decide

/-- Bit length of an arc `(a, b)` with lower capacity `0`, upper capacity `u`, and cost `0` or
`-1`. -/
theorem edgeBits_arc (a b u : ℕ) (c : ℤ) (hc : c = 0 ∨ c = -1) :
    (arc a b u c).bits = Nat.log 2 a + Nat.log 2 b + Nat.log 2 u + 10 := by
  have hc' : intBits c = 2 := by rcases hc with rfl | rfl <;> decide
  simp only [Edge.bits, arc, intBits_nat, intBits_zero, hc']
  omega

/-- Sum of `Nat.log 2 (2 * x) + Nat.log 2 (2 * x + 1)` over `x = 0, …, n - 1`. -/
@[expose] def splitLogSum (n : ℕ) : ℕ :=
  ((List.range n).map fun x => Nat.log 2 (2 * x) + Nat.log 2 (2 * x + 1)).sum

/-- Sum of `Nat.log 2 (2 * x + 1) + Nat.log 2 (2 * y)` over all edges `(x, y)` of `adj`. -/
@[expose] def graphEdgeLogSum (adj : List (List ℕ)) : ℕ :=
  ((List.range adj.length).flatMap fun x =>
    (adj.getD x []).map fun y => Nat.log 2 (2 * x + 1) + Nat.log 2 (2 * y)).sum

/-- Sum of `Nat.log 2 (2 * t + 1)` over all terminals `t ∈ ts`. -/
@[expose] def termLogSum (ts : List ℕ) : ℕ :=
  (ts.map fun t => Nat.log 2 (2 * t + 1)).sum

/-- Summing an indicator `if x = v then c else 0` over `List.range n` gives `c` when `v < n`. -/
private theorem sum_range_ite_eq {n v c : ℕ} (hv : v < n) :
    ((List.range n).map fun x => if x = v then c else 0).sum = c := by
  have hsplit : List.range n =
      List.range v ++ v :: (List.range (n - v - 1)).map (· + (v + 1)) := by
    refine List.ext_getElem (by simp only [List.length_append, List.length_range,
      List.length_cons, List.length_map]; omega) fun i hi _ => ?_
    simp only [List.getElem_range]
    by_cases h1 : i < v
    · rw [List.getElem_append_left (by simp only [List.length_range]; exact h1),
        List.getElem_range]
    · rw [List.getElem_append_right (by simp only [List.length_range]; omega)]
      simp only [List.length_range]
      by_cases h2 : i = v
      · subst h2; simp only [Nat.sub_self, List.getElem_cons_zero]
      · obtain ⟨q, hq⟩ : ∃ q, i - v = q + 1 := ⟨i - v - 1, by omega⟩
        simp only [hq, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
  rw [hsplit, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ite_eq_left rfl]
  have hz1 : ((List.range v).map fun x => if x = v then c else 0).sum = 0 :=
    List.sum_eq_zero fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hx; exact ite_eq_right (by omega)
  have hz2 : (((List.range (n - v - 1)).map (· + (v + 1))).map
      fun x => if x = v then c else 0).sum = 0 :=
    List.sum_eq_zero fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact ite_eq_right (by omega)
  rw [hz1, hz2]; omega

private theorem splitArcs_bits_sum (n K v : ℕ) (hv : v < n) :
    (((List.range n).map fun x => arc (2 * x) (2 * x + 1) (if x = v then K else 1) 0).map
      Edge.bits).sum = splitLogSum n + 10 * n + Nat.log 2 K := by
  rw [List.map_map]
  have hpt : ∀ x, Edge.bits (arc (2 * x) (2 * x + 1) (if x = v then K else 1) 0) =
      (Nat.log 2 (2 * x) + Nat.log 2 (2 * x + 1)) + 10 + (if x = v then Nat.log 2 K else 0) := by
    intro x
    rw [edgeBits_arc _ _ _ _ (.inl rfl)]
    split_ifs
    · omega
    · simp only [Nat.log_one_right]
  have hmap : ((List.range n).map fun x =>
      Edge.bits (arc (2 * x) (2 * x + 1) (if x = v then K else 1) 0)) =
      (List.range n).map fun x =>
        (Nat.log 2 (2 * x) + Nat.log 2 (2 * x + 1)) + 10 + (if x = v then Nat.log 2 K else 0) :=
    List.map_congr_left fun x _ => hpt x
  -- Match the LHS `List.map` body with `hmap` before rewriting.
  change ((List.range n).map fun x =>
      Edge.bits (arc (2 * x) (2 * x + 1) (if x = v then K else 1) 0)).sum = _
  rw [hmap]
  have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [hsum_add, hsum_add]
  have h10 : ((List.range n).map fun _ => 10).sum = 10 * n := by
    rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; omega
  rw [h10, sum_range_ite_eq hv]; rfl

private theorem graphArcs_bits_sum (adj : List (List ℕ)) (K : ℕ) :
    (((List.range adj.length).flatMap fun x =>
      (adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) K 0).map Edge.bits).sum =
      graphEdgeLogSum adj + (Nat.log 2 K + 10) * edgeCount adj := by
  have hinner : ∀ x, (((adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) K 0).map
      Edge.bits).sum =
      ((adj.getD x []).map fun y => Nat.log 2 (2 * x + 1) + Nat.log 2 (2 * y)).sum +
        (Nat.log 2 K + 10) * (adj.getD x []).length := by
    intro x
    induction (adj.getD x []) with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
        edgeBits_arc _ _ _ _ (.inl rfl), Nat.mul_succ]
      omega
  have hsum_flat : ∀ (l : List ℕ) (f : ℕ → List Edge),
      ((l.flatMap f).map Edge.bits).sum = (l.map fun x => ((f x).map Edge.bits).sum).sum := by
    intro l f; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, ih]
  have hsum_flat_nat : ∀ (l : List ℕ) (f : ℕ → List ℕ),
      (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
    intro l f; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons,
        List.sum_cons, ih]
  rw [hsum_flat, graphEdgeLogSum, hsum_flat_nat]
  have hadd : ∀ (l : List ℕ) (f g : ℕ → ℕ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [show ((List.range adj.length).map fun x =>
      (((adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) K 0).map Edge.bits).sum) =
      (List.range adj.length).map fun x =>
        ((adj.getD x []).map fun y => Nat.log 2 (2 * x + 1) + Nat.log 2 (2 * y)).sum +
          (Nat.log 2 K + 10) * (adj.getD x []).length from
    List.map_congr_left fun x _ => hinner x, hadd]
  have hmul : ((List.range adj.length).map fun x =>
      (Nat.log 2 K + 10) * (adj.getD x []).length).sum =
      (Nat.log 2 K + 10) * edgeCount adj := by
    have hmap : ((List.range adj.length).map fun x => (adj.getD x []).length) =
        adj.map List.length := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun i hi _ => ?_
      have hi' : i < adj.length := by simpa only [List.length_map, List.length_range] using hi
      simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem hi',
        Option.getD_some]
    rw [edgeCount, ← hmap]
    induction (List.range adj.length) with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.mul_zero]
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  rw [hmul]

private theorem termArcs_bits_sum (n K : ℕ) (ts : List ℕ) :
    ((ts.map fun t => arc (2 * t + 1) (2 * n + 1) K 0).map Edge.bits).sum =
      termLogSum ts + (Nat.log 2 (2 * n + 1) + Nat.log 2 K + 10) * ts.length := by
  induction ts with
  | nil => simp only [List.map_nil, List.sum_nil, termLogSum, List.length_nil, Nat.mul_zero,
      Nat.add_zero]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, termLogSum, List.length_cons,
      edgeBits_arc _ _ _ _ (.inl rfl), Nat.mul_succ] at ih ⊢
    omega

/-- Closed-form formula for `(essentialFlowInstance adj ts v).bitLength` matching the word-RAM
computation. -/
theorem essentialFlowInstance_bitLength_eq (adj : List (List ℕ)) (ts : List ℕ) {v : ℕ}
    (hv : v < adj.length) :
    let n := adj.length
    let k := ts.length
    let m := edgeCount adj
    let K := k + 1
    let M := n + 1 + m + k + 1
    (essentialFlowInstance adj ts v).bitLength =
      (Nat.log 2 (2 * n + 2) + 2) + (Nat.log 2 M + 2) + (4 * n + 4) +
      (splitLogSum n + 10 * n + Nat.log 2 K) +
      (Nat.log 2 (2 * n) + Nat.log 2 (2 * v) + Nat.log 2 K + 10) +
      (graphEdgeLogSum adj + (Nat.log 2 K + 10) * m) +
      (termLogSum ts + (Nat.log 2 (2 * n + 1) + Nat.log 2 K + 10) * k) +
      (Nat.log 2 (2 * n + 1) + Nat.log 2 (2 * n) + Nat.log 2 K + 10) := by
  have hm : (essentialFlowInstance adj ts v).m =
      adj.length + 1 + edgeCount adj + ts.length + 1 := essentialFlowInstance_m adj ts v
  have hdem : ((List.replicate (2 * adj.length + 2) (0 : ℤ)).map intBits).sum =
      4 * adj.length + 4 := by
    rw [List.map_replicate, List.sum_replicate, intBits_zero, smul_eq_mul]; omega
  unfold Instance.bitLength
  rw [hm]
  dsimp only [essentialFlowInstance]
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hdem,
    intBits_nat]
  rw [splitArcs_bits_sum adj.length (ts.length + 1) v hv,
    graphArcs_bits_sum adj (ts.length + 1),
    termArcs_bits_sum adj.length (ts.length + 1) ts,
    edgeBits_arc _ _ _ _ (.inl rfl),
    edgeBits_arc _ _ _ _ (.inr rfl)]
  omega

/-! ## Bounds on `bitLength` and `limbWidth` -/

/-- Every edge has `Edge.bits e ≥ 10`. -/
theorem edgeBits_ge_ten (e : Edge) : 10 ≤ e.bits := by
  simp only [Edge.bits, intBits]
  omega

/-- Lower bound `10 * (k + 2) ≤ (essentialFlowInstance adj ts v).bitLength`. -/
theorem essentialFlowInstance_bitLength_ge (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    10 * (ts.length + 2) ≤ (essentialFlowInstance adj ts v).bitLength := by
  have hlen : (essentialFlowInstance adj ts v).edges.length =
      adj.length + 1 + edgeCount adj + ts.length + 1 := essentialFlowInstance_m adj ts v
  have hsum : ∀ l : List Edge, 10 * l.length ≤ (l.map Edge.bits).sum := by
    intro l; induction l with
    | nil => simp only [List.length_nil, Nat.mul_zero, List.map_nil, List.sum_nil, le_refl]
    | cons e es ih =>
      have h10 := edgeBits_ge_ten e
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have h1 := hsum (essentialFlowInstance adj ts v).edges
  unfold Instance.bitLength
  omega

/-- `essentialFlowInstance` has positive `limbWidth` (at least `1`). -/
theorem essentialFlowInstance_limbWidth_pos (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    1 ≤ (essentialFlowInstance adj ts v).limbWidth :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Every capacity `u ≤ k + 1` (and in particular `K = k + 1`) is strictly less than
`2 ^ (essentialFlowInstance adj ts v).limbWidth`. -/
theorem essentialFlowInstance_K_lt_pow_limbWidth (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    ts.length + 1 < 2 ^ (essentialFlowInstance adj ts v).limbWidth := by
  have hge := essentialFlowInstance_bitLength_ge adj ts v
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (essentialFlowInstance adj ts v).bitLength
  unfold Instance.limbWidth
  omega

/-- Per-edge bit-length bound for edges of `essentialFlowInstance adj ts v`. -/
private theorem essentialFlowEdge_bits_le {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hg : GraphValid adj ts) (hv : v < adj.length)
    {e : Edge} (he : e ∈ (essentialFlowInstance adj ts v).edges) :
    e.bits ≤ 5 * (2 * adj.length + ts.length + 4) := by
  have hend := (essentialFlowInstance_isValid hg.adj_lt hg.terminals_lt hv).left e he
  have hlow : e.lower = 0 := by
    simp only [essentialFlowInstance, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton, List.mem_flatMap] at he
    rcases he with ((((⟨_, _, rfl⟩ | rfl) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl) <;> rfl
  have hup : e.upper.natAbs ≤ ts.length + 1 := by
    simp only [essentialFlowInstance, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton, List.mem_flatMap] at he
    rcases he with ((((⟨x, _, rfl⟩ | rfl) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl)
    · dsimp only [arc]; split_ifs <;> simp only [Int.natAbs_natCast] <;> omega
    · simp only [arc, Int.natAbs_natCast, le_refl]
    · simp only [arc, Int.natAbs_natCast, le_refl]
    · simp only [arc, Int.natAbs_natCast, le_refl]
    · simp only [arc, Int.natAbs_natCast, le_refl]
  have hcost : e.cost.natAbs ≤ 1 := by
    simp only [essentialFlowInstance, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton, List.mem_flatMap] at he
    rcases he with ((((⟨_, _, rfl⟩ | rfl) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl) <;>
      simp only [arc] <;> decide
  have h1 := Nat.log_le_self 2 e.tail
  have h2 := Nat.log_le_self 2 e.head
  have h3 := Nat.log_le_self 2 e.upper.natAbs
  have h4 := Nat.log_le_self 2 e.cost.natAbs
  have hlog0 : Nat.log 2 0 = 0 := by decide
  simp only [Edge.bits, intBits, hlow, Int.natAbs_zero, Int.natAbs_natCast, hlog0]
  dsimp only [essentialFlowInstance] at hend; omega

/-- Polynomial upper bound on `(essentialFlowInstance adj ts v).bitLength`. -/
theorem essentialFlowInstance_bitLength_le {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hg : GraphValid adj ts) (hv : v < adj.length) :
    let S := adj.length + edgeCount adj + ts.length + 2
    (essentialFlowInstance adj ts v).bitLength ≤ 16 * S ^ 2 := by
  intro S
  have hm : (essentialFlowInstance adj ts v).m =
      adj.length + 1 + edgeCount adj + ts.length + 1 := essentialFlowInstance_m adj ts v
  have hsum_le : ∀ (l : List Edge) (B : ℕ), (∀ e ∈ l, e.bits ≤ B) →
      (l.map Edge.bits).sum ≤ l.length * B := by
    intro l B hB; induction l with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, le_refl]
    | cons e es ih =>
      have he := hB e (List.mem_cons_self ..)
      have hes := ih fun e' he' => hB e' (List.mem_cons_of_mem _ he')
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
  have hesum := hsum_le (essentialFlowInstance adj ts v).edges
    (5 * (2 * adj.length + ts.length + 4)) (fun _ he => essentialFlowEdge_bits_le hg hv he)
  have hdem : ((essentialFlowInstance adj ts v).demand.map intBits).sum = 4 * adj.length + 4 := by
    simp only [essentialFlowInstance, List.map_replicate, List.sum_replicate, intBits_zero,
      smul_eq_mul]; omega
  have hn_bits : intBits (essentialFlowInstance adj ts v).n ≤ 2 * adj.length + 4 := by
    have := Nat.log_le_self 2 (2 * adj.length + 2)
    simp only [essentialFlowInstance, intBits_nat]; omega
  have hm_bits : intBits (essentialFlowInstance adj ts v).m ≤ S + 2 := by
    have hlog := Nat.log_le_self 2 (essentialFlowInstance adj ts v).m
    simp only [intBits_nat]; omega
  unfold Instance.bitLength
  have hbound : (essentialFlowInstance adj ts v).edges.length *
      (5 * (2 * adj.length + ts.length + 4)) ≤ 10 * (S * S) := by
    have h1 : (essentialFlowInstance adj ts v).edges.length ≤ S := by
      have hm' : (essentialFlowInstance adj ts v).edges.length =
          adj.length + 1 + edgeCount adj + ts.length + 1 := hm
      omega
    have h2 : 5 * (2 * adj.length + ts.length + 4) ≤ 10 * S := by omega
    calc (essentialFlowInstance adj ts v).edges.length *
          (5 * (2 * adj.length + ts.length + 4))
        ≤ S * (10 * S) := Nat.mul_le_mul h1 h2
      _ = 10 * (S * S) := by ring
  have hlin : (2 * adj.length + 4) + (S + 2) + (4 * adj.length + 4) ≤ 6 * (S * S) := by
    have h1 : 2 * adj.length + 4 + (S + 2) + (4 * adj.length + 4) ≤ 12 * S := by
      dsimp only [S]; omega
    have h2 : 2 ≤ S := by dsimp only [S]; omega
    nlinarith
  rw [Nat.pow_two S]; omega

/-- Linear bound on `Nat.log 2 (essentialFlowInstance adj ts v).bitLength`. -/
theorem log_essentialFlowInstance_bitLength_le {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hg : GraphValid adj ts) (hv : v < adj.length) :
    Nat.log 2 (essentialFlowInstance adj ts v).bitLength ≤
      2 * (adj.length + edgeCount adj + ts.length) + 12 := by
  set S := adj.length + edgeCount adj + ts.length + 2
  have hle := essentialFlowInstance_bitLength_le hg hv
  have h1 : Nat.log 2 (essentialFlowInstance adj ts v).bitLength ≤ Nat.log 2 (16 * S ^ 2) :=
    Nat.log_mono_right hle
  have h2 : 16 * S ^ 2 < 2 ^ (2 * S + 4) := by
    have hS : S < 2 ^ S := Nat.lt_two_pow_self
    have hS2 : S ^ 2 < 2 ^ (2 * S) := by
      calc S ^ 2 = S * S := Nat.pow_two S
        _ < 2 ^ S * 2 ^ S := Nat.mul_lt_mul'' hS hS
        _ = 2 ^ (2 * S) := by rw [← Nat.pow_add, Nat.two_mul]
    calc 16 * S ^ 2 < 16 * 2 ^ (2 * S) := Nat.mul_lt_mul_of_pos_left hS2 (by decide)
      _ = 2 ^ (2 * S + 4) := by rw [Nat.pow_add]; ring
  have h3 : Nat.log 2 (16 * S ^ 2) < 2 * S + 4 := (Nat.log_lt_iff_lt_pow (by decide)
    (by positivity)).mpr h2
  omega

/-! ## Single-digit `encodeInt` and exact `encode` word list -/

/-- `encodeInt ℓ 0 = [0, 0]` for every limb width `ℓ`. -/
theorem encodeInt_zero (ℓ : ℕ) : encodeInt ℓ 0 = [0, 0] := by
  simp only [encodeInt, lt_irrefl, ↓reduceIte, Int.natAbs_zero, Nat.digits_zero, List.length_nil]

/-- `encodeInt ℓ u = [0, 1, u]` for `0 < u < 2 ^ ℓ` (with `ℓ ≥ 1`). -/
theorem encodeInt_pos_lt {ℓ u : ℕ} (hu : 0 < u) (hlt : u < 2 ^ ℓ) :
    encodeInt ℓ (u : ℤ) = [0, 1, u] := by
  have hb : 1 < 2 ^ ℓ := by omega
  have hdig : Nat.digits (2 ^ ℓ) u = [u] := Nat.digits_of_lt (2 ^ ℓ) u (by omega) hlt
  simp only [encodeInt, show ¬((u : ℤ) < 0) by omega, ↓reduceIte, Int.natAbs_natCast, hdig,
    List.length_singleton]

/-- `encodeInt ℓ (-1) = [1, 1, 1]` whenever `1 ≤ ℓ`. -/
theorem encodeInt_neg_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : encodeInt ℓ (-1) = [1, 1, 1] := by
  have hlt : 1 < 2 ^ ℓ := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  have hdig : Nat.digits (2 ^ ℓ) 1 = [1] := Nat.digits_of_lt (2 ^ ℓ) 1 (by decide) hlt
  simp only [encodeInt, show (-1 : ℤ) < 0 by decide, ↓reduceIte, Int.natAbs_neg, Int.natAbs_one,
    hdig, List.length_singleton]

/-- 9-word encoding of a non-return arc `(a, b, 0, u, 0)` with `0 < u < 2 ^ ℓ`. -/
theorem edgeEncode_nonReturn {ℓ a b u : ℕ} (hu : 0 < u) (hlt : u < 2 ^ ℓ) :
    (arc a b u 0).encode ℓ = [a, b, 0, 0, 0, 1, u, 0, 0] := by
  simp only [Edge.encode, arc, encodeInt_zero, encodeInt_pos_lt hu hlt,
    List.cons_append, List.nil_append]

/-- 10-word encoding of the return arc `(a, b, 0, u, -1)` with `0 < u < 2 ^ ℓ` and `1 ≤ ℓ`. -/
theorem edgeEncode_return {ℓ a b u : ℕ} (hℓ : 1 ≤ ℓ) (hu : 0 < u) (hlt : u < 2 ^ ℓ) :
    (arc a b u (-1)).encode ℓ = [a, b, 0, 0, 0, 1, u, 1, 1, 1] := by
  simp only [Edge.encode, arc, encodeInt_zero, encodeInt_pos_lt hu hlt, encodeInt_neg_one hℓ,
    List.cons_append, List.nil_append]

/-- If every edge in `l` encodes to `9` words at limb width `ℓ`, then `flatMap` has length
`9 * l.length`. -/
private theorem length_flatMap_edgeEncode_nine {ℓ : ℕ} (l : List Edge)
    (hl : ∀ e ∈ l, (e.encode ℓ).length = 9) :
    (l.flatMap (Edge.encode ℓ)).length = 9 * l.length := by
  induction l with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero]
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hl e (List.mem_cons_self ..), ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')]; omega

/-- Exact length of the encoded edges list of `essentialFlowInstance adj ts v`. -/
private theorem essentialFlow_edges_encode_length (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    let I := essentialFlowInstance adj ts v
    (I.edges.flatMap (Edge.encode I.limbWidth)).length =
      9 * adj.length + 9 + 9 * edgeCount adj + 9 * ts.length + 10 := by
  intro I
  have hℓ : 1 ≤ I.limbWidth := essentialFlowInstance_limbWidth_pos adj ts v
  have hK : ts.length + 1 < 2 ^ I.limbWidth := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  have h1 : 1 < 2 ^ I.limbWidth := by omega
  have hsplit_len : (((List.range adj.length).map fun x =>
      arc (2 * x) (2 * x + 1) (if x = v then ts.length + 1 else 1) 0).flatMap
      (Edge.encode I.limbWidth)).length = 9 * adj.length := by
    rw [length_flatMap_edgeEncode_nine]
    · simp only [List.length_map, List.length_range]
    · intro e he; obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
      split_ifs
      · rw [edgeEncode_nonReturn (by omega) hK]; rfl
      · rw [edgeEncode_nonReturn (by decide) h1]; rfl
  have hgraph_len : (((List.range adj.length).flatMap fun x =>
      (adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) (ts.length + 1) 0).flatMap
      (Edge.encode I.limbWidth)).length = 9 * edgeCount adj := by
    rw [length_flatMap_edgeEncode_nine]
    · have hlen : (essentialFlowInstance adj ts v).edges.length =
          adj.length + 1 + edgeCount adj + ts.length + 1 := essentialFlowInstance_m adj ts v
      simp only [essentialFlowInstance, List.length_append, List.length_map,
        List.length_range, List.length_singleton] at hlen; omega
    · intro e he
      obtain ⟨_, _, _, _, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using he
      rw [edgeEncode_nonReturn (by omega) hK]; rfl
  have hterm_len : ((ts.map fun t => arc (2 * t + 1) (2 * adj.length + 1) (ts.length + 1) 0).flatMap
      (Edge.encode I.limbWidth)).length = 9 * ts.length := by
    rw [length_flatMap_edgeEncode_nine]
    · simp only [List.length_map]
    · intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      rw [edgeEncode_nonReturn (by omega) hK]; rfl
  have hsrc_len : (([arc (2 * adj.length) (2 * v) (ts.length + 1) 0]).flatMap
      (Edge.encode I.limbWidth)).length = 9 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      edgeEncode_nonReturn (by omega) hK]; rfl
  have hret_len : (([arc (2 * adj.length + 1) (2 * adj.length) (ts.length + 1) (-1)]).flatMap
      (Edge.encode I.limbWidth)).length = 10 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      edgeEncode_return hℓ (by omega) hK]; rfl
  have heq : I.edges =
      (List.range adj.length).map (fun x =>
        arc (2 * x) (2 * x + 1) (if x = v then ts.length + 1 else 1) 0) ++
      [arc (2 * adj.length) (2 * v) (ts.length + 1) 0] ++
      (List.range adj.length).flatMap (fun x =>
        (adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) (ts.length + 1) 0) ++
      ts.map (fun t => arc (2 * t + 1) (2 * adj.length + 1) (ts.length + 1) 0) ++
      [arc (2 * adj.length + 1) (2 * adj.length) (ts.length + 1) (-1)] := rfl
  rw [heq]
  simp only [List.flatMap_append, List.length_append, hsplit_len, hsrc_len, hgraph_len,
    hterm_len, hret_len]

/-- Exact length of `(essentialFlowInstance adj ts v).encode`. -/
theorem essentialFlowInstance_encode_length (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    (essentialFlowInstance adj ts v).encode.length =
      13 * adj.length + 9 * edgeCount adj + 9 * ts.length + 26 := by
  set I := essentialFlowInstance adj ts v
  have hdem_len : (I.demand.flatMap (encodeInt I.limbWidth)).length = 4 * adj.length + 4 := by
    simp only [I, essentialFlowInstance, List.length_flatMap, List.map_replicate, encodeInt_zero,
      List.length_cons, List.length_nil, List.sum_replicate, smul_eq_mul]; omega
  have hedges : (I.edges.flatMap (Edge.encode I.limbWidth)).length =
      9 * adj.length + 9 + 9 * edgeCount adj + 9 * ts.length + 10 :=
    essentialFlow_edges_encode_length adj ts v
  unfold Instance.encode
  simp only [List.length_cons, List.length_append, hdem_len]
  omega

end Papers.arxiv_2608_30945.RAM

end
