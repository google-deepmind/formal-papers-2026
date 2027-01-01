/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Bridge.Matching
public import Papers.arxiv_2608_30945.RAM.IO.Answer
public import Papers.arxiv_2608_30945.RAM.Matching.NetworkMath

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Pure decoding lemmas for `matchingFlowInstance`

Supports `RAM/Matching/Decode.lean` with:

* `HoldsMatching`: memory representation of a matching `M : List (ℕ × ℕ)` as `2 * M.length`
  consecutive words `[p_0, t_0, p_1, t_1, …]`.
* `ramMatchingOracle`: exposed matching oracle decoding `F.answer` via `RAM.matchingOfFlow`
  (identical in body to `RAM.flowMatchingOracle`), proved to satisfy `IsMatchingOracle`.
* Single-digit answer bounds: every feasible flow `f` of `matchingFlowInstance adj ps ts` has
  `0 ≤ f j < 2 ^ I.limbWidth`, so every encoded flow value takes at most `3` words and the full
  flow answer has length at most `1 + 3 * I.m`.
* Equivalence between scanning the middle arcs `(p, t)` in `(ps, adj[p].filter (· ∈ ts))` order
  with first-write-wins updates to `matchOf[t]` and `RAM.matchingOfFlow adj ps ts vals`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow

/-! ## Memory representation `HoldsMatching` -/

/-- Memory holds a matching `M : List (ℕ × ℕ)` as `2 * M.length` consecutive words at `ptr`:
`M[i].1` at `ptr + 2 * i` and `M[i].2` at `ptr + 2 * i + 1`. -/
@[expose] def HoldsMatching (mem : ℕ → ℕ) (ptr : ℕ) (M : List (ℕ × ℕ)) : Prop :=
  Block.HoldsList ptr (M.flatMap fun pt => [pt.1, pt.2]) mem

/-- The flattened pair list of a matching `M` has length `2 * M.length`. -/
theorem length_flatMap_pair (M : List (ℕ × ℕ)) :
    (M.flatMap fun pt => [pt.1, pt.2]).length = 2 * M.length := by
  induction M with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero]
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Reading index `2 * i` from the flattened pair list returns the first coordinate `M[i].1`. -/
private theorem getElem_flatMap_pair_even (M : List (ℕ × ℕ)) (i : ℕ) (hi : i < M.length) :
    (M.flatMap fun pt => [pt.1, pt.2])[2 * i]'(by rw [length_flatMap_pair]; omega) = M[i].1 := by
  induction M generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
      have hidx : 2 * (i' + 1) = (2 * i' + 1) + 1 := by omega
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem_cons_succ] using ih i' hi'

/-- Reading index `2 * i + 1` from the flattened pair list returns the second coordinate
`M[i].2`. -/
private theorem getElem_flatMap_pair_odd (M : List (ℕ × ℕ)) (i : ℕ) (hi : i < M.length) :
    (M.flatMap fun pt => [pt.1, pt.2])[2 * i + 1]'(by rw [length_flatMap_pair]; omega) =
      M[i].2 := by
  induction M generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
      have hidx : 2 * (i' + 1) + 1 = (2 * i' + 1 + 1) + 1 := by omega
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem_cons_succ] using ih i' hi'

/-- Reading `ptr + 2 * i` from a held matching yields `M[i].1`. -/
theorem HoldsMatching.get_fst {mem : ℕ → ℕ} {ptr : ℕ} {M : List (ℕ × ℕ)}
    (h : HoldsMatching mem ptr M) (i : ℕ) (hi : i < M.length) :
    mem (ptr + 2 * i) = M[i].1 := by
  have hg := h.get (2 * i) (by rw [length_flatMap_pair]; omega)
  rwa [getElem_flatMap_pair_even M i hi] at hg

/-- Reading `ptr + 2 * i + 1` from a held matching yields `M[i].2`. -/
theorem HoldsMatching.get_snd {mem : ℕ → ℕ} {ptr : ℕ} {M : List (ℕ × ℕ)}
    (h : HoldsMatching mem ptr M) (i : ℕ) (hi : i < M.length) :
    mem (ptr + 2 * i + 1) = M[i].2 := by
  have hg := h.get (2 * i + 1) (by rw [length_flatMap_pair]; omega)
  rw [getElem_flatMap_pair_odd M i hi] at hg
  simpa only [Nat.add_assoc] using hg

/-- Frame lemma for `HoldsMatching`. -/
theorem HoldsMatching.frame {mem mem' : ℕ → ℕ} {ptr : ℕ} {M : List (ℕ × ℕ)}
    (h : HoldsMatching mem ptr M)
    (heq : ∀ a, ptr ≤ a → a < ptr + 2 * M.length → mem' a = mem a) :
    HoldsMatching mem' ptr M :=
  Block.HoldsList.frame h fun a ha1 ha2 => heq a ha1 (by rwa [length_flatMap_pair] at ha2)

/-- Empty matching holds at any pointer. -/
theorem holdsMatching_nil (mem : ℕ → ℕ) (ptr : ℕ) : HoldsMatching mem ptr [] := by
  intro ⟨i, hi⟩
  simp only [List.flatMap_nil, List.length_nil] at hi
  omega

/-- Appending one pair `(p, t)` to a held matching. -/
theorem holdsMatching_append_singleton {mem : ℕ → ℕ} {ptr p t : ℕ} {M : List (ℕ × ℕ)}
    (h : HoldsMatching mem ptr M)
    (hp : mem (ptr + 2 * M.length) = p)
    (ht : mem (ptr + 2 * M.length + 1) = t) :
    HoldsMatching mem ptr (M ++ [(p, t)]) := by
  unfold HoldsMatching
  rw [List.flatMap_append, List.flatMap_singleton, Block.holdsList_append_iff]
  refine ⟨h, ?_⟩
  rw [length_flatMap_pair, Block.holdsList_cons_iff, Block.holdsList_cons_iff]
  refine ⟨hp, ht, ?_⟩
  intro ⟨i, hi⟩
  simp only [List.length_nil] at hi
  omega

/-! ## Exposed matching oracle matching `RAM.flowMatchingOracle` -/

/-- The matching oracle obtained by decoding `F.answer` on `matchingFlowInstance` via
`RAM.matchingOfFlow` (same body as `RAM.flowMatchingOracle`, exposed for word-RAM callers). -/
@[expose] noncomputable def ramMatchingOracle (F : FlowOracle) : Algorithm.MatchingOracle :=
  fun adj ps ts =>
    let I := matchingFlowInstance adj ps ts
    (decodeFlowAnswer I (F.answer I)).bind (matchingOfFlow adj ps ts)

/-- `ramMatchingOracle F` agrees with `matchingOfFlow` on the flow vector `f` encoded in
`F.answer`. -/
theorem ramMatchingOracle_eq_of_answer {F : FlowOracle} {adj : List (List ℕ)} {ps ts : List ℕ}
    {f : Fin (matchingFlowInstance adj ps ts).m → ℤ}
    (hout : F.answer (matchingFlowInstance adj ps ts) =
      1 :: (List.finRange (matchingFlowInstance adj ps ts).m).flatMap
        fun j => encodeInt (matchingFlowInstance adj ps ts).limbWidth (f j)) :
    ramMatchingOracle F adj ps ts =
      matchingOfFlow adj ps ts ((List.finRange _).map f) := by
  unfold ramMatchingOracle
  dsimp only
  rw [hout, decodeFlowAnswer_encoded, Option.bind_some]

/-- `ramMatchingOracle F` satisfies `IsMatchingOracle`
(delegates to `RAM.flowMatchingOracle_isMatchingOracle`). -/
theorem ramMatchingOracle_isMatchingOracle (F : FlowOracle) :
    IsMatchingOracle (ramMatchingOracle F) := by
  have heq : ramMatchingOracle F = RAM.flowMatchingOracle F := by
    funext adj ps ts
    rw [RAM.flowMatchingOracle_def]
    rfl
  rw [heq]
  exact RAM.flowMatchingOracle_isMatchingOracle F

/-! ## Single-digit flow bounds for `matchingFlowInstance` -/

/-- Every edge of `matchingFlowInstance adj ps ts` has lower capacity `0`. -/
theorem matchingFlowInstance_lower_zero (adj : List (List ℕ)) (ps ts : List ℕ)
    (j : Fin (matchingFlowInstance adj ps ts).m) :
    ((matchingFlowInstance adj ps ts).edge j).lower = 0 := by
  have hmem : (matchingFlowInstance adj ps ts).edge j ∈
      (matchingFlowInstance adj ps ts).edges := List.getElem_mem j.2
  simp only [matchingFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_singleton] at hmem
  rcases hmem with ((⟨_, _, heq⟩ | ⟨_, _, _, _, heq⟩) | ⟨_, _, heq⟩) | heq
  · rw [show (matchingFlowInstance adj ps ts).edge j = _ from heq.symm]; rfl
  · rw [show (matchingFlowInstance adj ps ts).edge j = _ from heq.symm]; rfl
  · rw [show (matchingFlowInstance adj ps ts).edge j = _ from heq.symm]; rfl
  · rw [show (matchingFlowInstance adj ps ts).edge j = _ from heq]; rfl

/-- Every edge of `matchingFlowInstance adj ps ts` has upper capacity at most `max 1 ts.length`. -/
theorem matchingFlowInstance_upper_toNat_le (adj : List (List ℕ)) (ps ts : List ℕ)
    (j : Fin (matchingFlowInstance adj ps ts).m) :
    ((matchingFlowInstance adj ps ts).edge j).upper.toNat ≤ max 1 ts.length := by
  have hmem : (matchingFlowInstance adj ps ts).edge j ∈
      (matchingFlowInstance adj ps ts).edges := List.getElem_mem j.2
  simp only [matchingFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_singleton] at hmem
  rcases hmem with ((⟨_, _, heq⟩ | ⟨_, _, _, _, heq⟩) | ⟨_, _, heq⟩) | heq
  · rw [show (matchingFlowInstance adj ps ts).edge j = _ from heq.symm]; dsimp only [arc]; omega
  · rw [show (matchingFlowInstance adj ps ts).edge j = _ from heq.symm]; dsimp only [arc]; omega
  · rw [show (matchingFlowInstance adj ps ts).edge j = _ from heq.symm]; dsimp only [arc]; omega
  · rw [show (matchingFlowInstance adj ps ts).edge j = _ from heq]; dsimp only [arc]; omega

/-- Every feasible integral flow `f` on `matchingFlowInstance adj ps ts` satisfies
`0 ≤ f j` and `(f j).natAbs < 2 ^ I.limbWidth`. -/
theorem matchingFlow_val_bounds {adj : List (List ℕ)} {ps ts : List ℕ}
    {f : Fin (matchingFlowInstance adj ps ts).m → ℤ}
    (hf : (matchingFlowInstance adj ps ts).IsFeasible (fun j => (f j : ℝ)))
    (j : Fin (matchingFlowInstance adj ps ts).m) :
    0 ≤ f j ∧ (f j).natAbs < 2 ^ (matchingFlowInstance adj ps ts).limbWidth := by
  have hlo : 0 ≤ ((matchingFlowInstance adj ps ts).edge j).lower := by
    rw [matchingFlowInstance_lower_zero]
  obtain ⟨hnn, hle⟩ := RAM.IO.nonneg_and_natAbs_le_of_isFeasible hf hlo
  have hup := matchingFlowInstance_upper_toNat_le adj ps ts j
  obtain ⟨h1, htl⟩ := lt_two_pow_matching_limbWidth adj ps ts
  exact ⟨hnn, by omega⟩

/-- A nonnegative integer strictly less than `2 ^ ℓ` encodes to at most `3` words in base
`2 ^ ℓ`. -/
theorem encodeInt_length_le_three {ℓ : ℕ} {z : ℤ} (hnn : 0 ≤ z)
    (hlt : z.natAbs < 2 ^ ℓ) :
    (encodeInt ℓ z).length ≤ 3 := by
  by_cases hz : z = 0
  · subst hz; rw [encodeInt_zero]; decide
  · have hpos : 0 < z.natAbs := by omega
    have hzn : (z.natAbs : ℤ) = z := by omega
    rw [← hzn, encodeInt_nat_pos hpos hlt]
    simp only [List.length_cons, List.length_nil]
    omega

/-- For any feasible integral flow `f` on `I = matchingFlowInstance adj ps ts`, the encoded answer
`1 :: (List.finRange I.m).flatMap (fun j => encodeInt I.limbWidth (f j))` has length at most
`1 + 3 * I.m`. -/
theorem matchingFlowAnswer_length_le {adj : List (List ℕ)} {ps ts : List ℕ}
    {f : Fin (matchingFlowInstance adj ps ts).m → ℤ}
    (hf : (matchingFlowInstance adj ps ts).IsFeasible (fun j => (f j : ℝ))) :
    (1 :: (List.finRange (matchingFlowInstance adj ps ts).m).flatMap
      fun j => encodeInt (matchingFlowInstance adj ps ts).limbWidth (f j)).length ≤
        1 + 3 * (matchingFlowInstance adj ps ts).m := by
  have hflat : ∀ l : List (Fin (matchingFlowInstance adj ps ts).m),
      (l.flatMap fun j => encodeInt (matchingFlowInstance adj ps ts).limbWidth (f j)).length ≤
        3 * l.length := by
    intro l
    induction l with
    | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero, le_refl]
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      obtain ⟨hnn, hlt⟩ := matchingFlow_val_bounds hf a
      have h3 := encodeInt_length_le_three hnn hlt
      omega
  have hle := hflat (List.finRange (matchingFlowInstance adj ps ts).m)
  rw [List.length_finRange] at hle
  simp only [List.length_cons]
  omega

/-! ## Middle-arc scan equivalence with `edgeFlowOn` and `matchingOfFlow` -/

/-- The middle bipartite arcs `(p, t)` of `matchingFlowInstance adj ps ts`. -/
@[expose] def midArcs (adj : List (List ℕ)) (ps ts : List ℕ) : List Edge :=
  ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0

/-- The number of middle arcs equals `midEdgeCount adj ps ts`. -/
theorem length_midArcs (adj : List (List ℕ)) (ps ts : List ℕ) :
    (midArcs adj ps ts).length = midEdgeCount adj ps ts := by
  unfold midArcs midEdgeCount
  induction ps with
  | nil => simp only [List.flatMap_nil, List.length_nil, List.map_nil, List.sum_nil]
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons,
      List.sum_cons, ih]

/-- `I.edges.dropLast` splits into source, middle, and sink arcs. -/
theorem matchingFlowInstance_edges_dropLast (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).edges.dropLast =
      ps.map (fun p => arc adj.length p 1 0) ++ midArcs adj ps ts ++
        ts.map (fun t => arc t (adj.length + 1) 1 0) := by
  unfold matchingFlowInstance midArcs
  dsimp only
  simp only [List.dropLast_concat]

/-- Zipping a concatenation `l₁ ++ l₂` with `ys` splits `ys` at `l₁.length`. -/
private theorem zip_append_left {α β : Type*} (l₁ l₂ : List α) (ys : List β) :
    (l₁ ++ l₂).zip ys = l₁.zip (ys.take l₁.length) ++ l₂.zip (ys.drop l₁.length) := by
  induction l₁ generalizing ys with
  | nil => simp only [List.nil_append, List.length_nil, List.take_zero, List.zip_nil_left,
      List.drop_zero]
  | cons a rest ih =>
    cases ys with
    | nil => simp only [List.zip_nil_right, List.take_nil, List.drop_nil, List.append_nil]
    | cons b yrest =>
      simp only [List.cons_append, List.zip_cons_cons, List.length_cons, List.take_succ_cons,
        List.drop_succ_cons, ih]

/-- `edgeFlowOn` distributes over appending edge lists. -/
private theorem edgeFlowOn_append (e₁ e₂ : List Edge) (vals : List ℤ) (u w : ℕ) :
    edgeFlowOn (e₁ ++ e₂) vals u w =
      edgeFlowOn e₁ (vals.take e₁.length) u w + edgeFlowOn e₂ (vals.drop e₁.length) u w := by
  unfold edgeFlowOn
  rw [zip_append_left, List.map_append, List.sum_append]

/-- `edgeFlowOn` is `0` if no edge in `es` matches `(u, w)`. -/
private theorem edgeFlowOn_eq_zero_of_forall {es : List Edge} {vals : List ℤ} {u w : ℕ}
    (h : ∀ e ∈ es, ¬(e.tail = u ∧ e.head = w)) : edgeFlowOn es vals u w = 0 := by
  unfold edgeFlowOn
  refine List.sum_eq_zero_iff.mpr fun x hx => ?_
  obtain ⟨ef, hef, rfl⟩ := List.mem_map.mp hx
  have hmem : ef.1 ∈ es := (List.of_mem_zip hef).left
  simp only [ite_eq_right (h ef.1 hmem)]

/-- For vertices `p, t < adj.length`, `edgeFlowOn` on `I.edges.dropLast` depends only on the
middle arcs and `vals.drop ps.length`. -/
theorem edgeFlowOn_dropLast_eq_midArcs {adj : List (List ℕ)} {ps ts : List ℕ}
    (vals : List ℤ) {p t : ℕ} (hp : p < adj.length) (ht : t < adj.length) :
    edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p t =
      edgeFlowOn (midArcs adj ps ts) (vals.drop ps.length) p t := by
  rw [matchingFlowInstance_edges_dropLast, edgeFlowOn_append, edgeFlowOn_append]
  have hsrc : edgeFlowOn (ps.map fun q => arc adj.length q 1 0)
      ((vals.take (ps.map (fun q => arc adj.length q 1 0) ++ midArcs adj ps ts).length).take
        (ps.map fun q => arc adj.length q 1 0).length) p t = 0 :=
    edgeFlowOn_eq_zero_of_forall fun e he => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
      dsimp only [arc]; omega
  have hsink : edgeFlowOn (ts.map fun s => arc s (adj.length + 1) 1 0)
      (vals.drop (ps.map (fun q => arc adj.length q 1 0) ++ midArcs adj ps ts).length) p t = 0 :=
    edgeFlowOn_eq_zero_of_forall fun e he => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
      dsimp only [arc]; omega
  rw [hsrc, hsink, Nat.zero_add, Nat.add_zero]
  have hlen : (ps.map fun q => arc adj.length q 1 0).length = ps.length := List.length_map _
  rw [hlen, List.length_append, hlen, List.drop_take]
  unfold edgeFlowOn
  have hzip : (midArcs adj ps ts).zip ((vals.drop ps.length).take (midArcs adj ps ts).length) =
      (midArcs adj ps ts).zip (vals.drop ps.length) := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp only [List.length_zip, List.length_take]; omega
    · simp only [List.getElem_zip, List.getElem_take]
  rw [Nat.add_sub_cancel_left, hzip]

/-- Positive `edgeFlowOn` on a single row of middle arcs for vertex `p` is equivalent to some
filtered neighbour equal to `t` having positive flow value. -/
private theorem pos_edgeFlowOn_row_iff (p t : ℕ) (row : List ℕ) (vs : List ℤ)
    (hlen : row.length ≤ vs.length) :
    0 < edgeFlowOn (row.map fun u => arc p u 1 0) vs p t ↔
      ∃ s, ∃ hs : s < row.length, row[s] = t ∧ 0 < vs[s]'(by omega) := by
  induction row generalizing vs with
  | nil =>
    simp only [List.map_nil, edgeFlowOn, List.zip_nil_left, List.sum_nil,
      Nat.lt_irrefl, List.length_nil, Nat.not_lt_zero]
    exact ⟨False.elim, fun ⟨_, hs, _⟩ => hs⟩
  | cons u rest ih =>
    cases vs with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
    | cons v vrest =>
      have hlen' : rest.length ≤ vrest.length := by
        simp only [List.length_cons] at hlen; omega
      have hstep : edgeFlowOn ((u :: rest).map fun x => arc p x 1 0) (v :: vrest) p t =
          (if u = t then v.toNat else 0) +
            edgeFlowOn (rest.map fun x => arc p x 1 0) vrest p t := by
        unfold edgeFlowOn
        simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, arc, true_and]
      rw [hstep]
      constructor
      · intro hpos
        by_cases hut : u = t ∧ 0 < v.toNat
        · refine ⟨0, by simp only [List.length_cons]; omega, hut.left, ?_⟩
          simp only [List.getElem_cons_zero]; omega
        · have hz : (if u = t then v.toNat else 0) = 0 := by
            by_cases h1 : u = t
            · rw [ite_eq_left h1]; omega
            · rw [ite_eq_right h1]
          rw [hz, Nat.zero_add] at hpos
          obtain ⟨s, hs, heq, hv⟩ := (ih vrest hlen').mp hpos
          exact ⟨s + 1, by simp only [List.length_cons]; omega, heq, hv⟩
      · rintro ⟨s, hs, heq, hv⟩
        cases s with
        | zero =>
          simp only [List.getElem_cons_zero] at heq hv
          rw [ite_eq_left heq]; omega
        | succ s' =>
          simp only [List.getElem_cons_succ] at heq hv
          have hs' : s' < rest.length := by simp only [List.length_cons] at hs; omega
          have hpos := (ih vrest hlen').mpr ⟨s', hs', heq, hv⟩
          omega

/-- For duplicate-free `ps` and `i < ps.length`, `edgeFlowOn` on `midArcs adj ps ts` for
`(ps[i], t)` reduces to the `i`-th row slice starting at offset `midEdgeCount adj (ps.take i) ts`.
-/
theorem edgeFlowOn_midArcs_getElem {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps : ps.Nodup) {i : ℕ} (hi : i < ps.length) (t : ℕ) (vs : List ℤ) :
    edgeFlowOn (midArcs adj ps ts) vs ps[i] t =
      edgeFlowOn (((adj.getD ps[i] []).filter (· ∈ ts)).map fun u => arc ps[i] u 1 0)
        (vs.drop (midEdgeCount adj (ps.take i) ts)) ps[i] t := by
  have hsp : ps = ps.take i ++ ps[i] :: ps.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hmid : midArcs adj ps ts =
      midArcs adj (ps.take i) ts ++
        ((((adj.getD ps[i] []).filter (· ∈ ts)).map fun u => arc ps[i] u 1 0) ++
        midArcs adj (ps.drop (i + 1)) ts) := by
    unfold midArcs
    conv_lhs => rw [hsp]
    simp only [List.flatMap_append, List.flatMap_cons]
  rw [hmid, edgeFlowOn_append, length_midArcs, edgeFlowOn_append]
  have hnot_pre : ps[i] ∉ ps.take i := fun hmem => by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take, Nat.min_eq_left (by omega)] at hj
    rw [List.getElem_take] at hjeq
    have := (List.nodup_iff_injective_getElem.mp hps)
      (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, hi⟩) hjeq
    simp only [Fin.mk.injEq] at this; omega
  have hnot_post : ps[i] ∉ ps.drop (i + 1) := fun hmem => by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_drop] at hj
    rw [List.getElem_drop] at hjeq
    have := (List.nodup_iff_injective_getElem.mp hps)
      (a₁ := ⟨i + 1 + j, by omega⟩) (a₂ := ⟨i, hi⟩) hjeq
    simp only [Fin.mk.injEq] at this; omega
  have hpre : edgeFlowOn (midArcs adj (ps.take i) ts)
      (vs.take (midEdgeCount adj (ps.take i) ts)) ps[i] t = 0 :=
    edgeFlowOn_eq_zero_of_forall fun e he ⟨htail, _⟩ => by
      obtain ⟨q, hq, he'⟩ := List.mem_flatMap.mp he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he'
      exact hnot_pre (htail ▸ hq)
  have hpost : edgeFlowOn (midArcs adj (ps.drop (i + 1)) ts)
      ((vs.drop (midEdgeCount adj (ps.take i) ts)).drop
        (((adj.getD ps[i] []).filter (· ∈ ts)).map fun u => arc ps[i] u 1 0).length) ps[i] t = 0 :=
    edgeFlowOn_eq_zero_of_forall fun e he ⟨htail, _⟩ => by
      obtain ⟨q, hq, he'⟩ := List.mem_flatMap.mp he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he'
      exact hnot_post (htail ▸ hq)
  rw [hpre, hpost, Nat.zero_add, Nat.add_zero]
  unfold edgeFlowOn
  have hzip :
      (((adj.getD ps[i] []).filter (· ∈ ts)).map fun u => arc ps[i] u 1 0).zip
        ((vs.drop (midEdgeCount adj (ps.take i) ts)).take
          (((adj.getD ps[i] []).filter (· ∈ ts)).map fun u => arc ps[i] u 1 0).length) =
      (((adj.getD ps[i] []).filter (· ∈ ts)).map fun u => arc ps[i] u 1 0).zip
        (vs.drop (midEdgeCount adj (ps.take i) ts)) := by
    refine List.ext_getElem ?_ fun k h1 h2 => ?_
    · simp only [List.length_zip, List.length_take]; omega
    · simp only [List.getElem_zip, List.getElem_take]
  rw [hzip]

/-- Main scan characterization: for `ps.Nodup`, `p = ps[i] < n`, `t < n`, and `vals` of length
`I.m`, `0 < edgeFlowOn I.edges.dropLast vals ps[i] t` iff some filtered neighbour in row `ps[i]`
equals `t` and its entry in `vals` (at `ps.length + midEdgeCount adj (ps.take i) ts + s`) is
strictly positive. -/
theorem pos_edgeFlowOn_dropLast_iff {adj : List (List ℕ)} {ps ts : List ℕ} {vals : List ℤ}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length)
    (hvals : vals.length = (matchingFlowInstance adj ps ts).m)
    {i : ℕ} (hi : i < ps.length) {t : ℕ} (ht : t < adj.length) :
    0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals ps[i] t ↔
      ∃ s, ∃ hs : s < ((adj.getD ps[i] []).filter (· ∈ ts)).length,
        ((adj.getD ps[i] []).filter (· ∈ ts))[s] = t ∧
          0 < vals[ps.length + midEdgeCount adj (ps.take i) ts + s]'(by
            have hm := matchingFlowInstance_m adj ps ts
            have hmid_le : midEdgeCount adj (ps.take i) ts +
                ((adj.getD ps[i] []).filter (· ∈ ts)).length ≤ midEdgeCount adj ps ts := by
              unfold midEdgeCount
              have hsp : ps = ps.take (i + 1) ++ ps.drop (i + 1) :=
                (List.take_append_drop _ _).symm
              conv_rhs => rw [hsp, List.map_append, List.sum_append]
              rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton]
              omega
            omega) := by
  have hp_lt : ps[i] < adj.length := hps_lt ps[i] (List.getElem_mem hi)
  rw [edgeFlowOn_dropLast_eq_midArcs vals hp_lt ht, edgeFlowOn_midArcs_getElem hps hi t]
  have hm := matchingFlowInstance_m adj ps ts
  have hmid_le : midEdgeCount adj (ps.take i) ts +
      ((adj.getD ps[i] []).filter (· ∈ ts)).length ≤ midEdgeCount adj ps ts := by
    unfold midEdgeCount
    have hsp : ps = ps.take (i + 1) ++ ps.drop (i + 1) := (List.take_append_drop _ _).symm
    conv_rhs => rw [hsp, List.map_append, List.sum_append]
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    omega
  have hlen : ((adj.getD ps[i] []).filter (· ∈ ts)).length ≤
      ((vals.drop ps.length).drop (midEdgeCount adj (ps.take i) ts)).length := by
    simp only [List.length_drop]; omega
  rw [pos_edgeFlowOn_row_iff ps[i] t _ _ hlen]
  constructor
  · rintro ⟨s, hs, heq, hv⟩
    refine ⟨s, hs, heq, ?_⟩
    simpa only [List.getElem_drop, Nat.add_assoc] using hv
  · rintro ⟨s, hs, heq, hv⟩
    refine ⟨s, hs, heq, ?_⟩
    simpa only [List.getElem_drop, Nat.add_assoc] using hv

/-- `find?` on `ps.take (i + 1)` updates from `ps.take i` with first-match-wins semantics. -/
theorem find?_take_succ {α : Type*} (l : List α) (P : α → Bool) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).find? P =
      match (l.take i).find? P with
      | some a => some a
      | none => if P l[i] then some l[i] else none := by
  rw [List.take_succ_eq_append_getElem hi, List.find?_append]
  cases (l.take i).find? P with
  | some a => rfl
  | none =>
    simp only [List.find?_singleton]
    rfl

/-- Relates the `matchOf` array (`matchOf t = p + 1` for `some p`, `0` for `none`) to
`RAM.matchingOfFlow adj ps ts vals`. -/
theorem matchingOfFlow_eq_of_matchOf {adj : List (List ℕ)} {ps ts : List ℕ} {vals : List ℤ}
    {matchOf : ℕ → ℕ}
    (hret : vals.getD ((matchingFlowInstance adj ps ts).m - 1) 0 = (ts.length : ℤ))
    (hmatch : ∀ t ∈ ts, matchOf t =
      match ps.find? (fun p => 0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast
          vals p t) with
      | some p => p + 1
      | none => 0) :
    (∀ t ∈ ts, matchOf t ≠ 0) →
      matchingOfFlow adj ps ts vals = some (ts.map fun t => (matchOf t - 1, t)) := by
  intro hnz
  unfold matchingOfFlow
  dsimp only
  rw [ite_eq_left hret]
  have hmap : ∀ l : List ℕ, (∀ t ∈ l, t ∈ ts) →
      l.mapM (fun t =>
        (ps.find? fun p => 0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast
          vals p t).map (·, t)) =
      some (l.map fun t => (matchOf t - 1, t)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons t rest ih =>
      have ht : t ∈ ts := hl t List.mem_cons_self
      have hm := hmatch t ht
      have htnz := hnz t ht
      cases hfind : ps.find? (fun p =>
          0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p t) with
      | none => rw [hfind] at hm; exact absurd hm htnz
      | some p =>
        rw [hfind] at hm
        have hm' : matchOf t = p + 1 := hm
        have hsub : matchOf t - 1 = p := by omega
        rw [List.mapM_cons, hfind, ih (fun x hx => hl x (List.mem_cons_of_mem t hx))]
        simp only [List.map_cons, hsub]
        rfl
  exact hmap ts fun _ h => h

/-- If some `t ∈ ts` has `matchOf t = 0`, then `matchingOfFlow adj ps ts vals = none`. -/
theorem matchingOfFlow_eq_none_of_matchOf_zero {adj : List (List ℕ)} {ps ts : List ℕ}
    {vals : List ℤ} {matchOf : ℕ → ℕ}
    (hmatch : ∀ t ∈ ts, matchOf t =
      match ps.find? (fun p => 0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast
          vals p t) with
      | some p => p + 1
      | none => 0)
    {t : ℕ} (ht : t ∈ ts) (hz : matchOf t = 0) :
    matchingOfFlow adj ps ts vals = none := by
  unfold matchingOfFlow
  dsimp only
  split_ifs with hret
  · have hnone : ps.find? (fun p =>
        0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p t) = none := by
      have hm := hmatch t ht
      cases hfind : ps.find? (fun p =>
          0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p t) with
      | none => rfl
      | some p =>
        rw [hfind] at hm
        have hm' : matchOf t = p + 1 := hm
        omega
    have hmem_none : ∀ l : List ℕ, t ∈ l →
        l.mapM (fun u =>
          (ps.find? fun p => 0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast
            vals p u).map (·, u)) = none := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a rest ih =>
        simp only [List.mapM_cons]
        rcases List.mem_cons.mp hl with rfl | hrest
        · rw [hnone]; rfl
        · cases (ps.find? fun p =>
              0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p a).map (·, a)
          · rfl
          · rw [ih hrest]; rfl
    exact hmem_none ts ht
  · rfl

end Papers.arxiv_2608_30945.RAM.Matching

end
