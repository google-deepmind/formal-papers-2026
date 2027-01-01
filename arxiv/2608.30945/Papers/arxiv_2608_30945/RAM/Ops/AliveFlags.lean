/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Weighted.Layout

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.Nodup
import Papers.arxiv_2608_30945.GL.State

/-!
# Shared list lemmas and word-RAM subroutines for Algorithm 4 state operations

Provides pure list, edge-count, and `HoldsState` frame lemmas alongside two reusable `rand`-free
word-RAM building blocks used across `RAM/Ops/`:

* `setFlagsCode`: sets or clears `flag[x] := val` for every `x` in an array `xs` in `O(|xs| + 1)`.
* `eraseFromAliveCode`: removes a vertex `v` from `S.alive` and clears `isAlive[v]` in
  `O(|S.alive| + 1)` instructions without moving the frontier.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Ops

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Pure list and edge-count lemmas -/

/-- For a duplicate-free list, `List.erase` coincides with filtering `· ≠ v`. -/
theorem erase_eq_filter_ne_of_nodup {l : List ℕ} (hnd : l.Nodup) (v : ℕ) :
    l.erase v = l.filter (· ≠ v) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    by_cases hav : a = v
    · subst hav
      have hfil : rest.filter (· ≠ a) = rest :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true fun h => ha (h ▸ hx)
      simp only [List.erase_cons_head, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, hfil]
    · have hbeq : (a == v) = false := beq_false_of_ne hav
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ne_eq,
        hav, not_false_eq_true, decide_true, ih hrest]

/-- Helper: mapping a list of lists with pointwise non-increasing row lengths does not increase
`Algorithm.numEdges`. -/
private theorem numEdges_le_of_forall₂ {xs ys : List (List ℕ)}
    (h : List.Forall₂ (fun a b => a.length ≤ b.length) xs ys) :
    Algorithm.numEdges xs ≤ Algorithm.numEdges ys := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hab _ ih =>
    simp only [Algorithm.numEdges, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Deleting one arc does not increase `numEdges`. -/
theorem numEdges_deleteArc_le (adj : List (List ℕ)) (a b : ℕ) :
    Algorithm.numEdges (Algorithm.deleteArc adj a b) ≤ Algorithm.numEdges adj := by
  unfold Algorithm.deleteArc
  refine numEdges_le_of_forall₂
    (List.forall₂_iff_get.mpr ⟨List.length_modify _ _ _, fun i hi _ => ?_⟩)
  simp only [List.get_eq_getElem, List.getElem_modify]
  split_ifs
  · exact List.length_filter_le _ _
  · exact le_refl _

/-- Deleting a vertex does not increase `numEdges` (delegates to `GL.State`). -/
theorem numEdges_deleteVertex_le (adj : List (List ℕ)) (t : ℕ) :
    Algorithm.numEdges (Algorithm.deleteVertex adj t) ≤ Algorithm.numEdges adj :=
  Papers.arxiv_2608_30945.numEdges_deleteVertex_le adj t

/-- `List.eraseDups` never increases list length. -/
theorem length_eraseDups_le : ∀ l : List ℕ, l.eraseDups.length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: rest => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have hsub := List.length_filter_le (fun b => !(b == a)) rest
    have ih := length_eraseDups_le (rest.filter fun b => !(b == a))
    omega
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- `List.eraseDups` fixes duplicate-free lists. -/
theorem eraseDups_eq_self_of_nodup : ∀ {l : List ℕ}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: rest, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    have hfil : (rest.filter fun b => !(b == a)) = rest := by
      refine List.filter_eq_self.mpr fun x hx => ?_
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      simp only [beq_false_of_ne hne, Bool.not_false]
    rw [List.eraseDups_cons, hfil, eraseDups_eq_self_of_nodup hrest]

/-- Contracting a vertex into a terminal does not increase `numEdges`
(delegates to `GL.State`). -/
theorem numEdges_contractInto_le (adj : List (List ℕ)) (p t : ℕ) :
    Algorithm.numEdges (Algorithm.contractInto adj p t) ≤ Algorithm.numEdges adj :=
  Papers.arxiv_2608_30945.numEdges_contractInto_le adj p t

/-- Single-pass row contraction with a 1-bit `seenT` flag: replaces `p` by `t`, emits `t` only
when `seenT = false`, and emits every other element unchanged. -/
@[expose] def dedupReplaceRow (p t : ℕ) : Bool → List ℕ → List ℕ
  | _, [] => []
  | seenT, u :: rest =>
    if u = p ∨ u = t then
      if seenT then dedupReplaceRow p t true rest
      else t :: dedupReplaceRow p t true rest
    else
      u :: dedupReplaceRow p t seenT rest

/-- `dedupReplaceRow` never increases list length. -/
theorem length_dedupReplaceRow_le (p t : ℕ) (seenT : Bool) (row : List ℕ) :
    (dedupReplaceRow p t seenT row).length ≤ row.length := by
  induction row generalizing seenT with
  | nil => exact Nat.le_refl 0
  | cons u rest ih =>
    simp only [dedupReplaceRow, List.length_cons]
    by_cases h : u = p ∨ u = t
    · rw [ite_eq_left h]
      cases seenT
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ (ih true)
      · simp only [↓reduceIte]
        exact Nat.le_trans (ih true) (Nat.le_succ _)
    · rw [ite_eq_right h, List.length_cons]
      exact Nat.succ_le_succ (ih seenT)

/-- `dedupReplaceRow` when `seenT = true` simply removes `t` from the mapped row. -/
private theorem dedupReplaceRow_true_eq_filter (p t : ℕ) (row : List ℕ) :
    dedupReplaceRow p t true row =
      (row.map fun u => if u = p then t else u).filter fun b => !(b == t) := by
  induction row with
  | nil => rfl
  | cons u rest ih =>
    simp only [dedupReplaceRow, List.map_cons, List.filter_cons, ↓reduceIte]
    by_cases h : u = p ∨ u = t
    · have heq : (if u = p then t else u) = t := by
        rcases h with rfl | rfl
        · exact ite_eq_left rfl
        · by_cases hp : u = p <;> simp only [hp, ↓reduceIte]
      simp only [h, ↓reduceIte, heq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ih]
    · have hup : u ≠ p := fun hp => h (Or.inl hp)
      have hut : u ≠ t := fun ht => h (Or.inr ht)
      simp only [hup, hut, or_self, ↓reduceIte, beq_false_of_ne hut, Bool.not_false, ih]

/-- For a `Nodup` list `row`, `((row.map replace).filter (! · == t))` is `Nodup`. -/
private theorem nodup_filter_ne_map_replace {p t : ℕ} {row : List ℕ} (hnd : row.Nodup) :
    ((row.map fun u => if u = p then t else u).filter fun b => !(b == t)).Nodup := by
  induction row with
  | nil => exact List.nodup_nil
  | cons u rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hu, hrest⟩
    simp only [List.map_cons, List.filter_cons]
    by_cases h : u = p ∨ u = t
    · have heq : (if u = p then t else u) = t := by
        rcases h with rfl | rfl
        · exact ite_eq_left rfl
        · by_cases hp : u = p <;> simp only [hp, ↓reduceIte]
      simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest
    · have hup : u ≠ p := fun hp => h (Or.inl hp)
      have hut : u ≠ t := fun ht => h (Or.inr ht)
      simp only [hup, ↓reduceIte, beq_false_of_ne hut, Bool.not_false]
      refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
      intro hmem
      obtain ⟨hmap, _⟩ := List.mem_filter.mp hmem
      obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp hmap
      have hwp : w ≠ p := fun hwp => by
        rw [ite_eq_left hwp] at hw_eq
        exact hut hw_eq.symm
      rw [ite_eq_right hwp] at hw_eq
      exact hu (hw_eq ▸ hw)

/-- For any duplicate-free row, the 1-bit `dedupReplaceRow` pass computes the exact row produced
by `Algorithm.contractInto`. -/
theorem dedupReplaceRow_eq_eraseDups {p t : ℕ} {row : List ℕ} (hnd : row.Nodup) :
    dedupReplaceRow p t false row =
      (row.map fun u => if u = p then t else u).eraseDups := by
  induction row with
  | nil => rfl
  | cons u rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hu, hrest⟩
    simp only [dedupReplaceRow, List.map_cons, Bool.false_eq_true, ↓reduceIte]
    rw [List.eraseDups_cons]
    by_cases h : u = p ∨ u = t
    · have heq : (if u = p then t else u) = t := by
        rcases h with rfl | rfl
        · exact ite_eq_left rfl
        · by_cases hp : u = p <;> simp only [hp, ↓reduceIte]
      rw [ite_eq_left h, heq, dedupReplaceRow_true_eq_filter,
        eraseDups_eq_self_of_nodup (nodup_filter_ne_map_replace hrest)]
    · have hup : u ≠ p := fun hp => h (Or.inl hp)
      have hut : u ≠ t := fun ht => h (Or.inr ht)
      rw [ite_eq_right h, ite_eq_right hup]
      have hfil : ((rest.map fun x => if x = p then t else x).filter fun b => !(b == u)) =
          rest.map fun x => if x = p then t else x := by
        refine List.filter_eq_self.mpr fun y hy => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        by_cases hwp : w = p
        · rw [ite_eq_left hwp, beq_false_of_ne hut.symm, Bool.not_false]
        · have hwu : w ≠ u := fun hwu => hu (hwu ▸ hw)
          rw [ite_eq_right hwp, beq_false_of_ne hwu, Bool.not_false]
      rw [hfil, ih hrest]

/-- Append-one step for `dedupReplaceRow`. -/
theorem dedupReplaceRow_append_singleton (p t : ℕ) (seenT : Bool) (pre : List ℕ) (u : ℕ) :
    dedupReplaceRow p t seenT (pre ++ [u]) =
      dedupReplaceRow p t seenT pre ++
        dedupReplaceRow p t (seenT || pre.any fun x => x == p || x == t) [u] := by
  induction pre generalizing seenT with
  | nil => simp only [List.nil_append, dedupReplaceRow, List.any_nil, Bool.or_false]
  | cons a rest ih =>
    rw [List.cons_append, dedupReplaceRow, dedupReplaceRow, List.any_cons]
    by_cases h : a = p ∨ a = t
    · have hpt : (a == p || a == t) = true := by
        rcases h with rfl | rfl
        · simp only [beq_self_eq_true, Bool.true_or]
        · simp only [beq_self_eq_true, Bool.or_true]
      simp only [h, ↓reduceIte, hpt, Bool.true_or, Bool.or_true]
      cases seenT
      · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, ih true, Bool.true_or]
      · simp only [↓reduceIte, ih true, Bool.true_or]
    · have hap : a ≠ p := fun hp => h (Or.inl hp)
      have hat : a ≠ t := fun ht => h (Or.inr ht)
      have hpt : (a == p || a == t) = false := by
        simp only [beq_false_of_ne hap, beq_false_of_ne hat, Bool.or_false]
      simp only [h, ↓reduceIte, hpt, Bool.false_or, List.cons_append, ih seenT]

/-! ## `HoldsState` update helper for CSR-only mutations -/

/-- Helper: updating only memory at or above `offBase st n` preserves `HoldsHeader` when
`adj'.length = S.adj.length`. -/
private theorem holdsHeader_with_csr {mem mem' : ℕ → ℕ} {st ℓ capE : ℕ} {S : Algorithm.GLWState}
    {adj' : List (List ℕ)} (hh : HoldsHeader mem st ℓ capE S) (hlen : adj'.length = S.adj.length)
    (hhdr : ∀ d < 16, mem' (st + d) = mem (st + d)) :
    HoldsHeader mem' st ℓ capE { S with adj := adj' } := by
  refine ⟨by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.n_eq,
    (hhdr _ (by decide)).trans hh.limb_width_eq, (hhdr _ (by decide)).trans hh.alive_len_eq,
    (hhdr _ (by decide)).trans hh.alive_ptr_eq,
    by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.is_alive_ptr_eq,
    (hhdr _ (by decide)).trans hh.k_eq,
    by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.term_ptr_eq,
    by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.is_term_ptr_eq,
    by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.cap_ptr_eq,
    by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.wt_ptr_eq,
    by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.part_ptr_eq,
    by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.off_ptr_eq,
    by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.edge_ptr_eq,
    by dsimp only; rw [hlen]; exact (hhdr _ (by decide)).trans hh.seen_ptr_eq,
    (hhdr _ (by decide)).trans hh.cap_edges_eq⟩

/-- Updating only the CSR region `[offBase st n, edgeBase st n + capE)` in memory preserves
`HoldsState` with the new adjacency list `adj'`. -/
theorem HoldsState.with_csr {mem mem' : ℕ → ℕ} {st ℓ capE fr : ℕ} {S : Algorithm.GLWState}
    {adj' : List (List ℕ)} (hwf : StateWellFormed S) (h : HoldsState mem st ℓ capE fr S)
    (hlen : adj'.length = S.adj.length) (hcapE' : Algorithm.numEdges adj' ≤ capE)
    (hcsr' : HoldsCSR mem' (offBase st S.adj.length) (edgeBase st S.adj.length) adj')
    (hframe : ∀ p, p < offBase st S.adj.length ∨ stateEnd st S.adj.length capE ≤ p →
      mem' p = mem p) :
    HoldsState mem' st ℓ capE fr { S with adj := adj' } := by
  have hAlLen := hwf.alive_length_le
  have hTLen := hwf.terminals_length_le
  have hCLen : S.capacities.length ≤ S.adj.length := hwf.capacities_len ▸ hTLen
  have hWLen : S.weights.length ≤ S.adj.length := le_of_eq hwf.weights_len
  have hPLen : S.part.length ≤ S.adj.length := le_of_eq hwf.part_len
  have houtside : ∀ p, p < st ∨ stateEnd st S.adj.length capE ≤ p → mem' p = mem p :=
    fun p hp => hframe p (hp.imp (fun h1 => by dsimp only [offBase]; omega) id)
  have hhdr : ∀ d < 16, mem' (st + d) = mem (st + d) :=
    fun d hd => hframe _ (Or.inl (by dsimp only [offBase]; omega))
  refine ⟨h.one_le_limb_width, hcapE', by rw [hlen]; exact h.state_end_le,
                                          holdsHeader_with_csr h.header hlen hhdr,
    h.alive.frame fun p _ hp =>
      hframe p (Or.inl (by dsimp only [aliveBase, offBase] at hp ⊢; omega)),
    fun v hv => by
      dsimp only at hv ⊢; rw [hlen] at hv ⊢
      exact (hframe _ (Or.inl (by dsimp only [isAliveBase, offBase]; omega))).trans
        (h.is_alive v hv),
    by dsimp only; rw [hlen]; exact h.terms.frame fun p _ hp =>
      hframe p (Or.inl (by dsimp only [termBase, offBase] at hp ⊢; omega)),
    fun v hv => by
      dsimp only at hv ⊢; rw [hlen] at hv ⊢
      exact (hframe _ (Or.inl (by dsimp only [isTermBase, offBase]; omega))).trans
        (h.is_term v hv),
    fun i hi => by
      dsimp only at hi ⊢; rw [hlen]
      rw [hframe _ (Or.inl (by dsimp only [capPtrBase, offBase]; omega))]
      obtain ⟨hnum, hout⟩ := h.cap i hi
      exact ⟨hnum.frame_of_inside hout houtside, hout⟩,
    fun v hv => by
      dsimp only at hv ⊢; rw [hlen]
      rw [hframe _ (Or.inl (by dsimp only [wtPtrBase, offBase]; omega))]
      obtain ⟨hnum, hout⟩ := h.wt v hv
      exact ⟨hnum.frame_of_inside hout houtside, hout⟩,
    by dsimp only; rw [hlen]; exact h.part.frame fun p _ hp =>
      hframe p (Or.inl (by dsimp only [partBase, offBase] at hp ⊢; omega)),
    by dsimp only; rw [hlen]; exact hcsr',
    fun v hv => by
      dsimp only at hv ⊢; rw [hlen] at hv ⊢
      rw [hframe _ (Or.inl (by dsimp only [seenBase, offBase]; omega)), hhdr _ (by decide)]
      exact h.seen_le v hv,
    fun p hp => (houtside p (Or.inr (le_trans h.state_end_le hp))).trans (h.zero_above p hp)⟩

/-! ## Routine 1: `setFlagsCode` (`flag[x] := val` for `x ∈ xs`) -/

namespace SetFlagsReg
/-- Base address of flag array (`n` words). -/
abbrev rFlag : Fin 7 := ⟨0, by decide⟩
/-- Base address of vertex list `xs`. -/
abbrev rPtr : Fin 7 := ⟨1, by decide⟩
/-- Length of `xs`. -/
abbrev rLen : Fin 7 := ⟨2, by decide⟩
/-- Value written to each `flag[x]`. -/
abbrev rVal : Fin 7 := ⟨3, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 7 := ⟨4, by decide⟩
/-- Loop index. -/
abbrev rIdx : Fin 7 := ⟨5, by decide⟩
/-- Scratch address / loaded vertex. -/
abbrev rTmp : Fin 7 := ⟨6, by decide⟩
end SetFlagsReg

section SetFlags
open SetFlagsReg

/-- Loop body of `setFlagsCode`. -/
@[expose] def setFlagsBody : Code .standard 7 :=
  ram[
    rTmp ← rPtr + rIdx;
    rTmp ← *rTmp;
    rTmp ← rFlag + rTmp;
    *rTmp ← rVal;
    rIdx ← rIdx + rOne
  ]

/-- Writes `mem (rFlag + xs[j]) := rVal` for `0 ≤ j < rLen`. -/
@[expose] def setFlagsCode : Code .standard 7 :=
  ram[
    rOne ← #1;
    rIdx ← #0;
    while rIdx < rLen do [ ⟪setFlagsBody⟫ ]
  ]

/-- `setFlagsCode` is `rand`-free. -/
theorem isRandFree_setFlagsCode : setFlagsCode.IsRandFree := by decide +kernel

/-- Loop invariant for `setFlagsCode`. -/
private structure SetFlagsInv (mem0 : ℕ → ℕ) (flagPtr xsPtr val n : ℕ) (xs : List ℕ)
    (d : Data 7) : Prop where
  rFlag_eq : d.regs rFlag = flagPtr
  rPtr_eq : d.regs rPtr = xsPtr
  rLen_eq : d.regs rLen = xs.length
  rVal_eq : d.regs rVal = val
  rOne_eq : d.regs rOne = 1
  idx_le : d.regs rIdx ≤ xs.length
  mem_flag : ∀ v < n, d.mem (flagPtr + v) =
    if v ∈ xs.take (d.regs rIdx) then val else mem0 (flagPtr + v)
  mem_out : ∀ a, a < flagPtr ∨ flagPtr + n ≤ a → d.mem a = mem0 a

/-- One iteration of `setFlagsBody`. -/
private theorem setFlagsBody_step {mem0 : ℕ → ℕ} {w flagPtr xsPtr val n : ℕ} {xs : List ℕ}
    (hxs : Block.HoldsList xsPtr xs mem0) (hxs_lt : ∀ x ∈ xs, x < n)
    (hdisj : xsPtr + xs.length ≤ flagPtr ∨ flagPtr + n ≤ xsPtr)
    (hfitFlag : Fits w (flagPtr + n)) (hfitXs : Fits w (xsPtr + xs.length))
    {d : Data 7} (hI : SetFlagsInv mem0 flagPtr xsPtr val n xs d)
    (hc : (Cond.lt rIdx rLen).Holds d) :
    ∃ z, ExecWithin w setFlagsBody d z 5 ∧
      SetFlagsInv mem0 flagPtr xsPtr val n xs z ∧
      xs.length - z.regs rIdx < xs.length - d.regs rIdx := by
  have hilt : d.regs rIdx < xs.length := by
    simpa only [Cond.holds_lt, hI.rLen_eq] using hc
  set i := d.regs rIdx with hi
  have hmem_xi : d.mem (xsPtr + i) = xs[i] := by
    rw [hI.mem_out (xsPtr + i) (by rcases hdisj with h1 | h2 <;> omega)]
    exact hxs.get i hilt
  have hxi_lt : xs[i] < n := hxs_lt _ (List.getElem_mem hilt)
  have hf1 : Fits w (xsPtr + i) := hfitXs.of_le (by omega)
  have hf2 : Fits w (flagPtr + xs[i]) := hfitFlag.of_le (by omega)
  have hf3 : Fits w (i + 1) := hfitXs.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold setFlagsBody
  wram_exec [hI.rFlag_eq, hI.rPtr_eq, hI.rLen_eq, hI.rVal_eq, hI.rOne_eq, hi.symm, hmem_xi,
    hf1, hf2, hf3]
  refine ⟨⟨by wram_simp [hI.rFlag_eq], by wram_simp [hI.rPtr_eq], by wram_simp [hI.rLen_eq],
    by wram_simp [hI.rVal_eq], by wram_simp [hI.rOne_eq], by wram_simp; omega, ?_, ?_⟩,
    by wram_simp; omega⟩
  · intro v hv
    by_cases hvx : v = xs[i]
    · subst hvx
      wram_simp [List.take_succ_eq_append_getElem hilt, List.mem_append, List.mem_singleton,
        or_true]
    · wram_simp [show flagPtr + v ≠ flagPtr + xs[i] by omega,
        List.take_succ_eq_append_getElem hilt, List.mem_append, List.mem_singleton, hvx, or_false]
      simpa only [← hi] using hI.mem_flag v hv
  · intro a ha
    wram_simp [show a ≠ flagPtr + xs[i] by rcases ha with h1 | h2 <;> omega]
    exact hI.mem_out a ha

/-- Postcondition of `setFlagsCode`: entries at `flagPtr + x` for `x ∈ xs` are set to `val`,
memory outside `[flagPtr, flagPtr + n)` is unchanged, and input registers are preserved. -/
structure SetFlagsPost (flagPtr xsPtr val n : ℕ) (xs : List ℕ) (mem₀ : ℕ → ℕ)
    (y : Data 7) : Prop where
  /-- Every `v < n` has `y.mem (flagPtr + v)` equal to `val` if `v ∈ xs`, else unchanged. -/
  flag_eq : ∀ v < n, y.mem (flagPtr + v) = if v ∈ xs then val else mem₀ (flagPtr + v)
  /-- Memory outside `[flagPtr, flagPtr + n)` is unchanged. -/
  mem_out : ∀ a, a < flagPtr ∨ flagPtr + n ≤ a → y.mem a = mem₀ a
  /-- Flag array base register `rFlag` is preserved. -/
  regs_rFlag_eq : y.regs rFlag = flagPtr
  /-- Source list pointer register `rPtr` is preserved. -/
  regs_rPtr_eq : y.regs rPtr = xsPtr
  /-- Source list length register `rLen` is preserved. -/
  regs_rLen_eq : y.regs rLen = xs.length
  /-- Value register `rVal` is preserved. -/
  regs_rVal_eq : y.regs rVal = val

/-- Specification of `setFlagsCode`: sets `mem (flagPtr + x) := val` for every `x ∈ xs` in
`7 * xs.length + 4` instructions, preserving memory outside `[flagPtr, flagPtr + n)` and
preserving registers `rFlag`, `rPtr`, `rLen`, `rVal`. -/
theorem setFlagsCode_spec {w flagPtr xsPtr val n : ℕ} {xs : List ℕ} {s : Data 7}
    (hxs : Block.HoldsList xsPtr xs s.mem) (hxs_lt : ∀ x ∈ xs, x < n)
    (hdisj : xsPtr + xs.length ≤ flagPtr ∨ flagPtr + n ≤ xsPtr)
    (hfitFlag : Fits w (flagPtr + n)) (hfitXs : Fits w (xsPtr + xs.length))
    (hfit1 : Fits w 1)
    (hrFlag : s.regs rFlag = flagPtr) (hrPtr : s.regs rPtr = xsPtr)
    (hrLen : s.regs rLen = xs.length) (hrVal : s.regs rVal = val) :
    ∃ y, ExecWithin w setFlagsCode s y (7 * xs.length + 4) ∧
      SetFlagsPost flagPtr xsPtr val n xs s.mem y := by
  have hf0 : Fits w 0 := hfit1.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold setFlagsCode
  wram_exec [hrFlag, hrPtr, hrLen, hrVal, hfit1, hf0]
  refine WP.name fun z hz => ?_
  have hIz : SetFlagsInv s.mem flagPtr xsPtr val n xs z := by
    rw [hz]
    refine ⟨by wram_simp [hrFlag], by wram_simp [hrPtr], by wram_simp [hrLen],
      by wram_simp [hrVal], by wram_simp, by wram_simp; exact Nat.zero_le _, ?_, fun _ _ => rfl⟩
    intro v _
    wram_simp [List.take_zero, List.not_mem_nil]
  obtain ⟨y, hy, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 5)
    (SetFlagsInv s.mem flagPtr xsPtr val n xs) (fun d => xs.length - d.regs rIdx)
    (fun d hI hc => setFlagsBody_step hxs hxs_lt hdisj hfitFlag hfitXs hI hc) hIz
  have hidx_eq : y.regs rIdx = xs.length := by
    have hge : xs.length ≤ y.regs rIdx := by
      simpa only [Cond.holds_lt, hIy.rLen_eq, not_lt] using hnc
    exact Nat.le_antisymm hIy.idx_le hge
  have hzIdx : z.regs rIdx = 0 := by rw [hz]; wram_simp
  refine WP.of_execWithin (hy.mono (by rw [hzIdx]))
    ⟨by omega, ⟨?_, hIy.mem_out, hIy.rFlag_eq, hIy.rPtr_eq, hIy.rLen_eq, hIy.rVal_eq⟩⟩
  intro v hv
  have h := hIy.mem_flag v hv
  rwa [hidx_eq, List.take_length] at h

end SetFlags

/-! ## Routine 2: `eraseFromAliveCode` -/

namespace EraseAliveReg
/-- State header address `st`. -/
abbrev rSt : Fin 12 := ⟨0, by decide⟩
/-- Vertex `v` to remove from `alive`. -/
abbrev rV : Fin 12 := ⟨1, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 12 := ⟨2, by decide⟩
/-- Old `alive.length`. -/
abbrev rLen : Fin 12 := ⟨3, by decide⟩
/-- Base address `aliveBase st`. -/
abbrev rAPtr : Fin 12 := ⟨4, by decide⟩
/-- Base address `isAliveBase st n`. -/
abbrev rIsAPtr : Fin 12 := ⟨5, by decide⟩
/-- Read index `i`. -/
abbrev rRead : Fin 12 := ⟨6, by decide⟩
/-- Write index `w`. -/
abbrev rWrite : Fin 12 := ⟨7, by decide⟩
/-- Current vertex `alive[i]`. -/
abbrev rCur : Fin 12 := ⟨8, by decide⟩
/-- Scratch address register. -/
abbrev rAddr : Fin 12 := ⟨9, by decide⟩
/-- Constant `0`. -/
abbrev rZero : Fin 12 := ⟨10, by decide⟩
/-- Scratch constant register. -/
abbrev rTmp : Fin 12 := ⟨11, by decide⟩
end EraseAliveReg

section EraseAlive
open EraseAliveReg

/-- Loop body of `eraseFromAliveCode`: keeps every element `≠ rV`. -/
@[expose] def eraseFromAliveBody : Code .standard 12 :=
  ram[
    rAddr ← rAPtr + rRead;
    rCur ← *rAddr;
    if rCur = rV then [
      rRead ← rRead + rOne
    ] else [
      rAddr ← rAPtr + rWrite;
      *rAddr ← rCur;
      rWrite ← rWrite + rOne;
      rRead ← rRead + rOne
    ]
  ]

/-- Removes `rV` from `S.alive` (assuming `S.alive.Nodup`), updates `hdrAliveLen`, and clears
`isAlive[rV] := 0`. Preserves `rSt`, `rV`, and every cell outside `{st + hdrAliveLen} ∪
[aliveBase st, aliveBase st + alive.length) ∪ {isAliveBase st n + v}`. -/
@[expose] def eraseFromAliveCode : Code .standard 12 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTmp ← #2;
    rAddr ← rSt + rTmp;
    rLen ← *rAddr;
    rTmp ← #3;
    rAddr ← rSt + rTmp;
    rAPtr ← *rAddr;
    rTmp ← #4;
    rAddr ← rSt + rTmp;
    rIsAPtr ← *rAddr;
    rAddr ← rIsAPtr + rV;
    *rAddr ← rZero;
    rRead ← #0;
    rWrite ← #0;
    while rRead < rLen do [ ⟪eraseFromAliveBody⟫ ];
    rTmp ← #2;
    rAddr ← rSt + rTmp;
    *rAddr ← rWrite
  ]

/-- `eraseFromAliveCode` is `rand`-free. -/
theorem isRandFree_eraseFromAliveCode : eraseFromAliveCode.IsRandFree := by decide +kernel

/-- Loop invariant for `eraseFromAliveCode`. -/
private structure EraseAliveInv (mem0 : ℕ → ℕ) (st n v : ℕ) (alive : List ℕ)
    (d : Data 12) : Prop where
  rSt_eq : d.regs rSt = st
  rV_eq : d.regs rV = v
  rOne_eq : d.regs rOne = 1
  rLen_eq : d.regs rLen = alive.length
  rAPtr_eq : d.regs rAPtr = aliveBase st
  rRead_le : d.regs rRead ≤ alive.length
  rWrite_eq : d.regs rWrite = ((alive.take (d.regs rRead)).filter (· ≠ v)).length
  written : Block.HoldsList (aliveBase st) ((alive.take (d.regs rRead)).filter (· ≠ v)) d.mem
  unread : ∀ j, d.regs rRead ≤ j → (hj : j < alive.length) →
    d.mem (aliveBase st + j) = alive[j]
  mem_out : ∀ a, a < aliveBase st ∨ aliveBase st + alive.length ≤ a → d.mem a = mem0 a

/-- Helper: extending `(alive.take i).filter (· ≠ v)` by one element. -/
private theorem filter_ne_take_succ {alive : List ℕ} {i v : ℕ} (hi : i < alive.length) :
    (alive.take (i + 1)).filter (· ≠ v) =
      if alive[i] = v then (alive.take i).filter (· ≠ v)
      else (alive.take i).filter (· ≠ v) ++ [alive[i]] := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : alive[i] = v
  · simp only [ne_eq, h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
  · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte]

/-- One iteration of `eraseFromAliveBody`. -/
private theorem eraseFromAliveBody_step {mem0 : ℕ → ℕ} {w st n v : ℕ} {alive : List ℕ}
    (halive_lt : ∀ x ∈ alive, x < n) (halive_len : alive.length ≤ n)
    (hfit : Fits w (stateEnd st n 0))
    {d : Data 12} (hI : EraseAliveInv mem0 st n v alive d)
    (hc : (Cond.lt rRead rLen).Holds d) :
    ∃ z, ExecWithin w eraseFromAliveBody d z 8 ∧
      EraseAliveInv mem0 st n v alive z ∧
      alive.length - z.regs rRead < alive.length - d.regs rRead := by
  have hilt : d.regs rRead < alive.length := by
    simpa only [Cond.holds_lt, hI.rLen_eq] using hc
  set i := d.regs rRead with hi
  have hw_le : d.regs rWrite ≤ i := by
    rw [hI.rWrite_eq, ← hi]
    exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  have hcur : d.mem (aliveBase st + i) = alive[i] := hI.unread i (le_refl _) hilt
  have hx_lt : alive[i] < n := halive_lt _ (List.getElem_mem hilt)
  have hfR : Fits w (aliveBase st + i) := hfit.of_le (by dsimp only [aliveBase, stateEnd]; omega)
  have hfW : Fits w (aliveBase st + d.regs rWrite) :=
    hfit.of_le (by dsimp only [aliveBase, stateEnd]; omega)
  have hfR1 : Fits w (i + 1) := hfit.of_le (by dsimp only [stateEnd]; omega)
  have hfW1 : Fits w (d.regs rWrite + 1) := hfit.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold eraseFromAliveBody
  wram_exec [hI.rSt_eq, hI.rV_eq, hI.rOne_eq, hI.rLen_eq, hI.rAPtr_eq, hi.symm, hcur,
    hfR, hfW, hfR1, hfW1]
  · have hfilt : (alive.take (i + 1)).filter (· ≠ v) = (alive.take i).filter (· ≠ v) := by
      rw [filter_ne_take_succ hilt, ite_eq_left (by omega)]
    refine ⟨⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rV_eq], by wram_simp [hI.rOne_eq],
      by wram_simp [hI.rLen_eq], by wram_simp [hI.rAPtr_eq], by wram_simp; omega,
      by wram_simp [hfilt, hI.rWrite_eq, ← hi],
      by wram_simp [hfilt]; simpa only [← hi] using hI.written,
      fun j hj hjlt => hI.unread j (by wram_simp at hj; omega) hjlt, hI.mem_out⟩,
      by wram_simp; omega⟩
  · have hfilt : (alive.take (i + 1)).filter (· ≠ v) =
        (alive.take i).filter (· ≠ v) ++ [alive[i]] := by
      rw [filter_ne_take_succ hilt, ite_eq_right (by omega)]
    refine ⟨⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rV_eq], by wram_simp [hI.rOne_eq],
      by wram_simp [hI.rLen_eq], by wram_simp [hI.rAPtr_eq], by wram_simp; omega,
      by wram_simp [hfilt, List.length_append, List.length_singleton, hI.rWrite_eq, ← hi],
      by wram_simp [hfilt, hi ▸ hI.rWrite_eq]; exact (hi ▸ hI.written).append_one alive[i],
      fun j hj hjlt => by
        wram_simp at hj
        wram_simp [show aliveBase st + j ≠ aliveBase st + d.regs rWrite by omega]
        exact hI.unread j (by omega) hjlt,
      fun a ha => by
        wram_simp [show a ≠ aliveBase st + d.regs rWrite by rcases ha with h1 | h2 <;> omega]
        exact hI.mem_out a ha⟩, by wram_simp; omega⟩

/-- Helper: post-loop memory and `isAlive` postcondition of `eraseFromAliveCode`. -/
private theorem eraseFromAlive_post {mem0 memZ memU : ℕ → ℕ} {st ℓ capE fr v : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hzMem : memZ = Function.update mem0 (isAliveBase st S.adj.length + v) 0)
    (hwr : Block.HoldsList (aliveBase st) (S.alive.erase v) memU)
    (hmout : ∀ a, a < aliveBase st ∨ aliveBase st + S.alive.length ≤ a → memU a = memZ a) :
    let m' := Function.update memU (st + 2) (S.alive.erase v).length
    m' (st + hdrAliveLen) = (S.alive.erase v).length ∧
      Block.HoldsList (aliveBase st) (S.alive.erase v) m' ∧
      (∀ u < S.adj.length, m' (isAliveBase st S.adj.length + u) =
        if u ∈ S.alive.erase v then 1 else 0) ∧
      (∀ a, a ≠ st + hdrAliveLen → ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
        a ≠ isAliveBase st S.adj.length + v → m' a = mem0 a) := by
  have hAlLen := hwf.alive_length_le
  have herase : S.alive.erase v = S.alive.filter (· ≠ v) :=
    erase_eq_filter_ne_of_nodup hwf.alive_nodup v
  refine ⟨by dsimp only [hdrAliveLen]; exact Function.update_self _ _ _,
    hwr.frame fun a ha1 _ =>
      Function.update_of_ne (by dsimp only [aliveBase] at ha1; omega) _ _, ?_, ?_⟩
  · intro x hx
    rw [Function.update_of_ne (by dsimp only [isAliveBase]; omega),
      hmout _ (Or.inr (by dsimp only [aliveBase, isAliveBase]; omega)), hzMem]
    by_cases hxv : x = v
    · subst hxv; rw [Function.update_self, ite_eq_right]
      rw [herase]; intro hm; exact (of_decide_eq_true (List.mem_filter.mp hm).right) rfl
    · rw [Function.update_of_ne (by omega), hS.is_alive x hx]
      have hiff : x ∈ S.alive.erase v ↔ x ∈ S.alive := by
        rw [herase, List.mem_filter]
        simp only [ne_eq, hxv, not_false_eq_true, decide_true, and_true]
      simp only [hiff]
  · intro a ha1 ha2 ha3
    rw [Function.update_of_ne (by dsimp only [hdrAliveLen] at ha1; omega), hmout a (by omega),
      hzMem, Function.update_of_ne ha3]

/-- Postcondition of `eraseFromAliveCode`: `v` is erased from `S.alive`, `hdrAliveLen` and
`isAlive` are updated, all other memory is unchanged, and `rSt`/`rV` are preserved. -/
structure EraseFromAlivePost (st v : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 12) : Prop where
  /-- The header alive-length field equals `(S.alive.erase v).length`. -/
  hdr_alive_len_eq : y.mem (st + hdrAliveLen) = (S.alive.erase v).length
  /-- The alive array holds `S.alive.erase v`. -/
  holds_alive : Block.HoldsList (aliveBase st) (S.alive.erase v) y.mem
  /-- The `isAlive` bitmap reflects membership in `S.alive.erase v`. -/
  is_alive_eq : ∀ u < S.adj.length, y.mem (isAliveBase st S.adj.length + u) =
    if u ∈ S.alive.erase v then 1 else 0
  /-- Memory outside `{st + hdrAliveLen}`, the old alive array, and `isAlive[v]` is unchanged. -/
  mem_out : ∀ a, a ≠ st + hdrAliveLen → ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
    a ≠ isAliveBase st S.adj.length + v → y.mem a = mem₀ a
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Erased vertex register `rV` is preserved. -/
  regs_rV_eq : y.regs rV = v

/-- Specification of `eraseFromAliveCode`: removes `v` from `S.alive`, updates `hdrAliveLen` and
`isAlive[v]`, preserving everything outside `{st + hdrAliveLen}`, `[aliveBase st, aliveBase st +
alive.length)`, and `{isAliveBase st n + v}`, in `10 * S.alive.length + 20` instructions. -/
theorem eraseFromAliveCode_spec {w st ℓ capE fr v : ℕ} {S : Algorithm.GLWState} {s : Data 12}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S) (hv : v < S.adj.length)
    (hfit : Fits w fr) (hrSt : s.regs rSt = st) (hrV : s.regs rV = v) :
    ∃ y, ExecWithin w eraseFromAliveCode s y (10 * S.alive.length + 20) ∧
      EraseFromAlivePost st v S s.mem y := by
  have hfitSt : Fits w (stateEnd st S.adj.length 0) :=
    hfit.of_le (le_trans (by dsimp only [stateEnd]; omega) hS.state_end_le)
  have hAlLen := hwf.alive_length_le
  have hfa2 : Fits w (st + 2) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa3 : Fits w (st + 3) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa4 : Fits w (st + 4) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfIsV : Fits w (isAliveBase st S.adj.length + v) :=
    hfitSt.of_le (by dsimp only [isAliveBase, stateEnd]; omega)
  have hf4 : Fits w 4 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold eraseFromAliveCode
  wram_exec [hrSt, hrV, hS.header.alive_len_eq, hS.header.alive_ptr_eq, hS.header.is_alive_ptr_eq,
    hfa2, hfa3,
    hfa4, hfIsV, hf4]
  refine WP.name fun z hz => ?_
  have hzMem : z.mem = Function.update s.mem (isAliveBase st S.adj.length + v) 0 := by
    rw [hz]; simp only [Data.set_mem, Data.write_mem]
  have hIz : EraseAliveInv z.mem st S.adj.length v S.alive z := by
    refine ⟨by rw [hz]; wram_simp [hrSt], by rw [hz]; wram_simp [hrV], by rw [hz]; wram_simp,
      by rw [hz]; wram_simp, by rw [hz]; wram_simp, by rw [hz]; wram_simp; exact Nat.zero_le _,
      by rw [hz]; wram_simp [List.take_zero, List.filter_nil, List.length_nil],
      by rw [hz]; wram_simp [List.take_zero]; exact Block.holdsList_nil _ _, fun j _ hjlt => by
        rw [hzMem, Function.update_of_ne (by dsimp only [aliveBase, isAliveBase]; omega)]
        exact hS.alive.get j hjlt, fun _ _ => rfl⟩
  obtain ⟨u, huExec, hIu, hnc⟩ := ExecWithin.loop_invariant (T := 8)
    (EraseAliveInv z.mem st S.adj.length v S.alive) (fun d => S.alive.length - d.regs rRead)
    (fun d hI hc => eraseFromAliveBody_step hwf.alive_lt hAlLen hfitSt hI hc) hIz
  have hread_eq : u.regs rRead = S.alive.length := Nat.le_antisymm hIu.rRead_le
    (by simpa only [Cond.holds_lt, hIu.rLen_eq, not_lt] using hnc)
  have herase := erase_eq_filter_ne_of_nodup hwf.alive_nodup v
  have huWrite : u.regs rWrite = (S.alive.erase v).length := by
    rw [hIu.rWrite_eq, hread_eq, List.take_length, herase]
  refine WP.of_execWithin (huExec.mono (by rw [show z.regs rRead = 0 by rw [hz]; wram_simp])) ?_
  wram_exec [hIu.rSt_eq, hIu.rV_eq, hfa2, hf4]
  have hwr : Block.HoldsList (aliveBase st) (S.alive.erase v) u.mem := by
    have h := hIu.written; rwa [hread_eq, List.take_length, ← herase] at h
  obtain ⟨h1, h2, h3, h4⟩ := eraseFromAlive_post hwf hS hzMem hwr hIu.mem_out
  exact ⟨by simpa only [Data.set_mem, Data.write_mem, huWrite] using h1,
    by simpa only [Data.set_mem, Data.write_mem, huWrite] using h2,
    fun x hx => by simpa only [Data.set_mem, Data.write_mem, huWrite] using h3 x hx,
    fun a ha1 ha2 ha3 => by
      simpa only [Data.set_mem, Data.write_mem, huWrite] using h4 a ha1 ha2 ha3,
    by wram_simp [hIu.rSt_eq], by wram_simp [hIu.rV_eq]⟩

end EraseAlive

end Papers.arxiv_2608_30945.RAM.Ops

end
