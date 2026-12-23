/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_30945.Algorithm.MaxFlow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Papers.arxiv_2608_30945.PolyTime.Combinators
import Papers.arxiv_2608_30945.PolyTime.MaxFlowInvariants

/-!
# Polynomial-time certificates for `MaxFlow`

This file proves `Turing.MultiTapeTM.ComputableInPolyTime` for all functions of
`Papers.arxiv_2608_30945.Algorithm.MaxFlow`: `entry`, `modifyEntry`, `matrixOfArcs`,
`Search.start`, `Search.next`, `search`, `Search.pathTo`, `bottleneck`, `augment`, `augmentStep`,
`maxFlowResidual`, `flowOn`, and `maxFlowValue`.

Matrices are encoded with `encList (encList encNat)` and numbers with `encNat`, except for the
explicit dimension parameter `N` of `matrixOfArcs` and `Search.pathTo`, which is encoded in unary
(`encUnary`). Loop invariants from `PolyTime.MaxFlowInvariants` bound all intermediate states by a
polynomial in the input length.
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open MaxFlow Turing.MultiTapeTM ComputableInPolyTime Cslib

/-- Binary encoding of `MaxFlow.Search` as the tuple of `reached`, `parent`, and `layer`. -/
enc_structure encSearch : Search where
  reached : (encList encBool),
  parent : (encList encNat),
  layer : (encList encNat)

/-- Cubic polynomial upper bound for the matrix encoding-length formula. -/
theorem matrix_bound_le_cube (a b L : ℕ) :
    L * (2 * (L * (a * L + b)) + 1) ≤ (2 * a + 2 * b + 1) * (L + 1) ^ 3 := by
  have h1 : a * L + b ≤ (a + b) * (L + 1) := by nlinarith
  have h2 : L * (a * L + b) ≤ (a + b) * (L + 1) ^ 2 := by
    calc L * (a * L + b) ≤ (L + 1) * ((a + b) * (L + 1)) :=
          Nat.mul_le_mul (Nat.le_succ L) h1
      _ = (a + b) * (L + 1) ^ 2 := by ring
  have h3 : 2 * (L * (a * L + b)) + 1 ≤ (2 * a + 2 * b + 1) * (L + 1) ^ 2 := by
    have hsq : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
    calc 2 * (L * (a * L + b)) + 1
        ≤ 2 * ((a + b) * (L + 1) ^ 2) + 1 * (L + 1) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 h2) (by omega)
      _ = (2 * a + 2 * b + 1) * (L + 1) ^ 2 := by ring
  calc L * (2 * (L * (a * L + b)) + 1)
      ≤ (L + 1) * ((2 * a + 2 * b + 1) * (L + 1) ^ 2) :=
        Nat.mul_le_mul (Nat.le_succ L) h3
    _ = (2 * a + 2 * b + 1) * (L + 1) ^ 3 := by ring

/-- Monotonicity of the matrix encoding-length bound. -/
theorem matrix_bound_mono {a b L1 L2 : ℕ} (h : L1 ≤ L2) :
    L1 * (2 * (L1 * (a * L1 + b)) + 1) ≤ L2 * (2 * (L2 * (a * L2 + b)) + 1) := by
  have h1 : a * L1 + b ≤ a * L2 + b := Nat.add_le_add_right (Nat.mul_le_mul_left a h) b
  have h2 : L1 * (a * L1 + b) ≤ L2 * (a * L2 + b) := Nat.mul_le_mul h h1
  have h3 : 2 * (L1 * (a * L1 + b)) + 1 ≤ 2 * (L2 * (a * L2 + b)) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 1
  exact Nat.mul_le_mul h h3

private theorem matrix_outer_mono {C L1 L2 : ℕ} (h : L1 ≤ L2) :
    L1 * (2 * (L1 * C) + 1) ≤ L2 * (2 * (L2 * C) + 1) := by
  have h1 : L1 * C ≤ L2 * C := Nat.mul_le_mul_right C h
  have h2 : 2 * (L1 * C) + 1 ≤ 2 * (L2 * C) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1
  exact Nat.mul_le_mul h h2

/-! ### `entry`, `modifyEntry`, and `matrixOfArcs` -/

/-- `MaxFlow.entry` runs in polynomial time with binary matrix and indices. -/
theorem computableInPolyTime_entry :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => entry p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encNat) encNat) encNat := by
  unfold entry
  have hrow : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1.getD p.1.2 [])
      (encPair (encPair (encList (encList encNat)) encNat) encNat) (encList encNat) :=
    listGetD_binary (encA := encList encNat) (encL := encList (encList encNat)) []
      (by fun_prop) (by fun_prop)
  exact listGetD_binary (encA := encNat) (encL := encList encNat) 0 hrow (by fun_prop)

/-- Composition helper for `MaxFlow.entry` with arbitrary input encoding. -/
theorem entry_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → List (List ℕ)} {u v : γ → ℕ}
    (ha : ComputableInPolyTime a encIn (encList (encList encNat)))
    (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => entry (a x) (u x) (v x)) encIn encNat :=
  computableInPolyTime_entry.comp ((ha.prod hu).prod hv)

/-- `MaxFlow.modifyEntry` preserves polynomial-time computability for any input-capturing update. -/
theorem computableInPolyTime_modifyEntry {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → List (List ℕ)} {u v : γ → ℕ} {f : γ → ℕ → ℕ}
    (ha : ComputableInPolyTime a encIn (encList (encList encNat)))
    (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat)
    (hf : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encNat) encNat) :
    ComputableInPolyTime (fun x => modifyEntry (a x) (u x) (v x) (f x))
      encIn (encList (encList encNat)) := by
  unfold modifyEntry
  refine listModify_binary ha hu ?_
  exact listModify_binary (snd _ _) (hv.comp (fst _ _))
    (hf.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))

private theorem size_sum_le_add_max (l : List ℕ) {B : ℕ}
    (hB : ∀ x ∈ l, (encNat x).length ≤ B) :
    (encNat l.sum).length ≤ l.length + B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : (encNat a).length ≤ B := hB a List.mem_cons_self
    have ht : (encNat t.sum).length ≤ t.length + B :=
      ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    have hsum := length_encNat_add_le_max a t.sum
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem encList_arc_cap_le (arcs : List (ℕ × ℕ × ℕ)) {arc : ℕ × ℕ × ℕ} (h : arc ∈ arcs) :
    (encNat arc.2.2).length ≤
      (encList (encPair encNat (encPair encNat encNat)) arcs).length := by
  have h1 := length_le_encPair_right encNat encNat arc.2
  have h2 := length_le_encPair_right encNat (encPair encNat encNat) arc
  have h3 := SizedListEncoding.length_elem_le
    (encA := encPair encNat (encPair encNat encNat))
    (encL := encList (encPair encNat (encPair encNat encNat))) arcs arc h
  exact (h1.trans h2).trans h3

private theorem matrixOfArcs_prefix_length_le (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (i : ℕ) :
    let encA := encPair encNat (encPair encNat encNat)
    let L := (encPair encUnary (encList encA) (N, arcs)).length
    (encList (encList encNat)
      ((arcs.take i).foldl matrixOfArcsStep (List.replicate N (List.replicate N 0)))).length ≤
      L * (2 * (L * (4 * L + 1)) + 1) := by
  intro encA L
  set m := (arcs.take i).foldl matrixOfArcsStep (List.replicate N (List.replicate N 0))
  have hN : N ≤ L := by
    have h := length_le_encPair_left encUnary (encList encA) (N, arcs)
    simpa only [encUnary_apply, List.length_replicate] using h
  have harcs : (encList encA arcs).length ≤ L :=
    length_le_encPair_right encUnary (encList encA) (N, arcs)
  have hshape := matrixOfArcs_fold_shape N (arcs.take i)
  have hlen : m.length = N := by
    simpa only [List.length_map, List.length_replicate] using congrArg List.length hshape
  have hC : ∀ row ∈ m, row.length ≤ L := by
    intro row hrow
    have hmem : row.length ∈ List.replicate N N := hshape ▸ List.mem_map_of_mem hrow
    exact (List.mem_replicate.mp hmem).2 ▸ hN
  have hB : ∀ row ∈ m, ∀ x ∈ row, (encNat x).length ≤ 2 * L := by
    intro row hrow x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hx
    have he : m[u][v] = entry m u v := (entry_eq_getElem m hu hv).symm
    have hle : m[u][v] ≤ ((arcs.take i).map fun arc => arc.2.2).sum :=
      he ▸ matrixOfArcs_fold_entry_le N (arcs.take i) u v
    have hsize : (encNat ((arcs.take i).map fun arc => arc.2.2).sum).length ≤
        ((arcs.take i).map fun arc => arc.2.2).length + L := by
      refine size_sum_le_add_max _ fun c hc => ?_
      obtain ⟨arc, harc, rfl⟩ := List.mem_map.mp hc
      exact (encList_arc_cap_le arcs (List.mem_of_mem_take harc)).trans harcs
    have htlen : ((arcs.take i).map fun arc => arc.2.2).length ≤ L := by
      have h1 : (arcs.take i).length ≤ arcs.length := List.length_take_le' i arcs
      have h2 : arcs.length ≤ (encList encA arcs).length :=
        SizedListEncoding.length_le (encA := encA) (encL := encList encA) arcs
      simp only [List.length_map]
      omega
    exact (length_encNat_mono hle).trans (hsize.trans (by omega))
  have hm := length_encMatrix_le m (hlen ▸ hN) hC hB
  have h4 : 2 * (2 * L) + 1 = 4 * L + 1 := by omega
  rwa [h4] at hm

/-- `MaxFlow.matrixOfArcs` runs in polynomial time with unary dimension `N` and binary arcs. -/
theorem computableInPolyTime_matrixOfArcs :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ × ℕ) => matrixOfArcs p.1 p.2)
      (encPair encUnary (encList (encPair encNat (encPair encNat encNat))))
      (encList (encList encNat)) := by
  let encA := encPair encNat (encPair encNat encNat)
  let encIn := encPair encUnary (encList encA)
  have hinit : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ × ℕ) =>
      List.replicate p.1 (List.replicate p.1 0)) encIn (encList (encList encNat)) :=
    ComputableInPolyTime.replicate (by fun_prop)
      (ComputableInPolyTime.replicate (by fun_prop) (const 0))
  have hstep : ComputableInPolyTime
      (fun q : List (List ℕ) × (ℕ × ℕ × ℕ) => matrixOfArcsStep q.1 q.2)
      (encPair (encList (encList encNat)) encA) (encList (encList encNat)) :=
    computableInPolyTime_modifyEntry (by fun_prop) (by fun_prop) (by fun_prop)
      (binary_add' (by fun_prop) (by fun_prop))
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => (encIn p).length * (2 * ((encIn p).length * (4 * (encIn p).length + 1)) + 1)) :=
    PolyBounded.of_forall_le 11 3 fun p => matrix_bound_le_cube 4 1 (encIn p).length
  exact ComputableInPolyTime.foldl' (encA := encA) (encB := encList (encList encNat))
    (encL := encList encA) (snd _ _) hinit hstep hB fun p i _ =>
      matrixOfArcs_prefix_length_le p.1 p.2 i

/-! ### `Search.start`, `Search.next`, `search`, and `Search.pathTo` -/

/-- `Search.start` runs in polynomial time with unary dimension `N` and binary source `s`. -/
theorem computableInPolyTime_Search_start :
    ComputableInPolyTime (fun p : ℕ × ℕ => Search.start p.1 p.2)
      (encPair encUnary encNat) encSearch := by
  unfold Search.start
  have hreached : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map (· == p.2))
      (encPair encUnary encNat) (encList encBool) :=
    mapWithInput (range.comp (fst _ _))
      (binary_beq' (unary_to_binary.comp (snd _ _)) ((snd _ _).comp (fst _ _)))
  have hparent : ComputableInPolyTime
      (fun p : ℕ × ℕ => List.replicate p.1 p.2)
      (encPair encUnary encNat) (encList encNat) :=
    ComputableInPolyTime.replicate (by fun_prop) (by fun_prop)
  have hlayer : ComputableInPolyTime (fun p : ℕ × ℕ => [p.2])
      (encPair encUnary encNat) (encList encNat) :=
    (cons encNat).comp ((snd _ _).prod (const []))
  exact encSearch_mk_polyTime hreached hparent hlayer

private theorem length_encSearch_le (S : Search) {R P L B : ℕ}
    (hR : S.reached.length ≤ R)
    (hP : S.parent.length ≤ P)
    (hL : S.layer.length ≤ L)
    (hPB : ∀ x ∈ S.parent, (encNat x).length ≤ B)
    (hLB : ∀ x ∈ S.layer, (encNat x).length ≤ B) :
    (encSearch S).length ≤
      2 * (3 * R) + 1 + 2 * (P * (2 * B + 1)) + 1 + 2 * (L * (2 * B + 1)) + 2 := by
  have hr : (encList encBool S.reached).length ≤ 3 * R := by
    have h := length_encList_le encBool S.reached (b := 1) fun b _ => by
      simp only [encBool_apply, List.length_singleton, le_refl]
    have h1 := h.trans (Nat.mul_le_mul_right 3 hR)
    omega
  have hp : (encList encNat S.parent).length ≤ P * (2 * B + 1) :=
    (length_encList_le encNat S.parent hPB).trans (Nat.mul_le_mul_right _ hP)
  have hl : (encList encNat S.layer).length ≤ L * (2 * B + 1) :=
    (length_encList_le encNat S.layer hLB).trans (Nat.mul_le_mul_right _ hL)
  rw [encSearch_apply]
  simp only [encSearchFields, encPair_apply, List.length_append, length_frame]
  omega

private structure SearchInnerBounds (acc0 : Search) (u : ℕ) (l : List ℕ) (acc : Search) : Prop where
  reached_len : acc.reached.length = acc0.reached.length
  parent_len : acc.parent.length = acc0.parent.length
  layer_len : acc.layer.length ≤ acc0.layer.length + l.length
  parent_mem : ∀ x ∈ acc.parent, x ∈ acc0.parent ∨ x = u
  layer_mem : ∀ x ∈ acc.layer, x ∈ acc0.layer ∨ x ∈ l

private theorem foldl_searchInnerStep_bounds (res : List (List ℕ)) (u : ℕ) :
    ∀ (l : List ℕ) (acc : Search), SearchInnerBounds acc u l (l.foldl (searchInnerStep res u) acc)
  | [], acc => ⟨rfl, rfl, by simp, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | w :: t, acc => by
    have hstep : SearchInnerBounds acc u [w] (searchInnerStep res u acc w) := by
      unfold searchInnerStep
      split_ifs
      · refine ⟨by simp, by simp, by simp, fun x hx => ?_, fun x hx => ?_⟩
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          rw [List.getElem_set]
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl (List.getElem_mem (by simp only [List.length_set] at hi; exact hi))
        · simpa only [List.mem_append, List.mem_singleton] using hx
      · exact ⟨rfl, rfl, by simp, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    have hih := foldl_searchInnerStep_bounds res u t (searchInnerStep res u acc w)
    refine ⟨hih.reached_len.trans hstep.reached_len, hih.parent_len.trans hstep.parent_len, ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := hih.layer_len; have h2 := hstep.layer_len
      simp only [List.foldl_cons, List.length_cons, List.length_nil] at h2 ⊢
      omega
    · rcases hih.parent_mem x hx with h1 | rfl
      · exact hstep.parent_mem x h1
      · exact Or.inr rfl
    · rcases hih.layer_mem x hx with h1 | h2
      · rcases hstep.layer_mem x h1 with h3 | h4
        · exact Or.inl h3
        · simp only [List.mem_singleton] at h4
          exact Or.inr (h4 ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem length_encSearch_of_inv {res : List (List ℕ)} {S acc : Search}
    (hinv : SearchNextInv res S acc) :
    let L := (encPair (encList (encList encNat)) encSearch (res, S)).length
    (encSearch acc).length ≤ 10 * L * (2 * L + 1) + 4 := by
  intro L
  have hresL : res.length ≤ L :=
    (SizedListEncoding.length_le (encA := encList encNat)
      (encL := encList (encList encNat)) res).trans
      (length_le_encPair_left (encList (encList encNat)) encSearch (res, S))
  have hSL : (encSearch S).length ≤ L :=
    length_le_encPair_right (encList (encList encNat)) encSearch (res, S)
  have hR : acc.reached.length ≤ L :=
    hinv.reached_len ▸ (SizedListEncoding.length_le (encA := encBool)
      (encL := encList encBool) S.reached).trans ((encSearch_reached_length_le S).trans hSL)
  have hP : acc.parent.length ≤ L :=
    hinv.parent_len ▸ (SizedListEncoding.length_le (encA := encNat)
      (encL := encList encNat) S.parent).trans ((encSearch_parent_length_le S).trans hSL)
  have hL : acc.layer.length ≤ L := by
    have h1 : S.reached.count false ≤ S.reached.length := List.count_le_length
    have h2 : acc.layer.length ≤ S.reached.length := by
      have := hinv.layer_count; omega
    exact h2.trans (hinv.reached_len ▸ hR)
  have hPB : ∀ x ∈ acc.parent, (encNat x).length ≤ L := by
    intro x hx
    rcases hinv.parent_mem x hx with h1 | h2
    · exact (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) S.parent x h1).trans ((encSearch_parent_length_le S).trans hSL)
    · exact (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) S.layer x h2).trans ((encSearch_layer_length_le S).trans hSL)
  have hLB : ∀ x ∈ acc.layer, (encNat x).length ≤ L := by
    intro x hx
    have hlt := hinv.layer_lt x hx
    exact (length_encNat_le_self x).trans (Nat.le_of_lt (lt_of_lt_of_le hlt hresL))
  have hbound := length_encSearch_le acc hR hP hL hPB hLB
  nlinarith

private theorem computableInPolyTime_searchInnerStep :
    ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × Search) × ℕ => searchInnerStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList (encList encNat)) encNat) encSearch) encUnary)
      encSearch := by
  let Q := encPair (encPair (encPair (encList (encList encNat)) encNat) encSearch) encUnary
  unfold searchInnerStep
  have hres : ComputableInPolyTime (fun q : ((List (List ℕ) × ℕ) × Search) × ℕ => q.1.1.1)
      Q (encList (encList encNat)) := by fun_prop
  have hu : ComputableInPolyTime (fun q : ((List (List ℕ) × ℕ) × Search) × ℕ => q.1.1.2)
      Q encNat := by fun_prop
  have hacc : ComputableInPolyTime (fun q : ((List (List ℕ) × ℕ) × Search) × ℕ => q.1.2)
      Q encSearch := by fun_prop
  have hw : ComputableInPolyTime (fun q : ((List (List ℕ) × ℕ) × Search) × ℕ => q.2)
      Q encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × Search) × ℕ =>
        !(q.1.2.reached.getD q.2 true) && decide (0 < entry q.1.1.1 q.1.1.2 q.2))
      Q encBool :=
    bool_and' (bool_not.comp (listGetDWithInput (encSearch_reached_polyTime hacc) hw true))
      (binary_lt' (const 0) (entry_polyTime hres hu (unary_to_binary.comp hw)))
  have hthen : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × Search) × ℕ =>
        Search.mk (q.1.2.reached.set q.2 true) (q.1.2.parent.set q.2 q.1.1.2)
          (q.1.2.layer ++ [q.2]))
      Q encSearch :=
    encSearch_mk_polyTime
      (listSet_unary (encSearch_reached_polyTime hacc) hw (const true))
      (listSet_unary (encSearch_parent_polyTime hacc) hw hu)
      ((listAppend encNat).comp ((encSearch_layer_polyTime hacc).prod
        ((cons encNat).comp ((unary_to_binary.comp hw).prod (const [])))))
  exact ite hcond hthen hacc

private theorem searchOuterStep_prefix_length_le (res : List (List ℕ)) (S : Search) (u i : ℕ) :
    let encIn := encPair (encPair (encList (encList encNat)) encSearch) encNat
    let L := (encIn ((res, S), u)).length
    (encSearch (((List.range res.length).take i).foldl (searchInnerStep res u) S)).length ≤
      16 * L * (2 * L + 1) + 4 := by
  intro encIn L
  have hresL : res.length ≤ L :=
    (SizedListEncoding.length_le (encA := encList encNat)
      (encL := encList (encList encNat)) res).trans
      ((length_le_encPair_left _ _ (res, S)).trans (length_le_encPair_left _ _ ((res, S), u)))
  have hSL : (encSearch S).length ≤ L :=
    (length_le_encPair_right _ _ (res, S)).trans (length_le_encPair_left _ _ ((res, S), u))
  have huL : (encNat u).length ≤ L := length_le_encPair_right _ _ ((res, S), u)
  have hb := foldl_searchInnerStep_bounds res u ((List.range res.length).take i) S
  have hR : (((List.range res.length).take i).foldl (searchInnerStep res u) S).reached.length ≤ L :=
    hb.reached_len ▸ (SizedListEncoding.length_le (encA := encBool)
      (encL := encList encBool) S.reached).trans ((encSearch_reached_length_le S).trans hSL)
  have hP : (((List.range res.length).take i).foldl (searchInnerStep res u) S).parent.length ≤ L :=
    hb.parent_len ▸ (SizedListEncoding.length_le (encA := encNat)
      (encL := encList encNat) S.parent).trans ((encSearch_parent_length_le S).trans hSL)
  have hL : (((List.range res.length).take i).foldl (searchInnerStep res u) S).layer.length ≤
      2 * L := by
    have h1 := hb.layer_len
    have h2 : S.layer.length ≤ L :=
      (SizedListEncoding.length_le (encA := encNat)
        (encL := encList encNat) S.layer).trans ((encSearch_layer_length_le S).trans hSL)
    have h3 : ((List.range res.length).take i).length ≤ L := by
      have hlen := List.length_take_le' i (List.range res.length)
      simp only [List.length_range] at hlen
      omega
    omega
  have hPB : ∀ x ∈ (((List.range res.length).take i).foldl (searchInnerStep res u) S).parent,
      (encNat x).length ≤ L := by
    intro x hx
    rcases hb.parent_mem x hx with h1 | rfl
    · exact (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) S.parent x h1).trans ((encSearch_parent_length_le S).trans hSL)
    · exact huL
  have hLB : ∀ x ∈ (((List.range res.length).take i).foldl (searchInnerStep res u) S).layer,
      (encNat x).length ≤ L := by
    intro x hx
    rcases hb.layer_mem x hx with h1 | h2
    · exact (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) S.layer x h1).trans ((encSearch_layer_length_le S).trans hSL)
    · have hlt : x < res.length := List.mem_range.mp (List.mem_of_mem_take h2)
      exact (length_encNat_le_self x).trans (Nat.le_of_lt (lt_of_lt_of_le hlt hresL))
  have hbound := length_encSearch_le _ hR hP hL hPB hLB
  nlinarith

private theorem computableInPolyTime_searchOuterStep :
    ComputableInPolyTime
      (fun q : (List (List ℕ) × Search) × ℕ => searchOuterStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encList encNat)) encSearch) encNat) encSearch := by
  let encIn := encPair (encPair (encList (encList encNat)) encSearch) encNat
  have hB : PolyBounded (fun q => (encIn q).length)
      (fun q => 16 * (encIn q).length * (2 * (encIn q).length + 1) + 4) := by
    refine PolyBounded.of_forall_le 36 2 fun q => ?_
    set L := (encIn q).length
    have : 16 * L * (2 * L + 1) + 4 ≤ 36 * (L + 1) ^ 2 := by nlinarith
    exact this
  unfold searchOuterStep
  refine foldlWith_pair (encA := encUnary) (encB := encSearch) (encL := encList encUnary)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    computableInPolyTime_searchInnerStep hB fun q i _ => ?_
  rcases q with ⟨⟨res, S⟩, u⟩
  exact searchOuterStep_prefix_length_le res S u i

/-- `Search.next` runs in polynomial time. -/
theorem computableInPolyTime_Search_next :
    ComputableInPolyTime (fun p : List (List ℕ) × Search => Search.next p.1 p.2)
      (encPair (encList (encList encNat)) encSearch) encSearch := by
  let encIn := encPair (encList (encList encNat)) encSearch
  have hinit : ComputableInPolyTime
      (fun p : List (List ℕ) × Search => { p.2 with layer := [] }) encIn encSearch :=
    encSearch_mk_polyTime (encSearch_reached_polyTime (snd _ _))
      (encSearch_parent_polyTime (snd _ _)) (const [])
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => 10 * (encIn p).length * (2 * (encIn p).length + 1) + 4) := by
    refine PolyBounded.of_forall_le 24 2 fun p => ?_
    set L := (encIn p).length
    have : 10 * L * (2 * L + 1) + 4 ≤ 24 * (L + 1) ^ 2 := by nlinarith
    exact this
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encB := encSearch)
    (encL := encList encNat) (encP := encList (encList encNat))
    (fst _ _) (encSearch_layer_polyTime (snd _ _)) hinit computableInPolyTime_searchOuterStep
    hB fun p i _ => ?_
  exact length_encSearch_of_inv (searchOuter_prefix_inv p.1 p.2 (p.2.layer.take i)
    fun u hu => List.mem_of_mem_take hu)

private structure SearchIterInv (res : List (List ℕ)) (s : ℕ) (S : Search) : Prop where
  reached_len : S.reached.length = res.length
  parent_len : S.parent.length = res.length
  layer_len : S.layer.length ≤ res.length + 1
  parent_mem : ∀ x ∈ S.parent, x = s ∨ x < res.length
  layer_mem : ∀ x ∈ S.layer, x = s ∨ x < res.length

private theorem searchIterInv_start (res : List (List ℕ)) (s : ℕ) :
    SearchIterInv res s (Search.start res.length s) := by
  refine ⟨by simp [Search.start], by simp [Search.start], by simp [Search.start], ?_, ?_⟩
  · intro x hx
    simp only [Search.start, List.mem_replicate] at hx
    exact Or.inl hx.right
  · intro x hx
    simp only [Search.start, List.mem_singleton] at hx
    exact Or.inl hx

private theorem searchIterInv_next {res : List (List ℕ)} {s : ℕ} {S : Search}
    (h : SearchIterInv res s S) : SearchIterInv res s (Search.next res S) := by
  have hinv := searchNext_inv res S
  refine ⟨hinv.reached_len.trans h.reached_len, hinv.parent_len.trans h.parent_len, ?_, ?_, ?_⟩
  · have h1 : S.reached.count false ≤ S.reached.length := List.count_le_length
    have h2 := hinv.layer_count
    have h3 := h.reached_len
    omega
  · intro x hx
    rcases hinv.parent_mem x hx with h1 | h2
    · exact h.parent_mem x h1
    · exact h.layer_mem x h2
  · intro x hx
    exact Or.inr (hinv.layer_lt x hx)

/-- `MaxFlow.search` runs in polynomial time. -/
theorem computableInPolyTime_search :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => search p.1 p.2)
      (encPair (encList (encList encNat)) encNat) encSearch := by
  let encIn := encPair (encList (encList encNat)) encNat
  have hcount : ComputableInPolyTime (fun p : List (List ℕ) × ℕ => p.1.length) encIn encUnary :=
    by fun_prop
  have hinit : ComputableInPolyTime (fun p : List (List ℕ) × ℕ => Search.start p.1.length p.2)
      encIn encSearch :=
    computableInPolyTime_Search_start.comp (hcount.prod (snd _ _))
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => 12 * ((encIn p).length + 1) * (2 * (encIn p).length + 1) + 4) := by
    refine PolyBounded.of_forall_le 28 2 fun p => ?_
    set L := (encIn p).length
    have : 12 * (L + 1) * (2 * L + 1) + 4 ≤ 28 * (L + 1) ^ 2 := by nlinarith
    exact this
  refine (ComputableInPolyTime.iterateWith_spec (encPar := encList (encList encNat))
    (encState := encSearch) (fst _ _) hcount hinit computableInPolyTime_Search_next
    (fun p _ S => SearchIterInv p.1 p.2 S) (fun p => searchIterInv_start p.1 p.2)
    (fun _ _ _ _ h => searchIterInv_next h) hB fun p _ S _ h => ?_).1
  set L := (encIn p).length
  have hresL : p.1.length ≤ L :=
    (SizedListEncoding.length_le (encA := encList encNat)
      (encL := encList (encList encNat)) p.1).trans (length_le_encPair_left _ _ p)
  have hsL : (encNat p.2).length ≤ L := length_le_encPair_right _ _ p
  have hPB : ∀ x ∈ S.parent, (encNat x).length ≤ L := by
    intro x hx
    rcases h.parent_mem x hx with rfl | hlt
    · exact hsL
    · exact (length_encNat_le_self x).trans (Nat.le_of_lt (lt_of_lt_of_le hlt hresL))
  have hLB : ∀ x ∈ S.layer, (encNat x).length ≤ L := by
    intro x hx
    rcases h.layer_mem x hx with rfl | hlt
    · exact hsL
    · exact (length_encNat_le_self x).trans (Nat.le_of_lt (lt_of_lt_of_le hlt hresL))
  have hbound := length_encSearch_le S (h.reached_len.trans_le hresL)
    (h.parent_len.trans_le hresL) (h.layer_len.trans (Nat.add_le_add_right hresL 1)) hPB hLB
  nlinarith

private def pathStepFn (S : Search) (s : ℕ) (path : List ℕ) (_ : ℕ) : List ℕ :=
  match path with
  | u :: _ => if u = s then path else S.parent.getD u s :: path
  | [] => path

private theorem foldl_pathStepFn_bounds (S : Search) (s : ℕ) :
    ∀ (l : List ℕ) (path : List ℕ),
      (l.foldl (pathStepFn S s) path).length ≤ path.length + l.length ∧
      ∀ x ∈ l.foldl (pathStepFn S s) path, x ∈ path ∨ x = s ∨ x ∈ S.parent
  | [], path => ⟨by simp, fun _ h => Or.inl h⟩
  | a :: t, path => by
    have hstep : (pathStepFn S s path a).length ≤ path.length + 1 ∧
        ∀ x ∈ pathStepFn S s path a, x ∈ path ∨ x = s ∨ x ∈ S.parent := by
      cases path with
      | nil => exact ⟨by simp [pathStepFn], fun _ h => Or.inl h⟩
      | cons u rest =>
        dsimp only [pathStepFn]
        split_ifs
        · exact ⟨by simp, fun _ h => Or.inl h⟩
        · refine ⟨by simp only [List.length_cons, le_refl], fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · by_cases hu : u < S.parent.length
            · rw [List.getD_eq_getElem _ _ hu]
              exact Or.inr (Or.inr (List.getElem_mem hu))
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hu)]
              exact Or.inr (Or.inl rfl)
          · exact Or.inl hmem
    have hih := foldl_pathStepFn_bounds S s t (pathStepFn S s path a)
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 := hih.left; have h2 := hstep.left
      simp only [List.foldl_cons, List.length_cons]
      omega
    · rcases hih.right x hx with h1 | h2 | h3
      · exact hstep.right x h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)

private theorem computableInPolyTime_pathStepFn :
    ComputableInPolyTime
      (fun q : ((Search × ℕ) × List ℕ) × ℕ => pathStepFn q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encSearch encNat) (encList encNat)) encUnary)
      (encList encNat) := by
  let Q := encPair (encPair (encPair encSearch encNat) (encList encNat)) encUnary
  have hS : ComputableInPolyTime (fun q : ((Search × ℕ) × List ℕ) × ℕ => q.1.1.1) Q encSearch :=
    by fun_prop
  have hs : ComputableInPolyTime (fun q : ((Search × ℕ) × List ℕ) × ℕ => q.1.1.2) Q encNat :=
    by fun_prop
  have hpath : ComputableInPolyTime (fun q : ((Search × ℕ) × List ℕ) × ℕ => q.1.2) Q
      (encList encNat) := by fun_prop
  have hhead : ComputableInPolyTime (fun q : ((Search × ℕ) × List ℕ) × ℕ => q.1.2.headD 0) Q
      encNat := listHeadDWithInput hpath (const 0)
  have hparent : ComputableInPolyTime
      (fun q : ((Search × ℕ) × List ℕ) × ℕ => q.1.1.1.parent.getD (q.1.2.headD 0) q.1.1.2)
      Q encNat := by
    have hlen : ComputableInPolyTime
        (fun q : ((Search × ℕ) × List ℕ) × ℕ => q.1.1.1.parent.length) Q encUnary :=
      (length_list encNat).comp (encSearch_parent_polyTime hS)
    exact (ite (binary_lt' hhead (unary_to_binary.comp hlen))
      (listGetD_binary (encA := encNat) (encL := encList encNat) 0
        (encSearch_parent_polyTime hS) hhead) hs).of_enc_eq fun q =>
        congrArg encNat (by
          by_cases hlt : q.1.2.headD 0 < q.1.1.1.parent.length
          · simp only [Function.comp_def, decide_eq_true_eq, hlt, ↓reduceIte,
              List.getD_eq_getElem _ _ hlt]
          · simp only [Function.comp_def, decide_eq_true_eq, hlt, ↓reduceIte,
              List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)])
  have hnonempty : ComputableInPolyTime
      (fun q : ((Search × ℕ) × List ℕ) × ℕ => !q.1.2.isEmpty) Q encBool :=
    bool_not.comp ((listIsEmpty' encNat).comp hpath)
  exact (ite hnonempty
    (ite (binary_eq' hhead hs) hpath ((cons encNat).comp (hparent.prod hpath))) hpath).of_enc_eq
    fun q => congrArg (encList encNat) (by
      cases hq : q.1.2 with
      | nil => simp [pathStepFn]
      | cons u rest =>
        simp only [pathStepFn, List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.headD_cons,
          Function.comp_def, hq]
        by_cases hus : u = q.1.1.2 <;> simp [hus])

/-- Encoded-size bound on intermediate states of the `Search.pathTo` fold. -/
private theorem foldl_pathStepFn_encLength_le (p : ((Search × ℕ) × ℕ) × ℕ) (i : ℕ) :
    let encIn := encPair (encPair (encPair encSearch encUnary) encNat) encNat
    let L := (encIn p).length
    (encList encNat
      (((List.range p.1.1.2).take i).foldl (pathStepFn p.1.1.1 p.1.2) [p.2])).length ≤
      (L + 1) * (2 * L + 1) := by
  intro encIn L
  have hSL : (encSearch p.1.1.1).length ≤ L :=
    ((length_le_encPair_left encSearch encUnary p.1.1).trans
      (length_le_encPair_left (encPair encSearch encUnary) encNat p.1)).trans
      (length_le_encPair_left (encPair (encPair encSearch encUnary) encNat) encNat p)
  have hNL : p.1.1.2 ≤ L := by
    have h := ((length_le_encPair_right encSearch encUnary p.1.1).trans
      (length_le_encPair_left (encPair encSearch encUnary) encNat p.1)).trans
      (length_le_encPair_left (encPair (encPair encSearch encUnary) encNat) encNat p)
    simpa only [encUnary_apply, List.length_replicate] using h
  have hsL : (encNat p.1.2).length ≤ L :=
    (length_le_encPair_right (encPair encSearch encUnary) encNat p.1).trans
      (length_le_encPair_left (encPair (encPair encSearch encUnary) encNat) encNat p)
  have htL : (encNat p.2).length ≤ L :=
    length_le_encPair_right (encPair (encPair encSearch encUnary) encNat) encNat p
  have hb := foldl_pathStepFn_bounds p.1.1.1 p.1.2 ((List.range p.1.1.2).take i) [p.2]
  have hlen : (((List.range p.1.1.2).take i).foldl (pathStepFn p.1.1.1 p.1.2) [p.2]).length ≤
      L + 1 := by
    have h1 := hb.left
    have h2 : ((List.range p.1.1.2).take i).length ≤ p.1.1.2 := by
      simpa only [List.length_range] using List.length_take_le' i (List.range p.1.1.2)
    simp only [List.length_singleton] at h1; omega
  have hmem : ∀ x ∈ ((List.range p.1.1.2).take i).foldl (pathStepFn p.1.1.1 p.1.2) [p.2],
      (encNat x).length ≤ L := fun x hx => by
    rcases hb.right x hx with h1 | rfl | h3
    · simp only [List.mem_singleton] at h1; exact h1 ▸ htL
    · exact hsL
    · exact (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) p.1.1.1.parent x h3).trans
        ((encSearch_parent_length_le p.1.1.1).trans hSL)
  exact (length_encList_le encNat _ hmem).trans (Nat.mul_le_mul_right _ hlen)

/-- `Search.pathTo` runs in polynomial time with unary bound `N` and binary endpoints `s, t`. -/
theorem computableInPolyTime_Search_pathTo :
    ComputableInPolyTime
      (fun p : ((Search × ℕ) × ℕ) × ℕ => Search.pathTo p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encSearch encUnary) encNat) encNat)
      (encOption (encList encNat)) := by
  let encIn := encPair (encPair (encPair encSearch encUnary) encNat) encNat
  let encPar := encPair encSearch encNat
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => ((encIn p).length + 1) * (2 * (encIn p).length + 1)) := by
    refine PolyBounded.of_forall_le 4 2 fun p => ?_
    set L := (encIn p).length
    have : (L + 1) * (2 * L + 1) ≤ 4 * (L + 1) ^ 2 := by nlinarith
    exact this
  have hpar : ComputableInPolyTime
      (fun p : ((Search × ℕ) × ℕ) × ℕ => (p.1.1.1, p.1.2)) encIn encPar := by fun_prop
  have hlist : ComputableInPolyTime
      (fun p : ((Search × ℕ) × ℕ) × ℕ => List.range p.1.1.2) encIn (encList encUnary) := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : ((Search × ℕ) × ℕ) × ℕ => [p.2]) encIn (encList encNat) :=
    (cons encNat).comp ((snd _ _).prod (const []))
  have hfold : ComputableInPolyTime
      (fun p : ((Search × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.2).foldl (pathStepFn p.1.1.1 p.1.2) [p.2])
      encIn (encList encNat) :=
    ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encList encNat)
      (encL := encList encUnary) (encP := encPar)
      (step := fun par acc x => pathStepFn par.1 par.2 acc x)
      hpar hlist hinit computableInPolyTime_pathStepFn hB fun p i _ =>
        foldl_pathStepFn_encLength_le p i
  have hS : ComputableInPolyTime (fun p : ((Search × ℕ) × ℕ) × ℕ => p.1.1.1) encIn encSearch :=
    by fun_prop
  have hcond : ComputableInPolyTime
      (fun p : ((Search × ℕ) × ℕ) × ℕ => p.1.1.1.reached.getD p.2 false) encIn encBool :=
    listGetD_binary (encA := encBool) (encL := encList encBool) false
      (encSearch_reached_polyTime hS) (by fun_prop)
  exact (ite hcond ((optionSome (encList encNat)).comp hfold) (const none)).of_enc_eq fun p => by
    unfold Search.pathTo
    split_ifs <;> rfl

/-! ### `bottleneck`, `augment`, `augmentStep`, `maxFlowResidual`, `flowOn`, `maxFlowValue` -/

private theorem foldl_min_le {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (b : ℕ), l.foldl (fun acc a => min acc (f a)) b ≤ b
  | [], _ => Nat.le_refl _
  | a :: t, b => (foldl_min_le f t (min b (f a))).trans (Nat.min_le_left _ _)

/-- The binary encoding length of any matrix entry is bounded by the matrix's encoded length. -/
private theorem length_encNat_entry_le (res : List (List ℕ)) (u w : ℕ) :
    (encNat (entry res u w)).length ≤ (encList (encList encNat) res).length := by
  by_cases hu : u < res.length
  · by_cases hw : w < res[u].length
    · rw [entry_eq_getElem res hu hw]
      exact length_encNat_le_encMatrix (List.getElem_mem hu) (List.getElem_mem hw)
    · rw [entry_eq_zero_of_not_bounds res u w
        (fun ⟨_, h⟩ => hw (by rwa [List.getD_eq_getElem _ _ hu] at h))]
      simp only [length_encNat_eq_size, Nat.size_zero, Nat.zero_le]
  · rw [entry_eq_zero_of_not_bounds res u w (fun ⟨h, _⟩ => hu h)]
    simp only [length_encNat_eq_size, Nat.size_zero, Nat.zero_le]

/-- `MaxFlow.bottleneck` runs in polynomial time. -/
theorem computableInPolyTime_bottleneck :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => bottleneck p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) encNat := by
  let encIn := encPair (encList (encList encNat)) (encList encNat)
  let encArc := encPair encNat encNat
  have harcs : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => p.2.zip p.2.tail) encIn (encList encArc) :=
    (zip encNat encNat).comp ((snd _ _).prod ((listTail encNat).comp (snd _ _)))
  have hheadArc : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => (p.2.zip p.2.tail).headD (0, 0)) encIn encArc :=
    listHeadDWithInput harcs (const (0, 0))
  have hhead : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ =>
        let arc := (p.2.zip p.2.tail).headD (0, 0)
        entry p.1 arc.1 arc.2) encIn encNat :=
    entry_polyTime (by fun_prop) ((fst _ _).comp hheadArc) ((snd _ _).comp hheadArc)
  have hstep : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × (ℕ × ℕ) => min q.1.2 (entry q.1.1 q.2.1 q.2.2))
      (encPair (encPair (encList (encList encNat)) encNat) encArc) encNat :=
    binary_min' (by fun_prop) (entry_polyTime (by fun_prop) (by fun_prop) (by fun_prop))
  have hB : PolyBounded (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    PolyBounded.of_forall_le 1 1 fun p => by simp only [pow_one, one_mul, Nat.le_succ]
  have hfold : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ =>
        (p.2.zip p.2.tail).tail.foldl (fun b a => min b (entry p.1 a.1 a.2))
          (let arc := (p.2.zip p.2.tail).headD (0, 0); entry p.1 arc.1 arc.2))
      encIn encNat := by
    refine ComputableInPolyTime.foldlWith (encA := encArc) (encB := encNat)
      (encL := encList encArc) (encP := encList (encList encNat))
      (step := fun res b a => min b (entry res a.1 a.2))
      (fst _ _) ((listTail encArc).comp harcs) hhead hstep hB fun p i _ => ?_
    set arc := (p.2.zip p.2.tail).headD (0, 0)
    have hle := foldl_min_le (fun a : ℕ × ℕ => entry p.1 a.1 a.2)
      ((p.2.zip p.2.tail).tail.take i) (entry p.1 arc.1 arc.2)
    exact (length_encNat_mono hle).trans
      ((length_encNat_entry_le p.1 arc.1 arc.2).trans (length_le_encPair_left _ _ p))
  exact (ite ((listIsEmpty' encArc).comp harcs) (const 0) hfold).of_enc_eq fun p => by
    unfold bottleneck
    cases h : p.2.zip p.2.tail with
    | nil => simp [h]
    | cons arc arcs => simp [h]

private theorem foldl_augmentArcStep_shape (b : ℕ) (l : List (ℕ × ℕ)) (r : List (List ℕ)) :
    (l.foldl (augmentArcStep b) r).map List.length = r.map List.length := by
  induction l generalizing r with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons, ih, augmentArcStep, modifyEntry_shape, modifyEntry_shape]

private theorem foldl_augmentArcStep_entry_le (b : ℕ) (l : List (ℕ × ℕ)) (r : List (List ℕ))
    {M : ℕ} (hM : ∀ u w, entry r u w ≤ M) (u w : ℕ) :
    entry (l.foldl (augmentArcStep b) r) u w ≤ M + l.length * b := by
  induction l generalizing r M with
  | nil => simpa only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero] using hM u w
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : ∀ u' w', entry (augmentArcStep b r a) u' w' ≤ M + b := by
      intro u' w'
      unfold augmentArcStep
      have hsub : ∀ x y, entry (modifyEntry r a.1 a.2 (· - b)) x y ≤ M := by
        intro x y
        by_cases hxy : (x, y) = (a.1, a.2)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          rw [entry_modifyEntry_sub_self]
          exact (Nat.sub_le _ _).trans (hM _ _)
        · rw [entry_modifyEntry_ne _ _ _ _ hxy]
          exact hM x y
      by_cases h2 : (u', w') = (a.2, a.1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact (entry_modifyEntry_add_self_le _ _ _ _).trans (Nat.add_le_add_right (hsub _ _) _)
      · rw [entry_modifyEntry_ne _ _ _ _ h2]
        exact (hsub u' w').trans (Nat.le_add_right _ _)
    have h1 := ih (augmentArcStep b r a) hstep
    have hmul : (t.length + 1) * b = t.length * b + b := Nat.succ_mul t.length b
    omega

/-- Every entry of `res` is at most `2 ^ L` where `L` bounds the encoded length of `res`. -/
private theorem entry_le_two_pow_of_encLength_le {res : List (List ℕ)} {L : ℕ}
    (hresL : (encList (encList encNat) res).length ≤ L) (u w : ℕ) :
    entry res u w ≤ 2 ^ L := by
  have hsz : (entry res u w).size ≤ L := by
    rw [← length_encNat_eq_size]
    exact (length_encNat_entry_le res u w).trans hresL
  exact Nat.le_of_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hsz))

/-- Encoded-size bound on intermediate matrices during `MaxFlow.augment`. -/
private theorem augment_prefix_length_le (res : List (List ℕ)) (path : List ℕ) (i : ℕ) :
    let L := (encPair (encList (encList encNat)) (encList encNat) (res, path)).length
    (encList (encList encNat)
      (((path.zip path.tail).take i).foldl (augmentArcStep (bottleneck res path)) res)).length ≤
      L * (2 * (L * (4 * L + 5)) + 1) := by
  intro L
  set b := bottleneck res path
  set pref := (path.zip path.tail).take i
  set m := pref.foldl (augmentArcStep b) res
  have hresL : (encList (encList encNat) res).length ≤ L := length_le_encPair_left _ _ (res, path)
  have hpathL : path.length ≤ L :=
    (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) path).trans
      (length_le_encPair_right _ _ (res, path))
  have hM : ∀ u w, entry res u w ≤ 2 ^ L := entry_le_two_pow_of_encLength_le hresL
  have hb_le : b ≤ 2 ^ L := by
    unfold b bottleneck
    cases h : path.zip path.tail with
    | nil => exact Nat.zero_le _
    | cons arc arcs => exact (foldl_min_le _ arcs _).trans (hM arc.1 arc.2)
  have hplen : pref.length ≤ L := by
    have h1 : pref.length ≤ (path.zip path.tail).length := List.length_take_le' i _
    have h2 : (path.zip path.tail).length ≤ path.length := by
      simp only [List.length_zip, List.length_tail, Nat.min_le_left]
    omega
  have hB : ∀ row ∈ m, ∀ x ∈ row, (encNat x).length ≤ 2 * L + 2 := fun row hrow x hx => by
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hx
    have hbound : m[u][w] ≤ (L + 1) * 2 ^ L := by
      calc m[u][w] = entry m u w := (entry_eq_getElem m hu hw).symm
        _ ≤ 2 ^ L + pref.length * b := foldl_augmentArcStep_entry_le b pref res hM u w
        _ ≤ 2 ^ L + L * 2 ^ L := Nat.add_le_add_left (Nat.mul_le_mul hplen hb_le) _
        _ = (L + 1) * 2 ^ L := by ring
    have hsz : (encNat ((L + 1) * 2 ^ L)).length ≤ 2 * L + 2 := by
      have h1 := length_encNat_mul_le (L + 1) (2 ^ L)
      have h2 := length_encNat_le_self (L + 1)
      have h3 : (encNat (2 ^ L)).length = L + 1 := by rw [length_encNat_eq_size, Nat.size_pow]
      omega
    exact (PolyTime.length_encNat_mono hbound).trans hsz
  have hm := length_encMatrix_of_shape (foldl_augmentArcStep_shape b pref res) hB
  have h4 : 2 * (2 * L + 2) + 1 = 4 * L + 5 := by omega
  rw [h4] at hm
  exact hm.trans (matrix_outer_mono hresL)

/-- `MaxFlow.augment` runs in polynomial time. -/
theorem computableInPolyTime_augment :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => augment p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) (encList (encList encNat)) := by
  let encIn := encPair (encList (encList encNat)) (encList encNat)
  let encArc := encPair encNat encNat
  have harcs : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => p.2.zip p.2.tail) encIn (encList encArc) :=
    (zip encNat encNat).comp ((snd _ _).prod ((listTail encNat).comp (snd _ _)))
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (ℕ × ℕ) => augmentArcStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList (encList encNat))) encArc) (encList (encList encNat)) := by
    unfold augmentArcStep
    have h1 : ComputableInPolyTime
        (fun q : (ℕ × List (List ℕ)) × (ℕ × ℕ) => modifyEntry q.1.2 q.2.1 q.2.2 (· - q.1.1))
        (encPair (encPair encNat (encList (encList encNat))) encArc) (encList (encList encNat)) :=
      computableInPolyTime_modifyEntry (by fun_prop) (by fun_prop) (by fun_prop)
        (binary_sub' (by fun_prop) (by fun_prop))
    exact computableInPolyTime_modifyEntry h1 (by fun_prop) (by fun_prop)
      (binary_add' (by fun_prop) (by fun_prop))
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => (encIn p).length * (2 * ((encIn p).length * (4 * (encIn p).length + 5)) + 1)) :=
    PolyBounded.of_forall_le 19 3 fun p => matrix_bound_le_cube 4 5 (encIn p).length
  exact ComputableInPolyTime.foldlWith (encA := encArc) (encB := encList (encList encNat))
    (encL := encList encArc) (encP := encNat)
    computableInPolyTime_bottleneck harcs (fst _ _) hstep hB fun p i _ =>
      augment_prefix_length_le p.1 p.2 i

/-- `MaxFlow.augmentStep` runs in polynomial time. -/
theorem computableInPolyTime_augmentStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => augmentStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) (encList (encList encNat))) (encList (encList encNat)) := by
  let encIn := encPair (encPair encNat encNat) (encList (encList encNat))
  have hsearchArg : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => (p.2, p.1.1))
      encIn (encPair (encList (encList encNat)) encNat) := by fun_prop
  have hsearch : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => search p.2 p.1.1) encIn encSearch := by
    simpa only [Function.comp_def] using computableInPolyTime_search.comp hsearchArg
  have hlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.2.length)
      encIn encUnary := by fun_prop
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.1.1) encIn encNat := by
    fun_prop
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.1.2) encIn encNat := by
    fun_prop
  have hres : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.2)
      encIn (encList (encList encNat)) := by fun_prop
  have hpath : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => (search p.2 p.1.1).pathTo p.2.length p.1.1 p.1.2)
      encIn (encOption (encList encNat)) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_Search_pathTo.comp (((hsearch.prod hlen).prod hs).prod ht)
  have haugArg : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × List ℕ => (q.1.2, q.2))
      (encPair encIn (encList encNat)) (encPair (encList (encList encNat)) (encList encNat)) := by
    fun_prop
  have haug : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × List ℕ => augment q.1.2 q.2)
      (encPair encIn (encList encNat)) (encList (encList encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_augment.comp haugArg
  exact (optionElimWithInput hpath hres haug).of_enc_eq fun p =>
    congrArg (encList (encList encNat)) (by
      unfold augmentStep
      cases (search p.2 p.1.1).pathTo p.2.length p.1.1 p.1.2 <;> rfl)

/-- Encoding-length bound for any matrix with the shape of `cap` and antiparallel sums bounded by
`cap`. Shared by `maxFlowResidual` and `minCostFlowResidual`. -/
theorem length_encMatrix_of_antiparallel_bound {res cap : List (List ℕ)}
    (hshape : res.map List.length = cap.map List.length)
    (hsum : ∀ u w, entry res u w + entry res w u ≤ entry cap u w + entry cap w u) :
    let L := (encList (encList encNat) cap).length
    (encList (encList encNat) res).length ≤ L * (2 * (L * (2 * L + 3)) + 1) := by
  intro L
  have hm := length_encMatrix_of_shape hshape (B := L + 1) fun row hrow x hx => by
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hx
    have he : res[u][w] = entry res u w := (entry_eq_getElem res hu hw).symm
    have hle : res[u][w] ≤ entry cap u w + entry cap w u := by
      have := hsum u w; omega
    have hcap_le : ∀ a b, (encNat (entry cap a b)).length ≤ L := by
      intro a b
      by_cases ha : a < cap.length
      · by_cases hb : b < cap[a].length
        · rw [entry_eq_getElem cap ha hb]
          exact length_encNat_le_encMatrix (List.getElem_mem ha) (List.getElem_mem hb)
        · rw [entry_eq_zero_of_not_bounds cap a b
            (fun ⟨_, h⟩ => hb (by rwa [List.getD_eq_getElem _ _ ha] at h))]
          simp
      · rw [entry_eq_zero_of_not_bounds cap a b (fun ⟨h, _⟩ => ha h)]
        simp
    have hadd := length_encNat_add_le_max (entry cap u w) (entry cap w u)
    have h1 := hcap_le u w
    have h2 := hcap_le w u
    exact (length_encNat_mono hle).trans (by omega)
  have h3 : 2 * (L + 1) + 1 = 2 * L + 3 := by omega
  rwa [h3] at hm

/-- `MaxFlow.maxFlowResidual` runs in polynomial time. -/
theorem computableInPolyTime_maxFlowResidual :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => maxFlowResidual p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encNat) encNat) (encList (encList encNat)) := by
  let encIn := encPair (encPair (encList (encList encNat)) encNat) encNat
  have hlen : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1.length)
      encIn encUnary := by fun_prop
  have hcount : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1.length ^ 3 + 1) encIn encUnary :=
    (unary_add' (unary_mul' (unary_mul' hlen hlen) hlen) (const 1)).of_enc_eq fun p =>
      congrArg encUnary (by ring)
  have hpar : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => (p.1.2, p.2)) encIn (encPair encNat encNat) := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1) encIn (encList (encList encNat)) := by fun_prop
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => (encIn p).length * (2 * ((encIn p).length * (2 * (encIn p).length + 3)) + 1)) :=
    PolyBounded.of_forall_le 11 3 fun p => matrix_bound_le_cube 2 3 (encIn p).length
  unfold maxFlowResidual
  refine iterateWith_pair (by fun_prop) (by fun_prop) hcount (by fun_prop)
    computableInPolyTime_augmentStep hB fun p i _ => ?_
  have hcapL : (encList (encList encNat) p.1.1).length ≤ (encIn p).length :=
    (length_le_encPair_left (encList (encList encNat)) encNat p.1).trans
      (length_le_encPair_left (encPair (encList (encList encNat)) encNat) encNat p)
  exact (length_encMatrix_of_antiparallel_bound
    (iterate_augmentStep_shape p.1.2 p.2 p.1.1 i)
    (iterate_augmentStep_entry_add_le p.1.2 p.2 p.1.1 i)).trans
    (matrix_bound_mono (a := 2) (b := 3) hcapL)

/-- `MaxFlow.flowOn` runs in polynomial time. -/
theorem computableInPolyTime_flowOn :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => flowOn p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encNat)
        encNat) encNat := by
  unfold flowOn
  exact binary_sub'
    (entry_polyTime (by fun_prop) (by fun_prop) (by fun_prop))
    (entry_polyTime (by fun_prop) (by fun_prop) (by fun_prop))

/-- `MaxFlow.maxFlowValue` runs in polynomial time. -/
theorem computableInPolyTime_maxFlowValue :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => maxFlowValue p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encNat) encNat) encNat := by
  let encIn := encPair (encPair (encList (encList encNat)) encNat) encNat
  let encW := encPair encIn (encList (encList encNat))
  have hwith : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => (p, maxFlowResidual p.1.1 p.1.2 p.2)) encIn encW :=
    id'.prod computableInPolyTime_maxFlowResidual
  have hrange : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × ℕ) × List (List ℕ) => List.range q.1.1.1.length)
      encW (encList encUnary) := by fun_prop
  have hbodyArg : ComputableInPolyTime
      (fun r : (((List (List ℕ) × ℕ) × ℕ) × List (List ℕ)) × ℕ =>
        (((r.1.1.1.1, r.1.2), r.1.1.1.2), r.2))
      (encPair encW encUnary)
      (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encNat)
        encNat) := by fun_prop
  have hsum : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × ℕ) × List (List ℕ) =>
        ((List.range q.1.1.1.length).map (flowOn q.1.1.1 q.2 q.1.1.2)).sum) encW encNat := by
    have hflow : ComputableInPolyTime
        (fun r : (((List (List ℕ) × ℕ) × ℕ) × List (List ℕ)) × ℕ =>
          flowOn r.1.1.1.1 r.1.2 r.1.1.1.2 r.2)
        (encPair encW encUnary) encNat := by
      simpa only [Function.comp_def] using computableInPolyTime_flowOn.comp hbodyArg
    simpa only [Function.comp_def] using binary_sum.comp (mapWithInput hrange hflow)
  simpa only [Function.comp_def, maxFlowValue] using hsum.comp hwith

end Papers.arxiv_2608_30945.PolyTime

end
