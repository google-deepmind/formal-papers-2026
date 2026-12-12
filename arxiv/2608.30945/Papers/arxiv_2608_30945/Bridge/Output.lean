/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Instance

/-!
# Output partition lists, terminal sets, and capacities

Bridges between list-valued outputs `out : List ℕ` (whose `v`-th entry is the terminal of `v`'s
part) and partition functions `part : Fin n → Fin n` satisfying `describesPartition out part`:

* `partitionOf n out` maps `v : Fin n` to `out[v]` when entries are `< n`, and satisfies
  `describesPartition out (partitionOf n out)`.
* `IsConnectedPartition`, `IsGLPartition` (`(partOf part t).card = out.count t`), `partWeight`,
  `maxWeight`, and the weighted capacity bound follow from the corresponding list properties.
* Helper lemmas for `terminalSetOf` and `capacityOf`, including how `capacityOf` transforms under
  the terminal/capacity updates of `GLPartition` and `GLWeightedPartition` (`eraseIdx`, `modify`,
  and filtering a zipped list).
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section PartitionOf

/-- The partition function `Fin n → Fin n` read from an output list `out : List ℕ`: sends `v` to
`out.getD v 0` when it is `< n`, and defaults to `v` otherwise. -/
@[expose] def partitionOf (n : ℕ) (out : List ℕ) (v : Fin n) : Fin n :=
  if h : out.getD v 0 < n then ⟨out.getD v 0, h⟩ else v

/-- When `out` has length `n` and entries `< n`, `partitionOf n out v` has value `out.getD v 0`. -/
theorem partitionOf_val {n : ℕ} {out : List ℕ} (hout : out.length = n)
    (hlt : ∀ a ∈ out, a < n) (v : Fin n) :
    (partitionOf n out v : ℕ) = out.getD v 0 := by
  have hv : (v : ℕ) < out.length := hout.symm ▸ v.2
  have hmem : out.getD v 0 ∈ out := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
    exact List.getElem_mem hv
  simp only [partitionOf, hlt _ hmem, ↓reduceDIte]

/-- Indexed form of `partitionOf_val`. -/
theorem partitionOf_val_getElem {n : ℕ} {out : List ℕ} (hout : out.length = n)
    (hlt : ∀ a ∈ out, a < n) (v : Fin n) :
    (partitionOf n out v : ℕ) = out[v.1]'(hout.symm ▸ v.2) := by
  rw [partitionOf_val hout hlt v, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hout.symm ▸ v.2), Option.getD_some]

/-- If `out : List ℕ` has length `n` and all entries `< n`, then `out` describes
`partitionOf n out`. -/
theorem describesPartition_partitionOf {n : ℕ} {out : List ℕ} (hout : out.length = n)
    (hlt : ∀ a ∈ out, a < n) :
    describesPartition out (partitionOf n out) := by
  unfold describesPartition
  refine List.ext_getElem (by simp only [List.length_ofFn, hout]) fun i hi _ => ?_
  have hi' : i < n := hout ▸ hi
  rw [List.getElem_ofFn, partitionOf_val_getElem hout hlt ⟨i, hi'⟩]

/-- If `describesPartition out part`, then `out.length = n`. -/
theorem describesPartition_length {n : ℕ} {out : List ℕ} {part : Fin n → Fin n}
    (h : describesPartition out part) : out.length = n := by
  rw [h, List.length_ofFn]

/-- If `describesPartition out part`, then every entry of `out` is `< n`. -/
theorem describesPartition_lt {n : ℕ} {out : List ℕ} {part : Fin n → Fin n}
    (h : describesPartition out part) {a : ℕ} (ha : a ∈ out) : a < n := by
  rw [h] at ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < n := by rwa [List.length_ofFn] at hi
  rw [List.getElem_ofFn]
  exact (part ⟨i, hi'⟩).2

/-- If `describesPartition out part`, then `out.getD v 0 = (part v : ℕ)`. -/
theorem describesPartition_getD {n : ℕ} {out : List ℕ} {part : Fin n → Fin n}
    (h : describesPartition out part) (v : Fin n) : out.getD v 0 = (part v : ℕ) := by
  have hv : (v : ℕ) < out.length := (describesPartition_length h).symm ▸ v.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
  subst h
  rw [List.getElem_ofFn]

end PartitionOf

section TerminalCapacity

/-- Membership characterization for `terminalSetOf`. -/
theorem mem_terminalSetOf {n : ℕ} {ts : List ℕ} {v : Fin n} :
    v ∈ terminalSetOf n ts ↔ (v : ℕ) ∈ ts := by
  simp only [terminalSetOf, mem_filter, mem_univ, true_and]

/-- On a duplicate-free terminal list of vertices `< n`, `terminalSetOf n ts` has cardinality
`ts.length`. -/
theorem card_terminalSetOf {n : ℕ} {ts : List ℕ} (hnd : ts.Nodup) (hlt : ∀ t ∈ ts, t < n) :
    (terminalSetOf n ts).card = ts.length := by
  have hbij : (terminalSetOf n ts).card = ts.toFinset.card := by
    refine Finset.card_bij (fun v _ => (v : ℕ)) ?_ ?_ ?_
    · intro v hv
      exact List.mem_toFinset.mpr (mem_terminalSetOf.mp hv)
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro t ht
      have htm : t ∈ ts := List.mem_toFinset.mp ht
      exact ⟨⟨t, hlt t htm⟩, mem_terminalSetOf.mpr htm, rfl⟩
  rw [hbij, List.toFinset_card_of_nodup hnd]

/-- `capacityOf ts cs` at the `i`-th terminal equals `cs[i]`. -/
theorem capacityOf_getElem {n : ℕ} {ts cs : List ℕ} (hnd : ts.Nodup) (hlen : cs.length = ts.length)
    {i : ℕ} (hi : i < ts.length) (hlt : ts[i] < n) :
    capacityOf ts cs ⟨ts[i], hlt⟩ = cs[i]'(hlen.symm ▸ hi) := by
  unfold capacityOf
  rw [List.Nodup.idxOf_getElem hnd i hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hlen.symm ▸ hi), Option.getD_some]

/-- The sum of `capacityOf ts cs` over `terminalSetOf n ts` equals `cs.sum`. -/
theorem sum_capacityOf {n : ℕ} {ts cs : List ℕ} (hnd : ts.Nodup) (hlt : ∀ t ∈ ts, t < n)
    (hlen : cs.length = ts.length) :
    ∑ t ∈ terminalSetOf n ts, capacityOf ts cs t = cs.sum := by
  have hsum : ∑ t ∈ terminalSetOf n ts, capacityOf ts cs t =
      ∑ i : Fin ts.length, cs[i.1]'(hlen.symm ▸ i.2) := by
    refine Finset.sum_bij (fun t ht => ⟨ts.idxOf (t : ℕ),
        List.idxOf_lt_length_iff.mpr (mem_terminalSetOf.mp ht)⟩) ?_ ?_ ?_ ?_
    · intro _ _
      exact mem_univ _
    · intro a ha b hb hab
      have hidx : ts.idxOf (a : ℕ) = ts.idxOf (b : ℕ) := congrArg Fin.val hab
      have ha' := List.idxOf_lt_length_iff.mpr (mem_terminalSetOf.mp ha)
      have hb' := List.idxOf_lt_length_iff.mpr (mem_terminalSetOf.mp hb)
      have hget : ts[ts.idxOf (a : ℕ)] = ts[ts.idxOf (b : ℕ)] := by simp only [hidx]
      rw [List.getElem_idxOf, List.getElem_idxOf] at hget
      exact Fin.ext hget
    · intro i _
      refine ⟨⟨ts[i.1], hlt _ (List.getElem_mem i.2)⟩,
        mem_terminalSetOf.mpr (List.getElem_mem i.2), ?_⟩
      exact Fin.ext (List.Nodup.idxOf_getElem hnd i.1 i.2)
    · intro t ht
      have hlt' : ts.idxOf (t : ℕ) < cs.length :=
        hlen.symm ▸ List.idxOf_lt_length_iff.mpr (mem_terminalSetOf.mp ht)
      simp only [capacityOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt',
        Option.getD_some]
  rw [hsum]
  have hfin : cs = List.ofFn fun i : Fin ts.length => cs[i.1]'(hlen.symm ▸ i.2) := by
    refine List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i hi _ => ?_
    rw [List.getElem_ofFn]
  conv_rhs => rw [hfin]
  rw [List.sum_ofFn]

/-- Membership in `ts.eraseIdx i` for elements of `ts` different from `ts[i]`. -/
private lemma mem_eraseIdx_of_mem_of_ne {ts : List ℕ} {i x : ℕ} (hi : i < ts.length)
    (hx : x ∈ ts) (hne : x ≠ ts[i]) : x ∈ ts.eraseIdx i := by
  obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hx
  have hji : j ≠ i := by
    intro h
    subst h
    exact hne hval.symm
  by_cases hlt : j < i
  · have hj' : j < (ts.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
    rw [← hval, ← List.getElem_eraseIdx_of_lt hj' hlt]
    exact List.getElem_mem hj'
  · have hj1 : j - 1 < (ts.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
    have hge : i ≤ j - 1 := by omega
    have hget : (ts.eraseIdx i)[j - 1]'hj1 = ts[j] := by
      rw [List.getElem_eraseIdx_of_ge hj1 hge]
      congr 1
      omega
    rw [← hval, ← hget]
    exact List.getElem_mem hj1

/-- Removing the `i`-th terminal and capacity leaves `capacityOf` unchanged at every other
terminal. -/
theorem capacityOf_eraseIdx {n : ℕ} {ts cs : List ℕ} (hnd : ts.Nodup)
    (hlen : cs.length = ts.length) {i : ℕ} (hi : i < ts.length) {v : Fin n}
    (hv : (v : ℕ) ∈ ts) (hne : (v : ℕ) ≠ ts[i]) :
    capacityOf (ts.eraseIdx i) (cs.eraseIdx i) v = capacityOf ts cs v := by
  obtain ⟨k, hk, hkval⟩ := List.getElem_of_mem (mem_eraseIdx_of_mem_of_ne hi hv hne)
  have hnd' : (ts.eraseIdx i).Nodup := hnd.eraseIdx i
  have hlen' : (cs.eraseIdx i).length = (ts.eraseIdx i).length := by
    rw [List.length_eraseIdx_of_lt (hlen.symm ▸ hi), List.length_eraseIdx_of_lt hi, hlen]
  have hidx1 : (ts.eraseIdx i).idxOf (v : ℕ) = k := by
    rw [← hkval]
    exact List.Nodup.idxOf_getElem hnd' k hk
  unfold capacityOf
  rw [hidx1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen'.symm ▸ hk),
    Option.getD_some]
  by_cases hki : k < i
  · have hkt : k < ts.length := by omega
    have htv : ts[k] = (v : ℕ) := by rw [← hkval, List.getElem_eraseIdx_of_lt hk hki]
    have hidx2 : ts.idxOf (v : ℕ) = k := by rw [← htv]; exact List.Nodup.idxOf_getElem hnd k hkt
    rw [hidx2, List.getElem_eraseIdx_of_lt (hlen'.symm ▸ hk) hki, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hlen.symm ▸ hkt), Option.getD_some]
  · have hge : i ≤ k := Nat.le_of_not_lt hki
    have hkt : k + 1 < ts.length := by rw [List.length_eraseIdx_of_lt hi] at hk; omega
    have htv : ts[k + 1] = (v : ℕ) := by rw [← hkval, List.getElem_eraseIdx_of_ge hk hge]
    have hidx2 : ts.idxOf (v : ℕ) = k + 1 := by
      rw [← htv]; exact List.Nodup.idxOf_getElem hnd (k + 1) hkt
    rw [hidx2, List.getElem_eraseIdx_of_ge (hlen'.symm ▸ hk) hge, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hlen.symm ▸ hkt), Option.getD_some]

/-- Modifying the capacity at `ts.idxOf t` updates `capacityOf` at `t` and leaves all other
vertices unchanged. -/
theorem capacityOf_modify {n : ℕ} {ts cs : List ℕ} (hlen : cs.length = ts.length) {t : ℕ}
    (ht : t ∈ ts) (g : ℕ → ℕ) (v : Fin n) :
    capacityOf ts (cs.modify (ts.idxOf t) g) v =
      if (v : ℕ) = t then g (capacityOf ts cs v) else capacityOf ts cs v := by
  unfold capacityOf
  have htlt : ts.idxOf t < cs.length := hlen.symm ▸ List.idxOf_lt_length_iff.mpr ht
  by_cases hvt : (v : ℕ) = t
  · have hlt' : ts.idxOf t < (cs.modify (ts.idxOf t) g).length := by
      rw [List.length_modify]; exact htlt
    simp only [hvt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt',
      List.getElem?_eq_getElem htlt, Option.getD_some, List.getElem_modify]
  · simp only [hvt, ↓reduceIte]
    have hidxne : ts.idxOf (v : ℕ) ≠ ts.idxOf t := by
      intro heq
      have hvlt : ts.idxOf (v : ℕ) < ts.length := heq ▸ List.idxOf_lt_length_iff.mpr ht
      have h1 : ts[ts.idxOf (v : ℕ)] = (v : ℕ) := List.getElem_idxOf hvlt
      have h2 : ts[ts.idxOf t]'(List.idxOf_lt_length_iff.mpr ht) = t := List.getElem_idxOf _
      exact hvt (h1.symm.trans ((by simp only [heq] : ts[ts.idxOf (v : ℕ)] = _).trans h2))
    by_cases hvlt : ts.idxOf (v : ℕ) < cs.length
    · have hlt' : ts.idxOf (v : ℕ) < (cs.modify (ts.idxOf t) g).length := by
        rw [List.length_modify]; exact hvlt
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hvlt,
        Option.getD_some, Option.getD_some, List.getElem_modify]
      simp only [Ne.symm hidxne, ↓reduceIte]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [List.length_modify]; exact Nat.le_of_not_lt hvlt),
        List.getElem?_eq_none (Nat.le_of_not_lt hvlt)]

private lemma mem_zip_iff_getElem {α β : Type*} {xs : List α} {ys : List β}
    (hlen : ys.length = xs.length) {a : α} {b : β} :
    (a, b) ∈ xs.zip ys ↔
      ∃ (i : ℕ) (hi : i < xs.length), xs[i] = a ∧ ys[i]'(hlen.symm ▸ hi) = b := by
  constructor
  · intro h
    obtain ⟨i, hi, hval⟩ := List.getElem_of_mem h
    rw [List.length_zip, hlen, min_self] at hi
    rw [List.getElem_zip] at hval
    exact ⟨i, hi, (Prod.mk.inj hval).1, (Prod.mk.inj hval).2⟩
  · rintro ⟨i, hi, ha, hb⟩
    have hi' : i < (xs.zip ys).length := by rw [List.length_zip, hlen, min_self]; exact hi
    have hget : (xs.zip ys)[i]'hi' = (a, b) := by
      rw [List.getElem_zip]
      exact Prod.ext ha hb
    rw [← hget]
    exact List.getElem_mem hi'

/-- Filtering a zipped terminal-capacity list preserves `capacityOf` at every kept terminal. -/
theorem capacityOf_filter_zip {n : ℕ} {ts cs D : List ℕ} (hnd : ts.Nodup)
    (hlen : cs.length = ts.length) {v : Fin n} (hv : (v : ℕ) ∈ ts) (hvD : (v : ℕ) ∉ D) :
    let kept := (ts.zip cs).filter (·.1 ∉ D)
    capacityOf (kept.map Prod.fst) (kept.map Prod.snd) v = capacityOf ts cs v := by
  intro kept
  have hsub : (kept.map Prod.fst).Sublist ts := by
    have h1 : kept.Sublist (ts.zip cs) := List.filter_sublist
    have h2 : (kept.map Prod.fst).Sublist ((ts.zip cs).map Prod.fst) := h1.map Prod.fst
    rwa [List.map_fst_zip (by omega)] at h2
  have hnd' : (kept.map Prod.fst).Nodup := hnd.sublist hsub
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
  have hpair : ((v : ℕ), cs[i]'(hlen.symm ▸ hi)) ∈ kept := by
    rw [List.mem_filter]
    exact ⟨(mem_zip_iff_getElem hlen).mpr ⟨i, hi, hiv, rfl⟩, decide_eq_true hvD⟩
  obtain ⟨j, hj, hjval⟩ := List.getElem_of_mem hpair
  have hjfst : (kept.map Prod.fst)[j]'(by rw [List.length_map]; exact hj) = (v : ℕ) := by
    rw [List.getElem_map, hjval]
  have hjsnd : (kept.map Prod.snd)[j]'(by rw [List.length_map]; exact hj) =
      cs[i]'(hlen.symm ▸ hi) := by
    rw [List.getElem_map, hjval]
  have hidx1 : (kept.map Prod.fst).idxOf (v : ℕ) = j := by
    rw [← hjfst]
    exact List.Nodup.idxOf_getElem hnd' j (by rw [List.length_map]; exact hj)
  have hidx2 : ts.idxOf (v : ℕ) = i := by
    rw [← hiv]
    exact List.Nodup.idxOf_getElem hnd i hi
  unfold capacityOf
  rw [hidx1, hidx2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map]; exact hj),
    List.getElem?_eq_getElem (hlen.symm ▸ hi), Option.getD_some, Option.getD_some, hjsnd]

end TerminalCapacity

section ListPartitionProperties

/-- List-level characterization of a connected partition described by `out : List ℕ` for the graph
`adj` with terminals `ts`. -/
structure IsListConnectedPartition (adj : List (List ℕ)) (ts out : List ℕ) : Prop where
  /-- One entry per vertex. -/
  length_eq : out.length = adj.length
  /-- Every vertex is assigned to a terminal. -/
  mem_ts : ∀ a ∈ out, a ∈ ts
  /-- Every terminal is assigned to itself. -/
  self : ∀ t ∈ ts, out.getD t 0 = t
  /-- Every vertex assigned to `t` has a simple directed path to `t` inside its part. -/
  connected : ∀ t ∈ ts, ∀ u < adj.length, out.getD u 0 = t →
    ∃ p : List ℕ, p.Nodup ∧ p.head? = some u ∧ p.getLast? = some t ∧
      p.IsChain (fun a b => b ∈ adj.getD a []) ∧ ∀ x ∈ p, x < adj.length ∧ out.getD x 0 = t

/-- Lifts a `List ℕ` path whose vertices lie in `< adj.length` to a `Digraph.IsDipath` in
`graphOf adj`. -/
private lemma lift_list_dipath {adj : List (List ℕ)} {u t : Fin adj.length} {p : List ℕ}
    (hnd : p.Nodup) (hhead : p.head? = some (u : ℕ)) (hlast : p.getLast? = some (t : ℕ))
    (hchain : p.IsChain (fun a b => b ∈ adj.getD a [])) (hlt : ∀ x ∈ p, x < adj.length) :
    ∃ p' : List (Fin adj.length), (graphOf adj).IsDipath u t p' ∧ p'.map Fin.val = p := by
  let p' : List (Fin adj.length) := p.attach.map fun x => ⟨x.1, hlt x.1 x.2⟩
  have hmap : p'.map Fin.val = p := by
    simp only [p', List.map_map]
    exact (List.attach_map_val (l := p) (f := id)).trans (List.map_id _)
  refine ⟨p', ⟨?_, ?_, ?_, ?_⟩, hmap⟩
  · rw [← List.nodup_map_iff Fin.val_injective, hmap]
    exact hnd
  · cases hp' : p' with
    | nil =>
      have hnil : p = [] := by rw [← hmap, hp', List.map_nil]
      simp only [hnil, List.head?_nil, reduceCtorEq] at hhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq]
      have h1 : p.head? = some (a : ℕ) := by rw [← hmap, hp', List.map_cons, List.head?_cons]
      rw [hhead] at h1
      exact Fin.ext (Option.some.inj h1).symm
  · cases hlast' : p'.getLast? with
    | none =>
      have hnone : p.getLast? = none := by rw [← hmap, List.getLast?_map, hlast', Option.map_none]
      simp only [hnone, reduceCtorEq] at hlast
    | some a =>
      have h1 : p.getLast? = some (a : ℕ) := by
        rw [← hmap, List.getLast?_map, hlast', Option.map_some]
      rw [hlast] at h1
      exact congrArg some (Fin.ext (Option.some.inj h1).symm)
  · have hchain' : (p'.map Fin.val).IsChain (fun a b => b ∈ adj.getD a []) := hmap.symm ▸ hchain
    rw [List.isChain_map] at hchain'
    exact hchain'

/-- `IsConnectedPartition` for `partitionOf adj.length out` follows from
`IsListConnectedPartition adj ts out`. -/
theorem isConnectedPartition_partitionOf {adj : List (List ℕ)} {ts out : List ℕ}
    (hts : ∀ t ∈ ts, t < adj.length) (h : IsListConnectedPartition adj ts out) :
    IsConnectedPartition (graphOf adj) (terminalSetOf adj.length ts)
      (partitionOf adj.length out) := by
  have hlt : ∀ a ∈ out, a < adj.length := fun a ha => hts a (h.mem_ts a ha)
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [mem_terminalSetOf, partitionOf_val h.length_eq hlt v]
    have hv : (v : ℕ) < out.length := h.length_eq.symm ▸ v.2
    have hmem : out.getD v 0 ∈ out := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
      exact List.getElem_mem hv
    exact h.mem_ts _ hmem
  · intro t ht
    apply Fin.ext
    rw [partitionOf_val h.length_eq hlt t]
    exact h.self t (mem_terminalSetOf.mp ht)
  · intro t ht u hu
    have hu' : out.getD u 0 = (t : ℕ) := by
      rw [← partitionOf_val h.length_eq hlt u]
      exact congrArg Fin.val hu
    obtain ⟨p, hnd, hhead, hlast, hchain, hpall⟩ :=
      h.connected t (mem_terminalSetOf.mp ht) u u.2 hu'
    obtain ⟨p', hdp, hmap⟩ := lift_list_dipath hnd hhead hlast hchain fun x hx => (hpall x hx).1
    refine ⟨p', hdp, fun x hx => ?_⟩
    have hx' : (x : ℕ) ∈ p := hmap ▸ List.mem_map_of_mem hx
    apply Fin.ext
    rw [partitionOf_val h.length_eq hlt x]
    exact (hpall x hx').2

/-- The cardinality of `partOf (partitionOf n out) t` equals `out.count (t : ℕ)`. -/
theorem card_partOf_partitionOf {n : ℕ} {out : List ℕ} (hout : out.length = n)
    (hlt : ∀ a ∈ out, a < n) (t : Fin n) :
    (partOf (partitionOf n out) t).card = out.count (t : ℕ) := by
  have hdesc := describesPartition_partitionOf hout hlt
  have hofFn : out = (List.finRange n).map fun v => (partitionOf n out v : ℕ) :=
    hdesc.trans List.ofFn_eq_map
  conv_rhs => rw [hofFn]
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hnd : ((List.finRange n).filter
      ((fun x => x == (t : ℕ)) ∘ fun v : Fin n => (partitionOf n out v : ℕ))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp only [partOf, mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    List.mem_finRange, Function.comp_apply, beq_iff_eq, Fin.ext_iff]

/-- `IsGLPartition` for `partitionOf adj.length out` follows from `IsListConnectedPartition` and
the list-level count condition `out.count t = c_t + 1`. -/
theorem isGLPartition_partitionOf {adj : List (List ℕ)} {ts cs out : List ℕ}
    (hts : ∀ t ∈ ts, t < adj.length) (hconn : IsListConnectedPartition adj ts out)
    (hcount : ∀ t ∈ ts, out.count t = cs.getD (ts.idxOf t) 0 + 1) :
    IsGLPartition (graphOf adj) (terminalSetOf adj.length ts) (capacityOf ts cs)
      (partitionOf adj.length out) := by
  have hlt : ∀ a ∈ out, a < adj.length := fun a ha => hts a (hconn.mem_ts a ha)
  refine ⟨isConnectedPartition_partitionOf hts hconn, fun t ht => ?_⟩
  rw [card_partOf_partitionOf hconn.length_eq hlt t]
  exact hcount t (mem_terminalSetOf.mp ht)

/-- The list-level total weight of non-terminals assigned to `t` in `out`. -/
@[expose] def listPartWeight (n : ℕ) (ts ws out : List ℕ) (t : ℕ) : ℕ :=
  (((List.range n).filter fun v => out.getD v 0 = t ∧ v ∉ ts).map fun v => ws.getD v 0).sum

/-- The list-level maximum weight of a non-terminal in `0, …, n - 1`. -/
@[expose] def listMaxWeight (n : ℕ) (ts ws : List ℕ) : ℕ :=
  (((List.range n).filter (· ∉ ts)).map fun v => ws.getD v 0).foldr max 0

/-- `partWeight` of `partitionOf n out` equals `listPartWeight`. -/
theorem partWeight_partitionOf {n : ℕ} {ts ws out : List ℕ} (hout : out.length = n)
    (hlt : ∀ a ∈ out, a < n) (t : Fin n) :
    partWeight (terminalSetOf n ts) (fun v => ws.getD v 0) (partitionOf n out) t =
      listPartWeight n ts ws out (t : ℕ) := by
  unfold partWeight listPartWeight
  have hnd : ((List.range n).filter fun v => out.getD v 0 = (t : ℕ) ∧ v ∉ ts).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_bij (fun v _ => (v : ℕ)) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, partOf, mem_univ, true_and, mem_terminalSetOf] at hv
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨v.2, ?_, hv.right⟩
    rw [← partitionOf_val hout hlt v, hv.left]
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro v hv
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    obtain ⟨hvlt, hveq, hvnot⟩ := hv
    refine ⟨⟨v, hvlt⟩, ?_, rfl⟩
    simp only [mem_filter, partOf, mem_univ, true_and, mem_terminalSetOf]
    exact ⟨Fin.ext ((partitionOf_val hout hlt ⟨v, hvlt⟩).trans hveq), hvnot⟩
  · intro _ _
    rfl

private lemma toFinset_sup_id_eq_foldr_max : ∀ l : List ℕ, l.toFinset.sup id = l.foldr max 0
  | [] => by simp only [List.toFinset_nil, sup_empty, bot_eq_zero, List.foldr_nil]
  | a :: l => by
    simp only [List.toFinset_cons, sup_insert, id_eq, List.foldr_cons]
    rw [← toFinset_sup_id_eq_foldr_max l]

/-- `maxWeight` equals `listMaxWeight`. -/
theorem maxWeight_eq_listMaxWeight (n : ℕ) (ts ws : List ℕ) :
    maxWeight (terminalSetOf n ts) (fun v => ws.getD v 0) = listMaxWeight n ts ws := by
  unfold maxWeight listMaxWeight
  rw [← toFinset_sup_id_eq_foldr_max]
  have heq : ((((List.range n).filter (· ∉ ts)).map fun v => ws.getD v 0).toFinset) =
      (univ.filter fun v : Fin n => v ∉ terminalSetOf n ts).image
        (fun v : Fin n => ws.getD v 0) := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, mem_image, mem_filter, mem_univ, true_and, mem_terminalSetOf]
    constructor
    · rintro ⟨v, ⟨hv, hvnot⟩, rfl⟩
      exact ⟨⟨v, hv⟩, hvnot, rfl⟩
    · rintro ⟨v, hvnot, rfl⟩
      exact ⟨v.1, ⟨v.2, hvnot⟩, rfl⟩
  rw [heq, sup_image]
  rfl

/-- Weighted partition bounds for `partitionOf I.n out` follow from the list-level weight
bounds. -/
theorem weighted_bound_partitionOf (I : WeightedInstance) {out : List ℕ}
    (hout : out.length = I.n) (hlt : ∀ a ∈ out, a < I.n)
    (hwt : ∀ t ∈ I.terminals,
      listPartWeight I.n I.terminals I.weights out t ≤
        I.capacities.getD (I.terminals.idxOf t) 0 +
          listMaxWeight I.n I.terminals I.weights - 1) :
    ∀ t ∈ I.terminalSet,
      partWeight I.terminalSet I.weight (partitionOf I.n out) t ≤
        I.capacity t + maxWeight I.terminalSet I.weight - 1 := by
  intro t ht
  unfold WeightedInstance.terminalSet WeightedInstance.weight WeightedInstance.capacity
  rw [partWeight_partitionOf hout hlt t, maxWeight_eq_listMaxWeight]
  exact hwt t (mem_terminalSetOf.mp ht)

end ListPartitionProperties

end Papers.arxiv_2608_30945

end
