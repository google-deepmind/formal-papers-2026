/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2608_30945.Algorithm.Essential
public import Papers.arxiv_2608_30945.Basic.Network
import Mathlib.Data.List.Count
import Mathlib.Data.List.Range
import Papers.arxiv_2608_30945.Flow.EssentialNetwork

/-!
# Reverse residual reachability and `reachesSink`

Proves that `MaxFlow.search` computes exact directed reachability along positive entries of a
matrix, that `Algorithm.transpose` reverses every arc of a square matrix, and consequently that for
any residual matrix `res` of a flow `f` in `essentialNetwork adj ts v`, the search
`(search (transpose res) (2 * n + 1)).reached` marks precisely the set `Reach` of nodes from which
`s_out` is reachable in the residual graph of `f` (Proposition 3.2, paragraph 3).

## Main results

* `length_transpose`, `isSquare_transpose`, `entry_transpose`: shape and entries of `transpose`.
* `search_reached_iff`: `(MaxFlow.search g s).reached.getD x false = true` iff `x` is reachable
  from `s` along positive entries of `g`.
* `search_transpose_residual_iff`: `(search (transpose res) (2 * n + 1)).reached.getD x false`
  is `true` iff `s_out` is reachable from `x` in the residual graph of `f`.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open Cslib.Algorithms.Lean.MaxFlow MaxFlow

section Transpose

private theorem getD_eq_getElem'' {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- `transpose a` has the same number of rows as `a`. -/
theorem length_transpose (a : List (List ℕ)) : (transpose a).length = a.length := by
  simp only [transpose, List.length_map, List.length_range]

/-- `transpose a` is a square matrix. -/
theorem isSquare_transpose (a : List (List ℕ)) : IsSquare (transpose a) := by
  intro row hrow
  rw [length_transpose]
  simp only [transpose, List.mem_map] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp only [List.length_map, List.length_range]

/-- For `w, u < a.length`, entry `(w, u)` of `transpose a` is entry `(u, w)` of `a`. -/
theorem entry_transpose (a : List (List ℕ)) {w u : ℕ} (hw : w < a.length) (hu : u < a.length) :
    entry (transpose a) w u = entry a u w := by
  have hrow : (transpose a).getD w [] = (List.range a.length).map fun z => entry a z w := by
    dsimp only [transpose]
    rw [getD_eq_getElem'' _ _ _ (by rw [List.length_map, List.length_range]; exact hw),
      List.getElem_map, List.getElem_range]
  dsimp only [entry]
  rw [hrow, getD_eq_getElem'' _ _ _ (by rw [List.length_map, List.length_range]; exact hu),
    List.getElem_map, List.getElem_range]
  rfl

end Transpose

section BFSSearch

/-- Reachability along positive entries of a matrix `g` on nodes `< g.length`. -/
private def MatReach (g : List (List ℕ)) (s x : ℕ) : Prop :=
  Relation.ReflTransGen (fun a b => a < g.length ∧ b < g.length ∧ 0 < entry g a b) s x

private theorem count_set_true {bs : List Bool} {w : ℕ} (hw : w < bs.length)
    (hfalse : bs[w] = false) : (bs.set w true).count true = bs.count true + 1 := by
  induction bs generalizing w with
  | nil => simp only [List.length_nil] at hw; omega
  | cons b rest ih =>
    cases w with
    | zero =>
      simp only [List.getElem_cons_zero] at hfalse
      subst hfalse
      have hne : (false == true) = false := rfl
      simp only [List.set_cons_zero, List.count_cons, beq_self_eq_true, hne,
        Bool.false_eq_true, ↓reduceIte, add_zero]
    | succ w' =>
      simp only [List.length_cons] at hw
      simp only [List.getElem_cons_succ] at hfalse
      simp only [List.set_cons_succ, List.count_cons, ih (by omega) hfalse]
      omega

private theorem getD_set_bool {bs : List Bool} {w x : ℕ} (hw : w < bs.length) (d : Bool) :
    (bs.set w true).getD x d = if x = w then true else bs.getD x d := by
  by_cases hx : x < bs.length
  · have hx' : x < (bs.set w true).length := by rw [List.length_set]; exact hx
    rw [getD_eq_getElem'' _ _ _ hx', getD_eq_getElem'' _ _ _ hx, List.getElem_set]
    by_cases hxw : x = w
    · subst hxw; simp only [↓reduceIte]
    · have hwx : w ≠ x := fun h => hxw h.symm
      simp only [hxw, hwx, ↓reduceIte]
  · have hge : bs.length ≤ x := Nat.le_of_not_lt hx
    have hge' : (bs.set w true).length ≤ x := by rw [List.length_set]; exact hge
    have hxw : x ≠ w := by omega
    simp only [List.getD, List.getElem?_eq_none hge', List.getElem?_eq_none hge, Option.getD_none,
      hxw, ↓reduceIte]

/-- Invariant maintained across rounds of `Search.next g`. -/
private structure SearchInv (g : List (List ℕ)) (s : ℕ) (S : Search) : Prop where
  len : S.reached.length = g.length
  src : S.reached.getD s false = true
  layer_mem : ∀ u ∈ S.layer, u < g.length ∧ S.reached.getD u false = true
  sound : ∀ u < g.length, S.reached.getD u false = true → MatReach g s u
  closed : ∀ u < g.length, S.reached.getD u false = true → u ∉ S.layer →
    ∀ w < g.length, 0 < entry g u w → S.reached.getD w false = true

/-- Invariant maintained across the folds inside a single call to `Search.next g`. -/
private structure FoldInv (g : List (List ℕ)) (s : ℕ) (base acc : Search) : Prop where
  len : acc.reached.length = g.length
  mono : ∀ x, base.reached.getD x false = true → acc.reached.getD x false = true
  newly : ∀ x < g.length, acc.reached.getD x false = true →
    base.reached.getD x false = true ∨ x ∈ acc.layer
  layer_mem : ∀ u ∈ acc.layer, u < g.length ∧ acc.reached.getD u false = true
  sound : ∀ u < g.length, acc.reached.getD u false = true → MatReach g s u
  count_eq : acc.reached.count true = base.reached.count true + acc.layer.length

private def innerStep (g : List (List ℕ)) (u : ℕ) (acc : Search) (w : ℕ) : Search :=
  if !(acc.reached.getD w true) && 0 < entry g u w then
    { reached := acc.reached.set w true, parent := acc.parent.set w u, layer := acc.layer ++ [w] }
  else acc

/-- Positive-condition branch of `innerStep_preserves`: when `w` is unreached and `(u, w)` has
positive entry, marking `w` preserves `FoldInv`, monotonicity, and marks `w` reached. -/
private theorem innerStep_preserves_pos {g : List (List ℕ)} {s u w : ℕ} {base acc : Search}
    (hu : u < g.length) (hu_reach : MatReach g s u) (hw : w < g.length)
    (hinv : FoldInv g s base acc) (hw_un : acc.reached.getD w true = false)
    (hpos : 0 < entry g u w) :
    let acc' : Search :=
      { reached := acc.reached.set w true, parent := acc.parent.set w u, layer := acc.layer ++ [w] }
    FoldInv g s base acc' ∧
      (∀ x, acc.reached.getD x false = true → acc'.reached.getD x false = true) ∧
      acc'.reached.getD w false = true := by
  have hw_len : w < acc.reached.length := hinv.len.symm ▸ hw
  have hw_false : acc.reached[w] = false := by
    rw [getD_eq_getElem'' _ _ _ hw_len] at hw_un; exact hw_un
  have hstep_mono : ∀ x, acc.reached.getD x false = true →
      (acc.reached.set w true).getD x false = true := fun x hx => by
    rw [getD_set_bool hw_len]; split_ifs
    · rfl
    · exact hx
  refine ⟨⟨by rw [List.length_set, hinv.len], fun x hx => hstep_mono x (hinv.mono x hx),
    fun x hx hxr => ?_, fun x hx => ?_, fun x hx hxr => ?_, ?_⟩, hstep_mono,
    by rw [getD_set_bool hw_len, ite_eq_left rfl]⟩
  · rw [getD_set_bool hw_len] at hxr
    by_cases hxw : x = w
    · exact .inr (List.mem_append.mpr (.inr (List.mem_singleton.mpr hxw)))
    · simp only [hxw, ↓reduceIte] at hxr
      exact (hinv.newly x hx hxr).elim .inl fun hl => .inr (List.mem_append.mpr (.inl hl))
  · rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hl | rfl
    · obtain ⟨hxlt, hxr⟩ := hinv.layer_mem x hl; exact ⟨hxlt, hstep_mono x hxr⟩
    · exact ⟨hw, by rw [getD_set_bool hw_len, ite_eq_left rfl]⟩
  · rw [getD_set_bool hw_len] at hxr
    by_cases hxw : x = w
    · subst hxw; exact hu_reach.tail ⟨hu, hw, hpos⟩
    · simp only [hxw, ↓reduceIte] at hxr; exact hinv.sound x hx hxr
  · rw [count_set_true hw_len hw_false, List.length_append, List.length_singleton, hinv.count_eq]
    omega

/-- One step of `innerStep` preserves `FoldInv`, monotonicity of `reached`, and marks `w` if
`entry g u w > 0`. -/
private theorem innerStep_preserves {g : List (List ℕ)} {s u w : ℕ} {base acc : Search}
    (hu : u < g.length) (hu_reach : MatReach g s u) (hw : w < g.length)
    (hinv : FoldInv g s base acc) :
    FoldInv g s base (innerStep g u acc w) ∧
      (∀ x, acc.reached.getD x false = true → (innerStep g u acc w).reached.getD x false = true) ∧
      (0 < entry g u w → (innerStep g u acc w).reached.getD w false = true) := by
  have hw_len : w < acc.reached.length := hinv.len.symm ▸ hw
  unfold innerStep
  by_cases hcond : !(acc.reached.getD w true) && 0 < entry g u w
  · simp only [hcond, ↓reduceIte]
    have hcond' : acc.reached.getD w true = false ∧ 0 < entry g u w := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond; exact hcond
    obtain ⟨h1, h2, h3⟩ := innerStep_preserves_pos hu hu_reach hw hinv hcond'.left hcond'.right
    exact ⟨h1, h2, fun _ => h3⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hinv, fun _ hx => hx, fun hpos => ?_⟩
    rw [getD_eq_getElem'' _ _ _ hw_len]
    by_contra hne
    have hfalse : acc.reached[w] = false := Bool.eq_false_iff.mpr hne
    have htr : (!(acc.reached.getD w true) && 0 < entry g u w) = true := by
      rw [getD_eq_getElem'' _ _ _ hw_len, hfalse]
      simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]; exact hpos
    exact hcond htr

private theorem foldl_innerStep_spec {g : List (List ℕ)} {s u : ℕ} {base : Search}
    (hu : u < g.length) (hu_reach : MatReach g s u) :
    ∀ (ws : List ℕ) (acc : Search), (∀ w ∈ ws, w < g.length) → FoldInv g s base acc →
      let res := ws.foldl (innerStep g u) acc
      FoldInv g s base res ∧
        (∀ x, acc.reached.getD x false = true → res.reached.getD x false = true) ∧
        (∀ w ∈ ws, 0 < entry g u w → res.reached.getD w false = true)
  | [], acc, _, hinv => ⟨hinv, fun _ hx => hx, fun _ hw => by simp only [List.not_mem_nil] at hw⟩
  | w :: ws, acc, hws, hinv => by
    have hw : w < g.length := hws w List.mem_cons_self
    obtain ⟨hinv1, hmono1, hw_done⟩ := innerStep_preserves hu hu_reach hw hinv
    obtain ⟨hinv2, hmono2, hws_done⟩ := foldl_innerStep_spec hu hu_reach ws (innerStep g u acc w)
      (fun x hx => hws x (List.mem_cons_of_mem w hx)) hinv1
    refine ⟨hinv2, fun x hx => hmono2 x (hmono1 x hx), fun y hy hpos => ?_⟩
    rcases List.mem_cons.mp hy with hyw | hy'
    · rw [hyw] at hpos ⊢
      exact hmono2 w (hw_done hpos)
    · exact hws_done y hy' hpos

private theorem foldl_outer_spec {g : List (List ℕ)} {s : ℕ} {base : Search} :
    ∀ (us : List ℕ) (acc : Search),
      (∀ u ∈ us, u < g.length ∧ MatReach g s u) → FoldInv g s base acc →
      let res := us.foldl (fun acc u => (List.range g.length).foldl (innerStep g u) acc) acc
      FoldInv g s base res ∧
        (∀ u ∈ us, ∀ w < g.length, 0 < entry g u w → res.reached.getD w false = true)
  | [], acc, _, hinv => ⟨hinv, fun _ hu => by simp only [List.not_mem_nil] at hu⟩
  | u :: us, acc, hus, hinv => by
    obtain ⟨hu, hu_reach⟩ := hus u List.mem_cons_self
    obtain ⟨hinv1, _, hu_done⟩ := foldl_innerStep_spec hu hu_reach (List.range g.length) acc
      (fun _ hw => List.mem_range.mp hw) hinv
    have hinv_next : FoldInv g s base ((List.range g.length).foldl (innerStep g u) acc) := hinv1
    obtain ⟨hinv2, hus_done⟩ := foldl_outer_spec us _
      (fun x hx => hus x (List.mem_cons_of_mem u hx)) hinv_next
    have hmono_rest : ∀ (vs : List ℕ) (a : Search),
        (∀ v ∈ vs, v < g.length ∧ MatReach g s v) → FoldInv g s base a →
        ∀ x, a.reached.getD x false = true →
          (vs.foldl (fun a v => (List.range g.length).foldl (innerStep g v) a) a).reached.getD x
            false = true := by
      intro vs
      induction vs with
      | nil => intro _ _ _ _ hx; exact hx
      | cons v vs' ihv =>
        intro a hvs ha x hx
        obtain ⟨hv, hvr⟩ := hvs v List.mem_cons_self
        obtain ⟨ha1, hm1, _⟩ := foldl_innerStep_spec hv hvr (List.range g.length) a
          (fun _ hw => List.mem_range.mp hw) ha
        exact ihv _ (fun z hz => hvs z (List.mem_cons_of_mem v hz)) ha1 x (hm1 x hx)
    refine ⟨hinv2, fun y hy w hw hpos => ?_⟩
    rcases List.mem_cons.mp hy with hyu | hy'
    · rw [hyu] at hpos
      exact hmono_rest us _ (fun z hz => hus z (List.mem_cons_of_mem u hz)) hinv_next w
        (hu_done w (List.mem_range.mpr hw) hpos)
    · exact hus_done y hy' w hw hpos

private theorem searchNext_spec {g : List (List ℕ)} {s : ℕ} {S : Search}
    (hinv : SearchInv g s S) :
    SearchInv g s (Search.next g S) ∧
      (Search.next g S).reached.count true =
        S.reached.count true + (Search.next g S).layer.length := by
  let base : Search := { S with layer := [] }
  have hbase : FoldInv g s base base :=
    ⟨hinv.len, fun _ hx => hx, fun _ _ hx => .inl hx,
      fun _ hu => by simp only [base, List.not_mem_nil] at hu, hinv.sound,
      by simp only [base, List.length_nil, add_zero]⟩
  have hus : ∀ u ∈ S.layer, u < g.length ∧ MatReach g s u := fun u hu => by
    obtain ⟨hult, hur⟩ := hinv.layer_mem u hu
    exact ⟨hult, hinv.sound u hult hur⟩
  obtain ⟨hfold, hlayer_done⟩ := foldl_outer_spec S.layer base hus hbase
  have hnext_eq : Search.next g S =
      S.layer.foldl (fun acc u => (List.range g.length).foldl (innerStep g u) acc) base := rfl
  rw [hnext_eq]
  refine ⟨⟨hfold.len, hfold.mono s hinv.src, hfold.layer_mem, hfold.sound,
    fun u hu hur hu_nl w hw hpos => ?_⟩, hfold.count_eq⟩
  have hu_base : S.reached.getD u false = true :=
    (hfold.newly u hu hur).elim id fun h => absurd h hu_nl
  by_cases hmem : u ∈ S.layer
  · exact hlayer_done u hmem w hw hpos
  · exact hfold.mono w (hinv.closed u hu hu_base hmem w hw hpos)

private theorem searchNext_of_layer_nil {g : List (List ℕ)} {S : Search} (h : S.layer = []) :
    Search.next g S = S := by
  cases S with
  | mk reached parent layer =>
    dsimp only at h
    subst h
    rfl

private theorem searchStart_inv (g : List (List ℕ)) {s : ℕ} (hs : s < g.length) :
    SearchInv g s (Search.start g.length s) ∧
      1 ≤ (Search.start g.length s).reached.count true := by
  have hlen : (Search.start g.length s).reached.length = g.length := by
    simp only [Search.start, List.length_map, List.length_range]
  have hget : ∀ u < g.length, (Search.start g.length s).reached.getD u false = (u == s) := by
    intro u hu
    dsimp only [Search.start]
    rw [getD_eq_getElem'' _ _ _ (by rw [List.length_map, List.length_range]; exact hu),
      List.getElem_map, List.getElem_range]
  have hsrc : (Search.start g.length s).reached.getD s false = true := by
    rw [hget s hs, beq_self_eq_true]
  refine ⟨⟨hlen, hsrc, fun u hu => ?_, fun u hu hur => ?_, fun u hu hur hu_nl => ?_⟩, ?_⟩
  · simp only [Search.start, List.mem_singleton] at hu
    subst hu
    exact ⟨hs, hsrc⟩
  · rw [hget u hu, beq_iff_eq] at hur
    subst hur
    exact Relation.ReflTransGen.refl
  · rw [hget u hu, beq_iff_eq] at hur
    subst hur
    exact absurd (List.mem_singleton.mpr rfl) hu_nl
  · refine List.count_pos_iff.mpr ?_
    simp only [Search.start, List.mem_map, List.mem_range, beq_iff_eq]
    exact ⟨s, hs, rfl⟩

private theorem search_iter_spec (g : List (List ℕ)) {s : ℕ} (hs : s < g.length) :
    ∀ d : ℕ,
      let S := (Search.next g)^[d] (Search.start g.length s)
      SearchInv g s S ∧ (S.layer = [] ∨ d + 1 ≤ S.reached.count true)
  | 0 => by
    obtain ⟨hinv, hcnt⟩ := searchStart_inv g hs
    exact ⟨hinv, .inr hcnt⟩
  | d + 1 => by
    obtain ⟨hinv, hprog⟩ := search_iter_spec g hs d
    rw [Function.iterate_succ_apply']
    obtain ⟨hinv', hcnt'⟩ := searchNext_spec hinv
    refine ⟨hinv', ?_⟩
    rcases hprog with hnil | hle
    · rw [searchNext_of_layer_nil hnil]
      exact .inl hnil
    · let S' := Search.next g ((Search.next g)^[d] (Search.start g.length s))
      by_cases hnil' : S'.layer = []
      · exact .inl hnil'
      · have hpos : 1 ≤ S'.layer.length := List.length_pos_of_ne_nil hnil'
        dsimp only [S'] at hpos
        exact .inr (by omega)

/-- `MaxFlow.search g s` marks precisely the nodes reachable from `s` along positive entries of `g`.
-/
theorem search_reached_iff (g : List (List ℕ)) {s x : ℕ} (hs : s < g.length) (hx : x < g.length) :
    (search g s).reached.getD x false = true ↔
      Relation.ReflTransGen (fun a b => a < g.length ∧ b < g.length ∧ 0 < entry g a b) s x := by
  unfold search
  obtain ⟨hinv, hprog⟩ := search_iter_spec g hs g.length
  have hnil : ((Search.next g)^[g.length] (Search.start g.length s)).layer = [] := by
    rcases hprog with hnil | hle
    · exact hnil
    · have hbound : ((Search.next g)^[g.length] (Search.start g.length s)).reached.count true ≤
          g.length :=
        (List.count_le_length (a := true) (l := _)).trans_eq hinv.len
      omega
  constructor
  · exact hinv.sound x hx
  · intro hreach
    induction hreach with
    | refl => exact hinv.src
    | tail _ hstep ih =>
      obtain ⟨ha, hb, hpos⟩ := hstep
      exact hinv.closed _ ha (ih ha) (by rw [hnil]; exact List.not_mem_nil) _ hb hpos

end BFSSearch

section ReachesSink

private theorem reflTransGen_swap {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen (fun x y => r y x) a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep ih

/-- Translates a path in `transpose res` (reversed) into residual reachability for `f`. -/
private theorem resReach_of_transpose_rev {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {s t : Fin (essentialNetwork adj ts v).length}
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    {res : List (List ℕ)} (hlen : res.length = (essentialNetwork adj ts v).length)
    (hres_eq : ∀ u w : Fin (essentialNetwork adj ts v).length, entry res u w = f.resCap u w)
    {a b : ℕ} (hr : Relation.ReflTransGen (fun u w =>
      w < (transpose res).length ∧ u < (transpose res).length ∧
        0 < entry (transpose res) w u) a b)
    (ha : a < (essentialNetwork adj ts v).length) (hb : b < (essentialNetwork adj ts v).length) :
    Relation.ReflTransGen (fun u w => 0 < f.resCap u w) ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hN : (transpose res).length = (essentialNetwork adj ts v).length := by
    rw [length_transpose, hlen]
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨hc', hb', hpos⟩ := hstep
    have hb_lt : _ < (essentialNetwork adj ts v).length := hN ▸ hb'
    rw [entry_transpose res (hlen.symm ▸ hN ▸ hc') (hlen.symm ▸ hb_lt)] at hpos
    exact (ih hb_lt).tail (by rw [← hres_eq ⟨_, hb_lt⟩ ⟨_, hb⟩]; exact hpos)

/-- Translates reversed residual reachability for `f` into reachability in `transpose res`. -/
private theorem transpose_reach_of_resReach_rev {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {s t : Fin (essentialNetwork adj ts v).length}
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    {res : List (List ℕ)} (hlen : res.length = (essentialNetwork adj ts v).length)
    (hres_eq : ∀ u w : Fin (essentialNetwork adj ts v).length, entry res u w = f.resCap u w)
    {a b : Fin (essentialNetwork adj ts v).length}
    (hr : Relation.ReflTransGen (fun u w => 0 < f.resCap w u) a b) :
    Relation.ReflTransGen
      (fun u w => u < (transpose res).length ∧ w < (transpose res).length ∧
        0 < entry (transpose res) u w) a b := by
  have hN : (transpose res).length = (essentialNetwork adj ts v).length := by
    rw [length_transpose, hlen]
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hstep ih =>
    refine ih.tail ⟨hN.symm ▸ c.isLt, hN.symm ▸ d.isLt, ?_⟩
    rw [entry_transpose res (hlen.symm ▸ c.isLt) (hlen.symm ▸ d.isLt), hres_eq d c]
    exact hstep

/-- For any residual matrix `res` of a flow `f` in `essentialNetwork adj ts v`, the search on
`transpose res` from `s_out = 2n + 1` marks precisely the nodes from which `s_out` is reachable in
the residual graph of `f`. -/
theorem search_transpose_residual_iff {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {s t : Fin (essentialNetwork adj ts v).length} (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    {res : List (List ℕ)} (hlen : res.length = (essentialNetwork adj ts v).length)
    (hres : ∀ u w : Fin (essentialNetwork adj ts v).length,
      entry res u w + f u w = entry (essentialNetwork adj ts v) u w + f w u)
    (x : Fin (essentialNetwork adj ts v).length) :
    (search (transpose res) (2 * adj.length + 1)).reached.getD x false = true ↔
      Relation.ReflTransGen (fun a b => 0 < f.resCap a b) x t := by
  have hN : (transpose res).length = (essentialNetwork adj ts v).length := by
    rw [length_transpose, hlen]
  have ht_lt : 2 * adj.length + 1 < (transpose res).length := by
    rw [hN, length_essentialNetwork]; omega
  rw [search_reached_iff (transpose res) ht_lt (hN.symm ▸ x.isLt)]
  have hres_eq : ∀ u w : Fin (essentialNetwork adj ts v).length,
      entry res u w = f.resCap u w := fun u w => by
    have heq := hres u w; have hcap := f.le_cap u w
    dsimp only [Network.Flow.resCap, MaxFlow.network] at hcap ⊢; omega
  constructor
  · intro hreach
    have h := resReach_of_transpose_rev hlen hres_eq (reflTransGen_swap hreach) x.isLt (hN ▸ ht_lt)
    have hteq : (⟨2 * adj.length + 1, hN ▸ ht_lt⟩ : Fin (essentialNetwork adj ts v).length) = t :=
      Fin.ext ht.symm
    exact hteq ▸ h
  · intro hreach
    have h := transpose_reach_of_resReach_rev hlen hres_eq (reflTransGen_swap hreach)
    rwa [ht] at h

end ReachesSink

end Papers.arxiv_2608_30945.Algorithm

end
