/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Unweighted.Hall
import Mathlib.Data.List.Chain
import Papers.arxiv_2608_30945.Bridge.Iso
import Papers.arxiv_2608_30945.Cuts.Essential
import Papers.arxiv_2608_30945.Unweighted.PathFamily
import Papers.arxiv_2608_30945.Unweighted.Removal

/-!
# Essentiality survives rounding (Lemma 5.7)

Formalization of Lemma 5.7 of Section 5.2 of arXiv:2608.30945v1:

* `lemma_5_7`: for an inclusion-minimal Hall-deficient set `S ⊆ T`, every terminal `t ∈ T \ S`
  essential for a non-terminal `v ∈ (V \ T) \ PT(G, S)` remains essential in `G ∖ (S ∪ PT(G, S))`
  with terminal set `T \ S`.

The proof follows the paper's two-stage argument: first replacing `S` by `PT(G, S)` in the
intermediate instance `(H, (T \ S) ∪ PT(G, S))` (truncating disjoint paths at their first visit
to `PT(G, S)` and restricting the tightest minimum cut), and then removing the temporary terminals
of `PT(G, S)` one at a time.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Path truncation at `PT(G, S)` -/

/-- Truncate a list at its first element satisfying `P` (inclusive). -/
private def truncateAt (P : V → Prop) [DecidablePred P] : List V → List V
  | [] => []
  | x :: xs => if P x then [x] else x :: truncateAt P xs

private theorem truncateAt_prefix (P : V → Prop) [DecidablePred P] (l : List V) :
    truncateAt P l <+: l := by
  induction l with
  | nil => exact List.prefix_rfl
  | cons x xs ih =>
    unfold truncateAt
    by_cases hx : P x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]; exact ⟨xs, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩

private theorem truncateAt_eq_self_of_forall_not (P : V → Prop) [DecidablePred P] {l : List V}
    (h : ∀ x ∈ l, ¬ P x) : truncateAt P l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold truncateAt
    rw [ite_eq_right_of_eq_false _ _ (eq_false (h x List.mem_cons_self)),
      ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem truncateAt_head? (P : V → Prop) [DecidablePred P] {l : List V} {v : V}
    (hh : l.head? = some v) : (truncateAt P l).head? = some v := by
  cases l with
  | nil => simp only [List.head?_nil] at hh; cases hh
  | cons x xs =>
    unfold truncateAt
    by_cases hx : P x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]; exact hh
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]; exact hh

private theorem truncateAt_not_mem_dropLast (P : V → Prop) [DecidablePred P] (l : List V) :
    ∀ x ∈ (truncateAt P l).dropLast, ¬ P x := by
  induction l with
  | nil => intro _ hx; simp only [truncateAt, List.dropLast_nil, List.not_mem_nil] at hx
  | cons a as ih =>
    unfold truncateAt
    by_cases ha : P a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
      intro _ hx; simp only [List.dropLast_singleton, List.not_mem_nil] at hx
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
      cases htr : truncateAt P as with
      | nil => intro _ hx; simp only [List.dropLast_singleton, List.not_mem_nil] at hx
      | cons b bs =>
        intro x hx
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.mem_cons] at hx
        exact hx.elim (fun h => h ▸ ha) (fun h => ih x (htr ▸ h))

private theorem truncateAt_getLast?_of_exists (P : V → Prop) [DecidablePred P] {l : List V}
    (hex : ∃ x ∈ l, P x) : ∃ w, (truncateAt P l).getLast? = some w ∧ P w := by
  induction l with
  | nil => obtain ⟨_, hx, _⟩ := hex; cases hx
  | cons a as ih =>
    unfold truncateAt
    by_cases ha : P a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]; exact ⟨a, rfl, ha⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
      have hex' : ∃ x ∈ as, P x := by
        obtain ⟨x, hx, hPx⟩ := hex
        rw [List.mem_cons] at hx
        exact hx.elim (fun h => absurd (h ▸ hPx) ha) (fun h => ⟨x, h, hPx⟩)
      obtain ⟨w, hw_last, hPw⟩ := ih hex'
      refine ⟨w, ?_, hPw⟩
      rw [List.getLast?_cons_of_ne_nil (ne_nil_of_getLast?_eq_some hw_last)]
      exact hw_last

/-! ### Intermediate instance `(H, T_H)` -/

/-- The intermediate graph `H` in the proof of Lemma 5.7: `G ∖ S` with all outgoing edges of
`PT(G, S)` deleted. -/
private def roundIntermediateGraph (G : Digraph V) (T S : Finset V) :
    Digraph {y // y ∉ (S : Set V)} where
  Adj a b := G.Adj a.1 b.1 ∧ a.1 ∉ preTerminals G T S

/-- The intermediate terminal set `T_H = (T \ S) ∪ PT(G, S)` on `{y // y ∉ (S : Set V)}`. -/
private noncomputable def roundIntermediateTerminals [Fintype V] [DecidableEq V]
    (G : Digraph V) (T S : Finset V) : Finset {y // y ∉ (S : Set V)} :=
  letI := Classical.decPred fun x : {y // y ∉ (S : Set V)} =>
    x.1 ∈ T ∨ x.1 ∈ preTerminals G T S
  Finset.univ.filter fun x => x.1 ∈ T ∨ x.1 ∈ preTerminals G T S

private theorem mem_roundIntermediateTerminals [Fintype V] [DecidableEq V]
    {G : Digraph V} {T S : Finset V} {x : {y // y ∉ (S : Set V)}} :
    x ∈ roundIntermediateTerminals G T S ↔ x.1 ∈ T ∨ x.1 ∈ preTerminals G T S := by
  simp only [roundIntermediateTerminals, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Lift a vertex list avoiding `X` to `{y // y ∉ X}`. -/
private def liftListAvoid {X : Set V} (l : List V) (hl : ∀ x ∈ l, x ∉ X) :
    List {y // y ∉ X} :=
  l.pmap (fun x hx => ⟨x, hx⟩) hl

private theorem liftListAvoid_map_val {X : Set V} (l : List V) (hl : ∀ x ∈ l, x ∉ X) :
    (liftListAvoid l hl).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [liftListAvoid, List.pmap_cons, List.map_cons]
    exact congrArg (a :: ·) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

private theorem mem_liftListAvoid_iff {X : Set V} {l : List V} {hl : ∀ x ∈ l, x ∉ X}
    {x : {y // y ∉ X}} : x ∈ liftListAvoid l hl ↔ x.1 ∈ l := by
  simp only [liftListAvoid, List.mem_pmap]
  exact ⟨fun ⟨_, ha, hax⟩ => hax ▸ ha, fun hx => ⟨x.1, hx, Subtype.ext rfl⟩⟩

private theorem liftListAvoid_nodup {X : Set V} {l : List V} {hl : ∀ x ∈ l, x ∉ X}
    (hnd : l.Nodup) : (liftListAvoid l hl).Nodup :=
  List.Nodup.of_map Subtype.val (by rw [liftListAvoid_map_val]; exact hnd)

private theorem liftListAvoid_head? {X : Set V} {l : List V} {hl : ∀ x ∈ l, x ∉ X}
    {v : {y // y ∉ X}} (hh : l.head? = some v.1) : (liftListAvoid l hl).head? = some v := by
  cases l with
  | nil => simp only [List.head?_nil] at hh; cases hh
  | cons a as =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [liftListAvoid, List.pmap_cons, List.head?_cons, Option.some.injEq]
    exact Subtype.ext hh

private theorem liftListAvoid_getLast? {X : Set V} {l : List V} {hl : ∀ x ∈ l, x ∉ X}
    {u : {y // y ∉ X}} (hlst : l.getLast? = some u.1) :
    (liftListAvoid l hl).getLast? = some u := by
  have h1 : (liftListAvoid l hl).getLast?.map Subtype.val = some u.1 := by
    rw [← List.getLast?_map, liftListAvoid_map_val]; exact hlst
  cases h : (liftListAvoid l hl).getLast? with
  | none => rw [h] at h1; cases h1
  | some w =>
    rw [h, Option.map_some, Option.some.injEq] at h1
    exact congrArg some (Subtype.ext h1)

private theorem liftListAvoid_dropLast {X : Set V} {l : List V} {hl : ∀ x ∈ l, x ∉ X}
    {x : {y // y ∉ X}} (hx : x ∈ (liftListAvoid l hl).dropLast) : x.1 ∈ l.dropLast := by
  have hmap : ((liftListAvoid l hl).dropLast).map Subtype.val = l.dropLast := by
    rw [List.map_dropLast, liftListAvoid_map_val]
  rw [← hmap]
  exact List.mem_map_of_mem hx

private theorem prefix_dropLast_subset {l₁ l₂ : List V} (hpref : l₁ <+: l₂) :
    ∀ x ∈ l₁.dropLast, x ∈ l₂.dropLast := by
  obtain ⟨r, rfl⟩ := hpref
  cases r with
  | nil => simp only [List.append_nil]; exact fun _ h => h
  | cons a as =>
    intro x hx
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil a as)]
    exact List.mem_append_left _ (List.dropLast_subset l₁ hx)

/-- Every consecutive pair `(a, b)` in a list `l` satisfies `a ∈ l.dropLast`. -/
private theorem fst_mem_dropLast_of_mem_zip_tail {l : List V} {e : V × V}
    (he : e ∈ l.zip l.tail) : e.1 ∈ l.dropLast := by
  induction l with
  | nil => simp only [List.tail_nil, List.zip_nil_right, List.not_mem_nil] at he
  | cons a as ih =>
    cases as with
    | nil => simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil] at he
    | cons b bs =>
      rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.mem_cons]
      exact he.elim (fun h => Or.inl (congrArg Prod.fst h)) (fun h => Or.inr (ih h))

/-- Endpoint properties of `truncateAt (· ∈ PT(G, S)) p` for a terminal path `p`. -/
private theorem truncate_terminalPath_last {G : Digraph V} {T S : Finset V}
    [DecidablePred (· ∈ preTerminals G T S)]
    (hSsub : S ⊆ T) {v u : V} {p : List V} (hvT : v ∉ T) (hp : IsTerminalPath G T v u p) :
    ∃ w, (truncateAt (· ∈ preTerminals G T S) p).getLast? = some w ∧
      w ∉ (S : Set V) ∧ (w ∈ T ∨ w ∈ preTerminals G T S) := by
  by_cases hex : ∃ x ∈ p, x ∈ preTerminals G T S
  · obtain ⟨w, hw_last, hwPT⟩ := truncateAt_getLast?_of_exists _ hex
    exact ⟨w, hw_last, fun hwS => hwPT.left (hSsub hwS), Or.inr hwPT⟩
  · have hqeq : truncateAt (· ∈ preTerminals G T S) p = p :=
      truncateAt_eq_self_of_forall_not _ fun x hx hPT => hex ⟨x, hx, hPT⟩
    have hu_not_S : u ∉ (S : Set V) := by
      intro huS
      have hpen_PT : p.dropLast.getLast (hp.dropLast_ne_nil hvT) ∈ preTerminals G T S :=
        ⟨hp.penultimate_not_mem hvT, u, huS, hp.penultimate_adj hvT⟩
      exact hex ⟨_, List.dropLast_subset p (List.getLast_mem (hp.dropLast_ne_nil hvT)), hpen_PT⟩
    exact ⟨u, by rw [hqeq]; exact hp.getLast?_eq, hu_not_S, Or.inl hp.mem_terminals⟩

/-- Mapping consecutive pairs of `l` along `f` equals consecutive pairs of `l.map f`. -/
private theorem map_zip_tail {α β : Type*} (f : α → β) (l : List α) :
    (l.zip l.tail).map (fun p => (f p.1, f p.2)) = (l.map f).zip (l.map f).tail := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons]
      exact congrArg ((f a, f b) :: ·) ih

/-- Truncating a terminal path from `v` in `(G, T)` at its first vertex in `PT(G, S)` produces a
terminal path in `(H, T_H)` whose vertices are a subset of the original path. -/
private theorem truncate_terminalPath_to_intermediate [Fintype V] [DecidableEq V]
    {G : Digraph V} {T S : Finset V} (hSsub : S ⊆ T)
    {v : {y // y ∉ (S : Set V)}} (hvT : v.1 ∉ T) {u : V} {p : List V}
    (hp : IsTerminalPath G T v.1 u p) :
    ∃ (w : {y // y ∉ (S : Set V)}) (q : List {y // y ∉ (S : Set V)}),
      IsTerminalPath (roundIntermediateGraph G T S) (roundIntermediateTerminals G T S) v w q ∧
      ∀ x ∈ q, x.1 ∈ p := by
  classical
  let qraw := truncateAt (· ∈ preTerminals G T S) p
  have hpref : qraw <+: p := truncateAt_prefix _ p
  have hchainG : qraw.IsChain G.Adj := by
    obtain ⟨r, hr⟩ := hpref; exact (hr ▸ hp.isChain).left_of_append
  have hdl_not_PT : ∀ x ∈ qraw.dropLast, x ∉ preTerminals G T S :=
    truncateAt_not_mem_dropLast _ p
  have hdl_not_T : ∀ x ∈ qraw.dropLast, x ∉ T := fun x hx =>
    hp.not_mem_terminals_dropLast x (prefix_dropLast_subset hpref x hx)
  obtain ⟨w, hw_last, hw_not_S, hw_term⟩ := truncate_terminalPath_last hSsub hvT hp
  have hqne : qraw ≠ [] := ne_nil_of_getLast?_eq_some hw_last
  have havoid_S : ∀ x ∈ qraw, x ∉ (S : Set V) := by
    intro x hx
    have hsplit : qraw.dropLast ++ [w] = qraw := by
      rw [← (List.getLast_eq_iff_getLast?_eq_some hqne).mpr hw_last]
      exact List.dropLast_append_getLast hqne
    rw [← hsplit, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (fun hxdl hxS => hdl_not_T x hxdl (hSsub hxS)) (fun hEq => hEq ▸ hw_not_S)
  let q := liftListAvoid qraw havoid_S
  have hchainH : q.IsChain (roundIntermediateGraph G T S).Adj := by
    rw [Digraph.isChain_iff_forall_mem_zip_tail]
    intro e he
    have he_map : (e.1.val, e.2.val) ∈ qraw.zip qraw.tail := by
      have hzip : (q.zip q.tail).map (fun p => (p.1.val, p.2.val)) = qraw.zip qraw.tail := by
        rw [map_zip_tail Subtype.val q, liftListAvoid_map_val]
      rw [← hzip]
      exact List.mem_map_of_mem he
    exact ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hchainG) _ he_map,
      hdl_not_PT _ (fst_mem_dropLast_of_mem_zip_tail he_map)⟩
  refine ⟨⟨w, hw_not_S⟩, q, ⟨mem_roundIntermediateTerminals.mpr hw_term,
    ⟨liftListAvoid_nodup (hp.nodup.sublist hpref.sublist),
      liftListAvoid_head? (truncateAt_head? _ hp.head?_eq),
      liftListAvoid_getLast? hw_last, hchainH⟩, ?_⟩,
    fun x hx => hpref.subset (mem_liftListAvoid_iff.mp hx)⟩
  intro x hx hxTH
  have hxdl : x.1 ∈ qraw.dropLast := liftListAvoid_dropLast hx
  exact (mem_roundIntermediateTerminals.mp hxTH).elim (hdl_not_T x.1 hxdl) (hdl_not_PT x.1 hxdl)

/-- First inequality of Lemma 5.7: `κ_G(v) ≤ κ_H(v)` in the intermediate instance `(H, T_H)`. -/
private theorem terminalConnectivity_le_intermediate [Fintype V] [DecidableEq V]
    {G : Digraph V} {T S : Finset V} (hSsub : S ⊆ T)
    {v : {y // y ∉ (S : Set V)}} (hvT : v.1 ∉ T) (hvPT : v.1 ∉ preTerminals G T S) :
    terminalConnectivity G T v.1 ≤
      terminalConnectivity (roundIntermediateGraph G T S) (roundIntermediateTerminals G T S) v := by
  obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity G T v.1
  have hex : ∀ i, ∃ (w : {y // y ∉ (S : Set V)}) (q : List {y // y ∉ (S : Set V)}),
      IsTerminalPath (roundIntermediateGraph G T S) (roundIntermediateTerminals G T S) v w q ∧
      ∀ x ∈ q, x.1 ∈ P i := fun i => by
    obtain ⟨u, hu⟩ := hP.isTerminalPath i
    exact truncate_terminalPath_to_intermediate hSsub hvT hu
  choose W Q hQ hsub using hex
  have hv_not_TH : v ∉ roundIntermediateTerminals G T S := fun h =>
    (mem_roundIntermediateTerminals.mp h).elim hvT hvPT
  have hQdisj : IsDisjointTerminalPaths (roundIntermediateGraph G T S)
      (roundIntermediateTerminals G T S) v Q := by
    refine ⟨fun i => ⟨W i, hQ i⟩, ?_, ?_⟩
    · intro i j hij heq
      rw [(hQ i).getLast?_eq, (hQ j).getLast?_eq, Option.some.injEq] at heq
      have hWv : W i = v := Subtype.ext
        (hP.eq_of_mem hij (W i).1 (hsub i _ (hQ i).mem_end) (hsub j _ (heq ▸ (hQ j).mem_end)))
      exact hv_not_TH (hWv ▸ (hQ i).mem_terminals)
    · intro i j hij x hxi hxj
      exact Subtype.ext (hP.eq_of_mem hij x.1 (hsub i x hxi) (hsub j x hxj))
  exact hQdisj.le_terminalConnectivity

/-- Restricting the tightest minimum cut `C` of `(G, T)` to `{y // y ∉ S}` yields a valid cut
separating `v` from `T_H` in `H` of the same size. -/
private theorem cut_intermediate_separates [Fintype V] [DecidableEq V]
    {G : Digraph V} {T S : Finset V} (hS : IsMinimalHallDeficient G T S)
    {v : {y // y ∉ (S : Set V)}} (hvT : v.1 ∉ T) (hvPT : v.1 ∉ preTerminals G T S) :
    let C := tightestMinCut G T v.1
    let CH : Cut {y // y ∉ (S : Set V)} :=
      ⟨C.L.subtype (· ∉ (S : Set V)), C.S.subtype (· ∉ (S : Set V)), C.R.subtype (· ∉ (S : Set V))⟩
    CH.Separates (roundIntermediateGraph G T S) (roundIntermediateTerminals G T S) v ∧
      CH.size = C.size := by
  have hC := (tightestMinCut_isMinCut G T hvT).left
  have hS_sub_L : ∀ s ∈ S, s ∈ (tightestMinCut G T v.1).L := by
    intro s hs
    have hnot_ess : ¬ IsEssential G T s v.1 := lemma_4_7 G T S hS hs hvT hvPT
    have hs_not_S : s ∉ (tightestMinCut G T v.1).S := fun h =>
      hnot_ess ((lemma_3_1 G T hvT (hS.subset hs)).mpr h)
    have hs_not_R : s ∉ (tightestMinCut G T v.1).R :=
      Finset.disjoint_left.mp hC.disjoint_T_R (hS.subset hs)
    exact hC.mem_L_iff.mpr ⟨hs_not_S, hs_not_R⟩
  have hPT_not_R : ∀ p ∈ preTerminals G T S, p ∉ (tightestMinCut G T v.1).R :=
    fun p ⟨_, s, hs, hps⟩ hpR => hC.no_edge p hpR s (hS_sub_L s hs) hps
  refine ⟨⟨?_, ?_, ?_, ?_, Finset.mem_subtype.mpr hC.mem_R, ?_, ?_⟩, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hL hS' =>
      Finset.disjoint_left.mp hC.disjoint_LS (Finset.mem_subtype.mp hL) (Finset.mem_subtype.mp hS')
  · exact Finset.disjoint_left.mpr fun _ hL hR =>
      Finset.disjoint_left.mp hC.disjoint_LR (Finset.mem_subtype.mp hL) (Finset.mem_subtype.mp hR)
  · exact Finset.disjoint_left.mpr fun _ hS' hR =>
      Finset.disjoint_left.mp hC.disjoint_SR (Finset.mem_subtype.mp hS') (Finset.mem_subtype.mp hR)
  · intro x
    rcases hC.cover x.1 with hL | hS' | hR
    · exact Or.inl (Finset.mem_subtype.mpr hL)
    · exact Or.inr (Or.inl (Finset.mem_subtype.mpr hS'))
    · exact Or.inr (Or.inr (Finset.mem_subtype.mpr hR))
  · refine Finset.disjoint_left.mpr fun x hxT hxR => ?_
    have hxR' : x.1 ∈ (tightestMinCut G T v.1).R := Finset.mem_subtype.mp hxR
    exact (mem_roundIntermediateTerminals.mp hxT).elim
      (fun h => Finset.disjoint_left.mp hC.disjoint_T_R h hxR') (fun h => hPT_not_R x.1 h hxR')
  · intro x hxR y hyL hxy
    exact hC.no_edge x.1 (Finset.mem_subtype.mp hxR) y.1 (Finset.mem_subtype.mp hyL) hxy.left
  · have hmap : ((tightestMinCut G T v.1).S.subtype (· ∉ (S : Set V))).map
        ⟨Subtype.val, Subtype.val_injective⟩ = (tightestMinCut G T v.1).S := by
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, hEq⟩ => hEq ▸ hx,
        fun hx => ⟨x, fun hxS => Finset.disjoint_left.mp hC.disjoint_LS (hS_sub_L x hxS) hx, hx,
          rfl⟩⟩
    calc
      ((tightestMinCut G T v.1).S.subtype (· ∉ (S : Set V))).card
          = (((tightestMinCut G T v.1).S.subtype (· ∉ (S : Set V))).map
              ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
      _ = (tightestMinCut G T v.1).S.card := by rw [hmap]

/-- First step of Lemma 5.7: `t` remains essential for `v` in the intermediate instance
`(H, T_H)`. -/
private theorem isEssential_intermediate [Fintype V] [DecidableEq V]
    {G : Digraph V} {T S : Finset V} (hS : IsMinimalHallDeficient G T S)
    {t v : {y // y ∉ (S : Set V)}} (hvPT : v.1 ∉ preTerminals G T S)
    (hess : IsEssential G T t.1 v.1) :
    IsEssential (roundIntermediateGraph G T S) (roundIntermediateTerminals G T S) t v := by
  have hCmin := tightestMinCut_isMinCut G T hess.not_mem
  obtain ⟨hCH_sep, hCH_size⟩ := cut_intermediate_separates hS hess.not_mem hvPT
  have hle : terminalConnectivity (roundIntermediateGraph G T S)
      (roundIntermediateTerminals G T S) v ≤ terminalConnectivity G T v.1 := by
    calc
      terminalConnectivity (roundIntermediateGraph G T S) (roundIntermediateTerminals G T S) v
          ≤ _ := terminalConnectivity_le_cut_size hCH_sep
      _ = (tightestMinCut G T v.1).size := hCH_size
      _ = terminalConnectivity G T v.1 := hCmin.right
  have hge := terminalConnectivity_le_intermediate hS.subset hess.not_mem hvPT
  have hCH_min : Cut.IsMinCut
      ⟨(tightestMinCut G T v.1).L.subtype (· ∉ (S : Set V)),
       (tightestMinCut G T v.1).S.subtype (· ∉ (S : Set V)),
       (tightestMinCut G T v.1).R.subtype (· ∉ (S : Set V))⟩
      (roundIntermediateGraph G T S) (roundIntermediateTerminals G T S) v :=
    ⟨hCH_sep, by rw [hCH_size, hCmin.right]; exact le_antisymm hge hle⟩
  have ht_in_S := Finset.mem_subtype.mpr ((lemma_3_1 G T hess.not_mem hess.mem).mp hess)
  exact isEssential_of_mem_minCut_S (mem_roundIntermediateTerminals.mpr (Or.inl hess.mem))
    hCH_min ht_in_S

/-! ### Removing temporary terminals and passing to `deleteSet` -/

/-- The graph `J` with all arcs incident to `U` removed (in-place vertex-set removal). -/
private def removeSet {W : Type*} (J : Digraph W) (U : Finset W) : Digraph W where
  Adj a b := J.Adj a b ∧ a ∉ U ∧ b ∉ U

/-- Iteratively removing a finset `U ⊆ T` of terminals distinct from `t` preserves essentiality
of `t` for `v` (repeated application of Lemma 4.1). -/
private theorem isEssential_removeSet [Finite V] [DecidableEq V]
    {J : Digraph V} {T U : Finset V} {t v : V}
    (hUsub : U ⊆ T) (htU : t ∉ U) (hess : IsEssential J T t v) :
    IsEssential (removeSet J U) (T \ U) t v := by
  induction U using Finset.induction with
  | empty =>
    have hJ : removeSet J ∅ = J := by
      ext a b; simp only [removeSet, Finset.notMem_empty, not_false_eq_true, and_self, and_true]
    rw [hJ, Finset.sdiff_empty]
    exact hess
  | @insert x U hxU ih =>
    have hsub' : U ⊆ T := fun y hy => hUsub (Finset.mem_insert_of_mem hy)
    have htU' : t ∉ U := fun h => htU (Finset.mem_insert_of_mem h)
    have hne : x ≠ t := fun h => htU (h ▸ Finset.mem_insert_self x U)
    have hx_sdiff : x ∈ T \ U :=
      Finset.mem_sdiff.mpr ⟨hUsub (Finset.mem_insert_self x U), hxU⟩
    have hstep := lemma_4_1 (removeSet J U) (T \ U) hx_sdiff hne (ih hsub' htU')
    have hG : removeSet J (insert x U) = removeVertex (removeSet J U) x := by
      ext a b; simp only [removeSet, removeVertex, Finset.mem_insert, not_or]; tauto
    have hT : T \ insert x U = (T \ U).erase x := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]; tauto
    rw [hG, hT]
    exact hstep

/-- Every vertex of a path in `removeSet J U` starting outside `U` avoids `U`. -/
private theorem avoid_U_of_removeSet {W : Type*} {J : Digraph W} {U : Finset W} {v : W}
    {p : List W} (hvU : v ∉ U) (hhead : p.head? = some v)
    (hchain : p.IsChain (removeSet J U).Adj) : ∀ x ∈ p, x ∉ U := by
  intro x hx
  cases p with
  | nil => cases hx
  | cons a as =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    cases as with
    | nil => rw [List.mem_singleton] at hx; exact hx ▸ hhead ▸ hvU
    | cons b bs =>
      rw [List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact hhead ▸ hvU
      · have hchain' := Digraph.isChain_iff_forall_mem_zip_tail.mp hchain
        obtain ⟨y, hy⟩ : ∃ y, (y, x) ∈ (a :: b :: bs).zip (a :: b :: bs).tail := by
          clear hchain hchain' hhead hvU
          induction bs generalizing a b with
          | nil =>
            rw [List.mem_singleton] at htail
            exact ⟨a, by simp only [htail, List.tail_cons, List.zip_cons_cons, List.mem_cons,
              true_or]⟩
          | cons c cs ih =>
            rw [List.mem_cons] at htail
            rcases htail with rfl | hrest
            · exact ⟨a, by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, true_or]⟩
            · obtain ⟨y, hy⟩ := ih b c hrest
              exact ⟨y, List.mem_cons_of_mem _ hy⟩
        exact (hchain' (y, x) hy).right.right

/-- Transporting a disjoint terminal-path family from `deleteSet J U` to `removeSet J U`. -/
private theorem terminalConnectivity_deleteSet_le_removeSet {W : Type*} [DecidableEq W]
    (J : Digraph W) (T U : Finset W) (v : {y // y ∉ (U : Set W)}) :
    terminalConnectivity (deleteSet J (U : Set W)) ((T \ U).subtype (· ∉ (U : Set W))) v ≤
      terminalConnectivity (removeSet J U) (T \ U) v.1 := by
  obtain ⟨Q, hQ⟩ := exists_isDisjointTerminalPaths_terminalConnectivity
    (deleteSet J (U : Set W)) ((T \ U).subtype (· ∉ (U : Set W))) v
  refine (IsDisjointTerminalPaths.le_terminalConnectivity (P := fun i => (Q i).map Subtype.val)
    ⟨fun i => ?_, ?_, ?_⟩)
  · obtain ⟨u, huT, ⟨hnd, hh, hl, hch⟩, hav⟩ := hQ.isTerminalPath i
    refine ⟨u.1, Finset.mem_subtype.mp huT, ⟨hnd.map Subtype.val_injective,
      by rw [List.head?_map, hh]; rfl, by rw [List.getLast?_map, hl]; rfl,
      by rw [List.isChain_map]; exact hch.imp fun a b hab => ⟨hab, a.2, b.2⟩⟩, ?_⟩
    intro x hx hxT
    rw [← List.map_dropLast, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hav y hy (Finset.mem_subtype.mpr hxT)
  · intro i j hij heq
    apply hQ.ends_ne hij
    rw [List.getLast?_map, List.getLast?_map] at heq
    cases hi : (Q i).getLast? with
    | none =>
      cases hj : (Q j).getLast? with
      | none => rfl
      | some _ => rw [hi, hj] at heq; cases heq
    | some _ =>
      cases hj : (Q j).getLast? with
      | none => rw [hi, hj] at heq; cases heq
      | some _ =>
        rw [hi, hj, Option.map_some, Option.map_some] at heq
        exact congrArg some (Subtype.ext (Option.some.inj heq))
  · intro i j hij x hxi hxj
    obtain ⟨yi, hyi, rfl⟩ := List.mem_map.mp hxi
    obtain ⟨yj, hyj, hyeq⟩ := List.mem_map.mp hxj
    exact congrArg Subtype.val (hQ.eq_of_mem hij yi hyi (Subtype.ext hyeq.symm ▸ hyj))

/-- Transporting a disjoint terminal-path family from `removeSet J U` to `deleteSet J U`. -/
private theorem terminalConnectivity_removeSet_le_deleteSet {W : Type*} [DecidableEq W]
    (J : Digraph W) (T U : Finset W) (v : {y // y ∉ (U : Set W)}) :
    terminalConnectivity (removeSet J U) (T \ U) v.1 ≤
      terminalConnectivity (deleteSet J (U : Set W)) ((T \ U).subtype (· ∉ (U : Set W))) v := by
  obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity (removeSet J U) (T \ U) v.1
  have hav : ∀ i, ∀ x ∈ P i, x ∉ (U : Set W) := fun i => by
    obtain ⟨_, hp⟩ := hP.isTerminalPath i
    exact avoid_U_of_removeSet v.2 hp.head?_eq hp.isChain
  let Q : Fin _ → List {y // y ∉ (U : Set W)} := fun i => liftListAvoid (P i) (hav i)
  refine (IsDisjointTerminalPaths.le_terminalConnectivity (P := Q) ⟨fun i => ?_, ?_, ?_⟩)
  · obtain ⟨u, huT, ⟨hnd, hh, hl, hch⟩, havT⟩ := hP.isTerminalPath i
    have hu_not_U : u ∉ (U : Set W) := (Finset.mem_sdiff.mp huT).right
    refine ⟨⟨u, hu_not_U⟩, Finset.mem_subtype.mpr huT,
      ⟨liftListAvoid_nodup hnd, liftListAvoid_head? hh, liftListAvoid_getLast? hl, ?_⟩, ?_⟩
    · exact List.isChain_pmap_of_isChain (S := (deleteSet J (U : Set W)).Adj)
        (f := fun x hx => (⟨x, hx⟩ : {y // y ∉ (U : Set W)}))
        (fun _ _ _ _ h => h.left) hch (hav i)
    · intro x hx hxT
      exact havT x.1 (liftListAvoid_dropLast hx) (Finset.mem_subtype.mp hxT)
  · intro i j hij heq
    apply hP.ends_ne hij
    have hi : (Q i).getLast?.map Subtype.val = (P i).getLast? := by
      rw [← List.getLast?_map, liftListAvoid_map_val]
    have hj : (Q j).getLast?.map Subtype.val = (P j).getLast? := by
      rw [← List.getLast?_map, liftListAvoid_map_val]
    rw [← hi, ← hj, heq]
  · intro i j hij x hxi hxj
    exact Subtype.ext (hP.eq_of_mem hij x.1
      (mem_liftListAvoid_iff.mp hxi) (mem_liftListAvoid_iff.mp hxj))

/-- Essentiality in `deleteSet J (U : Set W)` coincides with essentiality in `removeSet J U`. -/
private theorem isEssential_deleteSet_iff_removeSet {W : Type*} [DecidableEq W]
    (J : Digraph W) (T U : Finset W) {t v : {y // y ∉ (U : Set W)}} :
    IsEssential (deleteSet J (U : Set W)) ((T \ U).subtype (· ∉ (U : Set W))) t v ↔
      IsEssential (removeSet J U) (T \ U) t.1 v.1 := by
  have h1 : terminalConnectivity (deleteSet J (U : Set W))
      ((T \ U).subtype (· ∉ (U : Set W))) v =
      terminalConnectivity (removeSet J U) (T \ U) v.1 :=
    le_antisymm (terminalConnectivity_deleteSet_le_removeSet J T U v)
      (terminalConnectivity_removeSet_le_deleteSet J T U v)
  have h2 : terminalConnectivity (removeVertex (deleteSet J (U : Set W)) t)
      (((T \ U).subtype (· ∉ (U : Set W))).erase t) v =
      terminalConnectivity (removeVertex (removeSet J U) t.1) ((T \ U).erase t.1) v.1 := by
    have hrmG : removeVertex (deleteSet J (U : Set W)) t =
        deleteSet (removeVertex J t.1) (U : Set W) := by
      ext a b; simp only [removeVertex, deleteSet, ne_eq, Subtype.ext_iff]
    have hrmT : ((T \ U).subtype (· ∉ (U : Set W))).erase t =
        ((T.erase t.1) \ U).subtype (· ∉ (U : Set W)) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_subtype, Finset.mem_sdiff, ne_eq,
        Subtype.ext_iff]; tauto
    have hrmG' : removeVertex (removeSet J U) t.1 = removeSet (removeVertex J t.1) U := by
      ext a b; simp only [removeVertex, removeSet]; tauto
    have hrmT' : (T \ U).erase t.1 = (T.erase t.1) \ U := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
    rw [hrmG, hrmT, hrmG', hrmT']
    exact le_antisymm (terminalConnectivity_deleteSet_le_removeSet _ _ U v)
      (terminalConnectivity_removeSet_le_deleteSet _ _ U v)
  constructor
  · intro hess
    refine ⟨fun hv => hess.not_mem (Finset.mem_subtype.mpr hv), Finset.mem_subtype.mp hess.mem, ?_⟩
    rw [← h1, ← h2]; exact hess.connectivity_eq
  · intro hess
    refine ⟨fun hv => hess.not_mem (Finset.mem_subtype.mp hv), Finset.mem_subtype.mpr hess.mem, ?_⟩
    rw [h1, h2]; exact hess.connectivity_eq

/-- Graph isomorphism identifying `H ∖ PT_H` with `G ∖ (S ∪ PT(G, S))`. -/
private def roundIntermediateDeleteIso [Fintype V] [DecidableEq V]
    (G : Digraph V) (T S : Finset V) [DecidablePred (· ∈ preTerminals G T S)] :
    (deleteSet (roundIntermediateGraph G T S)
      ((Finset.univ.filter fun x : {y // y ∉ (S : Set V)} =>
        x.val ∈ preTerminals G T S : Finset {y // y ∉ (S : Set V)}) :
        Set {y // y ∉ (S : Set V)})).Iso
      (deleteSet G ((S : Set V) ∪ preTerminals G T S)) where
  toFun x := ⟨x.val.val, fun h => h.elim x.val.property (fun hpt =>
    x.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩))⟩
  invFun x := ⟨⟨x.val, fun h => x.property (Or.inl h)⟩,
    fun h => x.property (Or.inr (Finset.mem_filter.mp h).right)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a _} := by
    have haPT : a.val.val ∉ preTerminals G T S := fun h =>
      a.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [deleteSet, roundIntermediateGraph, Equiv.coe_fn_mk, haPT,
      not_false_eq_true, and_true]

/-- `roundIntermediateDeleteIso` maps `(T_H \ PT_H)` onto `(T \ S)` inside `G ∖ (S ∪ PT(G, S))`. -/
private theorem roundIntermediateDeleteIso_map_terminals [Fintype V] [DecidableEq V]
    (G : Digraph V) (T S : Finset V)
    [DecidablePred (· ∈ preTerminals G T S)]
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))] :
    let PTH : Finset {y // y ∉ (S : Set V)} :=
      Finset.univ.filter fun x => x.val ∈ preTerminals G T S
    ((roundIntermediateTerminals G T S \ PTH).subtype (· ∉ (PTH : Set {y // y ∉ (S : Set V)}))).map
      (roundIntermediateDeleteIso G T S).toEquiv.toEmbedding =
      (T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S)) := by
  intro PTH
  ext x
  simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_sdiff, PTH, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_roundIntermediateTerminals]
  constructor
  · rintro ⟨a, ⟨haT | haPT, haNot⟩, rfl⟩
    · exact ⟨haT, a.val.property⟩
    · exact absurd haPT haNot
  · rintro ⟨hxT, _⟩
    exact ⟨(roundIntermediateDeleteIso G T S).symm x, ⟨Or.inl hxT, fun h => x.property (Or.inr h)⟩,
      (roundIntermediateDeleteIso G T S).apply_symm_apply x⟩

/-- **Lemma 5.7** (Section 5.2, Essentiality survives rounding):
Let `S ⊆ T` be inclusion-minimal subject to `|S| > |PT(G, S)|`. If a terminal `t ∈ T \ S` is
essential for a non-terminal `v ∈ (V \ T) \ PT(G, S)` in `G`, then `t` remains essential for `v`
in `G ∖ (S ∪ PT(G, S))` with terminal set `T \ S`. -/
theorem lemma_5_7 [Finite V] [DecidableEq V] (G : Digraph V) (T S : Finset V)
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))]
    (hS : IsMinimalHallDeficient G T S)
    {t v : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)}}
    (hess : IsEssential G T t.1 v.1) :
    IsEssential (deleteSet G ((S : Set V) ∪ preTerminals G T S))
      ((T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S))) t v := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let H := roundIntermediateGraph G T S
  let TH := roundIntermediateTerminals G T S
  let tH : {y // y ∉ (S : Set V)} := ⟨t.1, fun h => t.2 (Or.inl h)⟩
  let vH : {y // y ∉ (S : Set V)} := ⟨v.1, fun h => v.2 (Or.inl h)⟩
  have hvPT : v.1 ∉ preTerminals G T S := fun h => v.2 (Or.inr h)
  have htPT : t.1 ∉ preTerminals G T S := fun h => t.2 (Or.inr h)
  let PTH : Finset {y // y ∉ (S : Set V)} :=
    Finset.univ.filter fun x => x.1 ∈ preTerminals G T S
  have hPTH_sub : PTH ⊆ TH := fun x hx =>
    mem_roundIntermediateTerminals.mpr (Or.inr (Finset.mem_filter.mp hx).right)
  have htH_not_PT : tH ∉ PTH := fun h => htPT (Finset.mem_filter.mp h).right
  have hvH_not_PT : vH ∉ PTH := fun h => hvPT (Finset.mem_filter.mp h).right
  have hess_rm : IsEssential (removeSet H PTH) (TH \ PTH) tH vH :=
    isEssential_removeSet hPTH_sub htH_not_PT (isEssential_intermediate hS hvPT hess)
  have hess_ds : IsEssential (deleteSet H (PTH : Set {y // y ∉ (S : Set V)}))
      ((TH \ PTH).subtype (· ∉ (PTH : Set {y // y ∉ (S : Set V)})))
      ⟨tH, htH_not_PT⟩ ⟨vH, hvH_not_PT⟩ :=
    (isEssential_deleteSet_iff_removeSet H TH PTH).mpr hess_rm
  have hmap := (isEssential_map_iff (roundIntermediateDeleteIso G T S)
    ((TH \ PTH).subtype (· ∉ (PTH : Set {y // y ∉ (S : Set V)})))
    ⟨tH, htH_not_PT⟩ ⟨vH, hvH_not_PT⟩).mpr hess_ds
  rw [roundIntermediateDeleteIso_map_terminals G T S] at hmap
  exact hmap

end Papers.arxiv_2608_30945

end
