/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Cuts.Basic
import CslibFrontier.Algorithms.Lean.MaxFlow.Menger

/-!
# Menger's theorem for terminal connectivity (Lemma 2.4)

Derives Lemma 2.4 of Section 2 from cslib-frontier's set-to-set directed Menger theorem
(`Cslib.Algorithms.Lean.MaxFlow.exists_vertexDisjoint_eq_isSeparator`): for every non-terminal
vertex `v ∉ T`, the terminal connectivity `κ_G(v)` equals the minimum size of a cut separating `v`
from `T`.

## Main results

* `lemma_2_4`: Menger's theorem for terminal connectivity and cuts separating `v` from `T`.
* `exists_minCut`: existence of a minimum cut separating `v` from `T`.
* `isMinCut_iff_forall_le`: characterization of minimum cuts by minimality of separator size.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-- Every reflexive-transitive reachability witness yields a simple directed path. -/
private theorem exists_isDipath_of_reflTransGen {H : Digraph V} {u v : V}
    (h : Relation.ReflTransGen H.Adj u v) : ∃ p, H.IsDipath u v p := by
  classical
  refine Relation.ReflTransGen.head_induction_on h
    ⟨[v], List.nodup_singleton v, rfl, rfl, List.isChain_singleton v⟩ ?_
  intro a b hab _ ih
  obtain ⟨p, hnd, hhead, hlast, hchain⟩ := ih
  by_cases ha : a ∈ p
  · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha
    have hnd₂ : (a :: p₂).Nodup := (List.nodup_append.mp hnd).right.left
    have hlast₂ : (a :: p₂).getLast? = some v := by
      rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a p₂)] at hlast
    have hchain₂ : (a :: p₂).IsChain H.Adj := (List.isChain_append.mp hchain).right.left
    exact ⟨a :: p₂, hnd₂, rfl, hlast₂, hchain₂⟩
  · rcases p with _ | ⟨x, xs⟩
    · simp only [List.head?_nil, reduceCtorEq] at hhead
    · have hxb : x = b := Option.some.inj hhead
      refine ⟨a :: x :: xs, List.nodup_cons.mpr ⟨ha, hnd⟩, rfl, ?_,
        List.isChain_cons_cons.mpr ⟨hxb ▸ hab, hchain⟩⟩
      simpa only [List.getLast?_cons_cons] using hlast

/-- Truncate a directed path ending in `T` at its first vertex in `T`. -/
private theorem truncate_to_first_terminal {G : Digraph V} {T : Finset V} :
    ∀ {p : List V} {a b : V}, G.IsDipath a b p → b ∈ T →
      ∃ t ∈ T, ∃ q : List V, G.IsDipath a t q ∧ (∀ x ∈ q.dropLast, x ∉ T) ∧ ∀ x ∈ q, x ∈ p
  | [], _, _, hp, _ => by
    simp only [Digraph.IsDipath, List.head?_nil, reduceCtorEq, false_and, and_false] at hp
  | [x], a, b, ⟨_, hhead, hlast, _⟩, hb => by
    have hxa : x = a := Option.some.inj hhead
    have hxb : x = b := Option.some.inj hlast
    exact ⟨x, hxb ▸ hb, [x], ⟨List.nodup_singleton x, by simp only [List.head?_cons, hxa], rfl,
      List.isChain_singleton x⟩,
      fun _ hx => by simp only [List.dropLast_singleton, List.not_mem_nil] at hx, fun _ hx => hx⟩
  | x :: y :: rest, a, b, ⟨hnd, hhead, hlast, hchain⟩, hb => by
    classical
    have hxa : x = a := Option.some.inj hhead
    by_cases hxT : x ∈ T
    · exact ⟨x, hxT, [x], ⟨List.nodup_singleton x, by simp only [List.head?_cons, hxa], rfl,
        List.isChain_singleton x⟩,
        fun _ hx => by simp only [List.dropLast_singleton, List.not_mem_nil] at hx,
        fun z hz => by rw [List.mem_singleton] at hz; exact hz ▸ List.mem_cons_self⟩
    · obtain ⟨hx_not_mem, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.isChain_cons_cons] at hchain
      have hlast' : (y :: rest).getLast? = some b := by
        simpa only [List.getLast?_cons_cons] using hlast
      obtain ⟨t, htT, q, ⟨hqnd, hqhead, hqlast, hqchain⟩, hqdrop, hqsub⟩ :=
        truncate_to_first_terminal (p := y :: rest) ⟨hnd', rfl, hlast', hchain.right⟩ hb
      rcases q with _ | ⟨q₀, qs⟩
      · simp only [List.head?_nil, reduceCtorEq] at hqhead
      · have hq₀y : q₀ = y := Option.some.inj hqhead
        refine ⟨t, htT, x :: q₀ :: qs, ⟨List.nodup_cons.mpr ⟨fun hx => hx_not_mem (hqsub x hx),
          hqnd⟩, by simp only [List.head?_cons, hxa],
          by simpa only [List.getLast?_cons_cons] using hqlast,
          List.isChain_cons_cons.mpr ⟨hq₀y ▸ hchain.left, hqchain⟩⟩, ?_, ?_⟩
        · intro z hz
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil q₀ qs), List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hxT
          · exact hqdrop z hz'
        · intro z hz
          rw [List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (hqsub z hz')

/-- No directed path in `removeVertex G v` starting away from `v` contains `v`. -/
private theorem not_mem_of_isDipath_removeVertex {G : Digraph V} {v : V} :
    ∀ {p : List V} {a b : V}, (removeVertex G v).IsDipath a b p → a ≠ v → v ∉ p
  | [], _, _, hp, _ => by
    simp only [Digraph.IsDipath, List.head?_nil, reduceCtorEq, false_and, and_false] at hp
  | [x], a, _, ⟨_, hhead, _, _⟩, hav => by
    have hxa : x = a := Option.some.inj hhead
    intro hv
    rw [List.mem_singleton] at hv
    exact hav (hxa.symm.trans hv.symm)
  | x :: y :: rest, a, b, ⟨hnd, _, hlast, hchain⟩, _ => by
    rw [List.isChain_cons_cons] at hchain
    have hxv : x ≠ v := hchain.left.right.left
    have hyv : y ≠ v := hchain.left.right.right
    have hlast' : (y :: rest).getLast? = some b := by
      simpa only [List.getLast?_cons_cons] using hlast
    have hrest : v ∉ y :: rest :=
      not_mem_of_isDipath_removeVertex ⟨(List.nodup_cons.mp hnd).right, rfl, hlast', hchain.right⟩
        hyv
    intro hv
    rw [List.mem_cons] at hv
    rcases hv with hEq | hmem
    · exact hxv hEq.symm
    · exact hrest hmem

/-- Prepend `v` to a truncated path from an out-neighbor of `v` to `T` in `removeVertex G v`. -/
private theorem isTerminalPath_cons_of_removeVertex {G : Digraph V} {T : Finset V}
    {v a b : V} {q : List V} (hv : v ∉ T) (hva : G.Adj v a) (hav : a ≠ v) (hb : b ∈ T)
    (hq : (removeVertex G v).IsDipath a b q) :
    ∃ t, ∃ p : List V, IsTerminalPath G T v t p ∧ ∀ x ∈ p, x = v ∨ x ∈ q := by
  have hvq : v ∉ q := not_mem_of_isDipath_removeVertex hq hav
  have hqG : G.IsDipath a b q :=
    ⟨hq.left, hq.right.left, hq.right.right.left, hq.right.right.right.imp fun _ _ h => h.left⟩
  obtain ⟨t, htT, q', ⟨hq'nd, hq'head, hq'last, hq'chain⟩, hq'drop, hq'sub⟩ :=
    truncate_to_first_terminal hqG hb
  rcases q' with _ | ⟨q₀, qs⟩
  · simp only [List.head?_nil, reduceCtorEq] at hq'head
  · have hq₀a : q₀ = a := Option.some.inj hq'head
    refine ⟨t, v :: q₀ :: qs, ⟨htT, ⟨List.nodup_cons.mpr ⟨fun hv' => hvq (hq'sub v hv'), hq'nd⟩,
      rfl, by simpa only [List.getLast?_cons_cons] using hq'last,
      List.isChain_cons_cons.mpr ⟨hq₀a ▸ hva, hq'chain⟩⟩, ?_⟩, ?_⟩
    · intro x hx
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil q₀ qs), List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hv
      · exact hq'drop x hx'
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (hq'sub x hx')

/-- Every vertex on a dipath in `fun a b => G.Adj a b ∧ b ∉ Y` starting outside `Y` avoids `Y`. -/
private theorem not_mem_of_isDipath_avoiding {G : Digraph V} {Y : Finset V} :
    ∀ {p : List V} {a b : V},
      (Digraph.mk fun x y => G.Adj x y ∧ y ∉ Y).IsDipath a b p → a ∉ Y → ∀ x ∈ p, x ∉ Y
  | [], _, _, hp, _, _, _ => by
    simp only [Digraph.IsDipath, List.head?_nil, reduceCtorEq, false_and, and_false] at hp
  | [x], a, _, ⟨_, hhead, _, _⟩, haY, z, hz => by
    have hxa : x = a := Option.some.inj hhead
    rw [List.mem_singleton] at hz
    exact hz ▸ hxa ▸ haY
  | x :: y :: rest, a, b, ⟨hnd, hhead, hlast, hchain⟩, haY, z, hz => by
    have hxa : x = a := Option.some.inj hhead
    rw [List.isChain_cons_cons] at hchain
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hxa ▸ haY
    · have hlast' : (y :: rest).getLast? = some b := by
        simpa only [List.getLast?_cons_cons] using hlast
      exact not_mem_of_isDipath_avoiding
        ⟨(List.nodup_cons.mp hnd).right, rfl, hlast', hchain.right⟩ hchain.left.right z hz'

/-- No terminal is reachable from `v` avoiding an `N⁺(v)`–`T` separator `Y` in
`removeVertex G v`. -/
private theorem not_reachable_terminal_avoiding {G : Digraph V} {T Y : Finset V} {v t : V}
    (hv : v ∉ T) (hvY : v ∉ Y) (htT : t ∈ T)
    (hsep : (removeVertex G v).IsSeparator {u | G.Adj v u ∧ u ≠ v} ↑T ↑Y)
    (hreach : Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∉ Y) v t) : False := by
  let H : Digraph V := ⟨fun a b => G.Adj a b ∧ b ∉ Y⟩
  obtain ⟨p, hp⟩ := exists_isDipath_of_reflTransGen (H := H) hreach
  have hpY : ∀ x ∈ p, x ∉ Y := not_mem_of_isDipath_avoiding hp hvY
  obtain ⟨hpnd, hphead, hplast, hpchain⟩ := hp
  rcases p with _ | ⟨x, xs⟩
  · simp only [List.head?_nil, reduceCtorEq] at hphead
  · have hxv : x = v := Option.some.inj hphead
    subst hxv
    rcases xs with _ | ⟨a, rest⟩
    · have hvt : x = t := Option.some.inj hplast
      exact hv (hvt ▸ htT)
    · obtain ⟨hx_not_mem, hnd'⟩ := List.nodup_cons.mp hpnd
      rw [List.isChain_cons_cons] at hpchain
      have hax : a ≠ x := fun h => hx_not_mem (h ▸ List.mem_cons_self)
      have hchain' : (a :: rest).IsChain (removeVertex G x).Adj := by
        rw [Digraph.isChain_iff_forall_mem_zip_tail]
        intro e he
        obtain ⟨h1, h2⟩ := List.of_mem_zip he
        have h2m : e.2 ∈ a :: rest := List.mem_of_mem_tail h2
        have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hpchain.right) e he
        exact ⟨hadj.left, fun h => hx_not_mem (h ▸ h1), fun h => hx_not_mem (h ▸ h2m)⟩
      have hlast' : (a :: rest).getLast? = some t := by
        simpa only [List.getLast?_cons_cons] using hplast
      obtain ⟨y, hy, hyY⟩ :=
        hsep ⟨hpchain.left.left, hax⟩ (Finset.mem_coe.mpr htT) (a :: rest)
          ⟨hnd', rfl, hlast', hchain'⟩
      exact hpY y (List.mem_cons_of_mem x hy) (Finset.mem_coe.mp hyY)

/-- Build a cut separating `v` from `T` with separator `Y` from an `N⁺(v)`–`T` separator `Y` in
`removeVertex G v` that avoids `v`. -/
private theorem cut_of_separator [Finite V] {G : Digraph V} {T Y : Finset V} {v : V}
    (hv : v ∉ T) (hvY : v ∉ Y)
    (hsep : (removeVertex G v).IsSeparator {u | G.Adj v u ∧ u ≠ v} ↑T ↑Y) :
    ∃ C : Cut V, C.Separates G T v ∧ C.size = Y.card := by
  classical
  have := Fintype.ofFinite V
  let H : Digraph V := ⟨fun a b => G.Adj a b ∧ b ∉ Y⟩
  let R : Finset V := Finset.univ.filter fun x => Relation.ReflTransGen H.Adj v x
  let C : Cut V := ⟨Finset.univ \ (R ∪ Y), Y, R⟩
  have hdisj_YR : Disjoint Y R := by
    refine Finset.disjoint_right.mpr fun x hx => ?_
    obtain ⟨p, hp⟩ := exists_isDipath_of_reflTransGen (H := H) (Finset.mem_filter.mp hx).right
    exact not_mem_of_isDipath_avoiding hp hvY x (List.mem_of_getLast? hp.right.right.left)
  have hdisj_TR : Disjoint T R :=
    Finset.disjoint_left.mpr fun t htT htR =>
      not_reachable_terminal_avoiding hv hvY htT hsep (Finset.mem_filter.mp htR).right
  refine ⟨C, ⟨?_, ?_, hdisj_YR, ?_, ?_, hdisj_TR, ?_⟩, rfl⟩
  · exact Finset.disjoint_left.mpr fun _ hx hxY =>
      (Finset.mem_sdiff.mp hx).right (Finset.mem_union_right R hxY)
  · exact Finset.disjoint_left.mpr fun _ hx hxR =>
      (Finset.mem_sdiff.mp hx).right (Finset.mem_union_left Y hxR)
  · intro x
    by_cases hxR : x ∈ R
    · exact Or.inr (Or.inr hxR)
    · by_cases hxY : x ∈ Y
      · exact Or.inr (Or.inl hxY)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          by simp only [Finset.mem_union, hxR, hxY, or_self, not_false_eq_true]⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩
  · intro x hxR y hyL hxy
    have hyRY : y ∉ R ∪ Y := (Finset.mem_sdiff.mp hyL).right
    have hyR : y ∉ R := fun h => hyRY (Finset.mem_union_left Y h)
    have hyY : y ∉ Y := fun h => hyRY (Finset.mem_union_right R h)
    have hreach_y : Relation.ReflTransGen H.Adj v y :=
      Relation.ReflTransGen.tail (Finset.mem_filter.mp hxR).right ⟨hxy, hyY⟩
    exact hyR (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hreach_y⟩)

/-- **Lemma 2.4** (Menger's theorem, Section 2): for every non-terminal vertex `v ∉ T`, the
terminal connectivity `κ_G(v)` equals the minimum size of a cut separating `v` from `T`. That is,
some cut separating `v` from `T` has size `κ_G(v)`, and every cut separating `v` from `T` has size
at least `κ_G(v)`. -/
theorem lemma_2_4 [Finite V] (G : Digraph V) (T : Finset V) {v : V} (hv : v ∉ T) :
    (∃ C : Cut V, C.Separates G T v ∧ C.size = terminalConnectivity G T v) ∧
      ∀ C : Cut V, C.Separates G T v → terminalConnectivity G T v ≤ C.size := by
  classical
  let A : Set V := {u | G.Adj v u ∧ u ≠ v}
  obtain ⟨m, Q, hQ, hQdisj, Y, hYsep, hYm⟩ :=
    Cslib.Algorithms.Lean.MaxFlow.exists_vertexDisjoint_eq_isSeparator (removeVertex G v) A ↑T
  have hP_ex : ∀ i : Fin m, ∃ t, ∃ p : List V,
      IsTerminalPath G T v t p ∧ ∀ x ∈ p, x = v ∨ x ∈ Q i := fun i => by
    obtain ⟨a, ha, b, hb, hQi⟩ := hQ i
    exact isTerminalPath_cons_of_removeVertex hv ha.left ha.right (Finset.mem_coe.mp hb) hQi
  choose t P hP hPsub using hP_ex
  have hPdisj : IsDisjointTerminalPaths G T v P := by
    refine ⟨fun i => ⟨t i, hP i⟩, fun i j hij hlast => ?_, fun i j hij x hxi hxj => ?_⟩
    · have hti_eq : t i = t j :=
        Option.some.inj ((hP i).getLast?_eq.symm.trans (hlast.trans (hP j).getLast?_eq))
      have hmem_i : t i ∈ Q i := (hPsub i (t i) (hP i).mem_end).resolve_left
        fun h => hv (h ▸ (hP i).mem_terminals)
      have hmem_j : t i ∈ Q j := (hPsub j (t i) (hti_eq ▸ (hP j).mem_end)).resolve_left
        fun h => hv (h ▸ (hP i).mem_terminals)
      exact hQdisj hij hmem_i hmem_j
    · by_contra hxv
      exact hQdisj hij ((hPsub i x hxi).resolve_left hxv) ((hPsub j x hxj).resolve_left hxv)
  have hm_le : m ≤ terminalConnectivity G T v := hPdisj.le_terminalConnectivity
  have hvY : v ∉ Y := by
    intro hvmem
    have hsep' : (removeVertex G v).IsSeparator A ↑T ↑(Y.erase v) := by
      intro a ha b hb p hp
      obtain ⟨y, hyp, hyY⟩ := hYsep ha hb p hp
      have hyv : y ≠ v := fun h => not_mem_of_isDipath_removeVertex hp ha.right (h ▸ hyp)
      exact ⟨y, hyp, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyv, Finset.mem_coe.mp hyY⟩)⟩
    have hle := Digraph.card_le_card_of_disjoint_of_isSeparator hQ hQdisj hsep'
    have hcard : (Y.erase v).card = Y.card - 1 := Finset.card_erase_of_mem hvmem
    have hpos : 0 < Y.card := Finset.card_pos.mpr ⟨v, hvmem⟩
    omega
  obtain ⟨C, hCsep, hCsize⟩ := cut_of_separator hv hvY hYsep
  have hle_m : terminalConnectivity G T v ≤ m := by
    calc terminalConnectivity G T v ≤ C.size := terminalConnectivity_le_cut_size hCsep
      _ = Y.card := hCsize
      _ = m := hYm
  have hκ_eq : terminalConnectivity G T v = m := le_antisymm hle_m hm_le
  exact ⟨⟨C, hCsep, hCsize.trans (hYm.trans hκ_eq.symm)⟩,
    fun C' hC' => terminalConnectivity_le_cut_size hC'⟩

/-- Every non-terminal vertex `v ∉ T` admits a minimum cut separating `v` from `T`. -/
theorem exists_minCut [Finite V] (G : Digraph V) (T : Finset V) {v : V} (hv : v ∉ T) :
    ∃ C : Cut V, C.IsMinCut G T v :=
  (lemma_2_4 G T hv).left

/-- For `v ∉ T`, a cut is a minimum cut (size `κ_G(v)`) if and only if it separates `v` from `T`
and has minimum size among all cuts separating `v` from `T`. -/
theorem isMinCut_iff_forall_le [Finite V] {G : Digraph V} {T : Finset V} {v : V}
    (hv : v ∉ T) {C : Cut V} :
    C.IsMinCut G T v ↔ C.Separates G T v ∧ ∀ C' : Cut V, C'.Separates G T v → C.size ≤ C'.size := by
  constructor
  · rintro ⟨hCsep, hCsize⟩
    exact ⟨hCsep, fun C' hC' => hCsize.symm ▸ (lemma_2_4 G T hv).right C' hC'⟩
  · rintro ⟨hCsep, hmin⟩
    obtain ⟨C₀, hC₀sep, hC₀size⟩ := (lemma_2_4 G T hv).left
    have h1 : terminalConnectivity G T v ≤ C.size := (lemma_2_4 G T hv).right C hCsep
    have h2 : C.size ≤ terminalConnectivity G T v := hC₀size ▸ hmin C₀ hC₀sep
    exact ⟨hCsep, le_antisymm h2 h1⟩

end Papers.arxiv_2608_30945

end
