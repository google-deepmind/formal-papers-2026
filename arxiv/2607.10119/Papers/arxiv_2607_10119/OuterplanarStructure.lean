module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Blocks
import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian

/-!
# Removing an outerplanar ear

An induced cycle attached along its closing edge is the third extension in the structural
decomposition of Section 2.1.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph

variable {V W : Type*}

/-- An induced cycle whose interior vertices have no neighbors outside the cycle. -/
structure OuterplanarCycleEar (G : SimpleGraph V) where
  /-- The length of the cycle minus three. -/
  lengthOffset : ℕ
  /-- The induced embedding of the cycle into the graph. -/
  embed : cycleGraph (lengthOffset + 3) ↪g G
  neighbors_mem {i : Fin (lengthOffset + 3)} (h0 : i ≠ 0)
    (hlast : i ≠ Fin.last (lengthOffset + 2)) {v : V} :
    G.Adj (embed i) v → v ∈ Set.range embed

/-- Vertices of the ear other than the endpoints of the closing edge. -/
@[expose] def OuterplanarCycleEar.interior {G : SimpleGraph V} (e : OuterplanarCycleEar G) :
    Set V :=
  {v | ∃ i, i ≠ 0 ∧ i ≠ Fin.last (e.lengthOffset + 2) ∧ e.embed i = v}

/-- A graph isomorphism transports the ear and its attachment vertices. -/
def OuterplanarCycleEar.map {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (e : OuterplanarCycleEar G) : OuterplanarCycleEar H where
  lengthOffset := e.lengthOffset
  embed := f.toEmbedding.comp e.embed
  neighbors_mem {i} h0 hl {v} h := by
    have hh : G.Adj (e.embed i) (f.symm v) := by
      apply f.map_rel_iff.mp
      rw [f.apply_symm_apply]
      exact h
    obtain ⟨j, hj⟩ := e.neighbors_mem h0 hl hh
    exact ⟨j, by
      change f (e.embed j) = _
      rw [hj, f.apply_symm_apply]⟩

/-- The shortest interval spanned by a nontrivial edge in a non-crossing
Hamiltonian ordering is an induced cycle ear. Its interior avoids vertex zero. -/
theorem exists_cycleEar_of_noncrossingInterval {m : ℕ} {G : SimpleGraph (Fin m)}
    (hm : 3 ≤ m) (hNI : G.IsNoncrossingInterval)
    (hclose : G.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) :
    ∃ e : OuterplanarCycleEar G, (⟨0, by omega⟩ : Fin m) ∉ e.interior := by
  classical
  let edges : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun ij ↦ ij.1.val + 2 ≤ ij.2.val ∧ G.Adj ij.1 ij.2
  have hEdge : edges.Nonempty := ⟨(⟨0, by omega⟩, ⟨m - 1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 + 2 ≤ m - 1; omega, hclose⟩⟩
  obtain ⟨⟨a,b⟩, hab, hleast⟩ :=
    Finset.exists_min_image edges (fun ij ↦ ij.2.val - ij.1.val) hEdge
  obtain ⟨hg, he⟩ := (Finset.mem_filter.mp hab).2
  change a.val + 2 ≤ b.val at hg
  change G.Adj a b at he
  let n := b.val - a.val - 2
  have hspan : n + 3 = b.val - a.val + 1 := by
    dsimp only [n]
    omega
  have hroom : a.val + (n + 3) ≤ m := by omega
  let emb : Fin (n + 3) ↪ Fin m :=
    (finSubintervalOrderEmb hroom).toEmbedding
  have hval (i : Fin (n + 3)) : (emb i).val = a.val + i.val := rfl
  have hfirst : emb 0 = a := Fin.ext (by simp only [hval, Fin.val_zero, add_zero])
  have hlast : emb (Fin.last (n + 2)) = b := Fin.ext (by
    rw [hval, Fin.val_last]
    omega)
  let J := G.comap emb
  have hJroot : J.Adj 0 (Fin.last (n + 2)) := by
    change G.Adj (emb 0) (emb (Fin.last (n + 2)))
    simpa only [hfirst, hlast] using he
  have hJch : J.IsChordlessInterval := by
    intro i j hsep hnot hAdj
    have hG : G.Adj (emb i) (emb j) := hAdj
    have hmem : (emb i, emb j) ∈ edges := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp only [hval]; omega, hG⟩
    have hmin := hleast (emb i, emb j) hmem
    simp only [hval] at hmin
    exact hnot (by omega)
  have hJ : J = cycleGraph (n + 3) :=
    (hNI.comap_finSubinterval (by omega) hroom).eq_cycleGraph_of_isChordlessInterval
      (by omega) hJch hJroot
  have hNoCross {i : Fin (n + 3)} (hi : i ≠ 0) (hj : i ≠ Fin.last (n + 2))
      {v : Fin m} (hav : G.Adj (emb i) v) : v ∈ Set.range emb := by
    have hpos : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    have hs : i.val ≠ n + 2 := fun h ↦ hj (Fin.ext h)
    have hbetween : a < emb i ∧ emb i < b := by
      simp only [Fin.lt_def, hval]
      omega
    have hbounds : a ≤ v ∧ v ≤ b := by
      by_contra hnb
      have hout : v < a ∨ b < v := by
        simpa only [not_and_or, not_le] using hnb
      exact hNI.hasNoncrossingEdges.not_adj_of_chord he hout hbetween hav.symm
    have ha : a.val ≤ v.val := hbounds.1
    have hb : v.val ≤ b.val := hbounds.2
    let j : Fin (n + 3) := ⟨v.val - a.val, by omega⟩
    exact ⟨j, Fin.ext (by rw [hval]; exact Nat.add_sub_of_le ha)⟩
  let e : OuterplanarCycleEar G :=
    { lengthOffset := n
      embed := { toEmbedding := emb, map_rel_iff' := by
                   intro i j
                   change J.Adj i j ↔ (cycleGraph (n + 3)).Adj i j
                   rw [hJ] }
      neighbors_mem := hNoCross }
  refine ⟨e, ?_⟩
  rintro ⟨i, hi, -, h⟩
  have hpos : i.val ≠ 0 := fun hz ↦ hi (Fin.ext hz)
  have heq := congrArg Fin.val h
  change (emb i).val = 0 at heq
  rw [hval] at heq
  omega

private theorem lift_removal_from_induced {G : SimpleGraph V} {S : Set V}
    (anchor : S) (root : V)
    (hroot : ∀ u : S, u ≠ anchor → u.val ≠ root)
    (hclosed : ∀ u : S, u ≠ anchor → ∀ v, G.Adj u.val v → v ∈ S)
    (hstep : (∃ u : S, u ≠ anchor ∧ ((G.induce S).neighborSet u).Subsingleton) ∨
      ∃ e : OuterplanarCycleEar (G.induce S), anchor ∉ e.interior) :
    (∃ u, u ≠ root ∧ (G.neighborSet u).Subsingleton) ∨
      ∃ e : OuterplanarCycleEar G, root ∉ e.interior := by
  rcases hstep with ⟨u, hu, hneigh⟩ | ⟨e,havoid⟩
  · refine Or.inl ⟨u.val, hroot u hu, ?_⟩
    intro x hx y hy
    have hxS := hclosed u hu x hx
    have hyS := hclosed u hu y hy
    exact congrArg Subtype.val (hneigh (x := ⟨x, hxS⟩) (y := ⟨y, hyS⟩) hx hy)
  · have avoid (i : Fin (e.lengthOffset + 3)) (h0 : i ≠ 0)
        (hl : i ≠ Fin.last (e.lengthOffset + 2)) : e.embed i ≠ anchor :=
      fun h ↦ havoid ⟨i, h0, hl, h⟩
    let e' : OuterplanarCycleEar G :=
      { lengthOffset := e.lengthOffset
        embed :=
          { toEmbedding := ⟨fun i ↦ (e.embed i).val,
              fun {_ _} h ↦ e.embed.injective (Subtype.ext h)⟩
            map_rel_iff' := e.embed.map_rel_iff }
        neighbors_mem := by
          intro i h0 hl v hv
          have hvS := hclosed (e.embed i) (avoid i h0 hl) v hv
          obtain ⟨j, hj⟩ := e.neighbors_mem h0 hl (v := ⟨v, hvS⟩) hv
          exact ⟨j, congrArg Subtype.val hj⟩ }
    refine Or.inr ⟨e', ?_⟩
    rintro ⟨i, h0, hl, heq⟩
    exact hroot (e.embed i) (avoid i h0 hl) heq

universe u

private theorem outerplanar_removal_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      G.IsOuterplanar → 2 ≤ n → ∀ root : V,
      (∃ v, v ≠ root ∧ (G.neighborSet v).Subsingleton) ∨
        ∃ e : OuterplanarCycleEar G, root ∉ e.interior := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn hG hn2 root
    classical
    by_cases h2 : n = 2
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv⟩ := exists_ne root
      have hd := G.degree_lt_card_verts v
      have hdeg : (G.neighborFinset v).card ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        omega
      exact Or.inl ⟨v, hv, by simpa only [coe_neighborFinset] using
        (Finset.card_le_one_iff_subsingleton.mp hdeg)⟩
    · by_cases hconn : G.Connected
      · by_cases hcut : ∃ c, G.IsCutVertex c
        · obtain ⟨c, hc⟩ := hcut
          obtain ⟨S, T, hcov, hint, hS, hT, hno, -⟩ := hc.exists_vertex_cut_union
          have removeSide (P Q : Set V) (hcov : P ∪ Q = Set.univ)
              (hint : P ∩ Q = {c}) (hP : (P \ {c}).Nonempty) (hQ : (Q \ {c}).Nonempty)
              (hno : ∀ u ∈ P \ {c}, ∀ v ∈ Q \ {c}, ¬ G.Adj u v)
              (hr : root ∉ P \ {c}) :
              (∃ v, v ≠ root ∧ (G.neighborSet v).Subsingleton) ∨
                ∃ e : OuterplanarCycleEar G, root ∉ e.interior := by
            have hcPQ : c ∈ P ∩ Q := by rw [hint]; exact Set.mem_singleton c
            let anchor : P := ⟨c, hcPQ.1⟩
            obtain ⟨x,hx⟩ := hP
            obtain ⟨y,hy⟩ := hQ
            have hyP : y ∉ P := by
              intro hyP
              have : y ∈ P ∩ Q := ⟨hyP,hy.1⟩
              exact hy.2 (hint ▸ this)
            have hlt : Fintype.card P < n := by
              rw [← hn]
              apply Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
                (b := y)
              rintro ⟨u, hu⟩
              exact hyP (hu ▸ u.property)
            have hnt : Nontrivial P :=
              ⟨anchor, ⟨x, hx.1⟩, fun he ↦ hx.2 (congrArg Subtype.val he).symm⟩
            have hcard := Fintype.one_lt_card_iff_nontrivial.mpr hnt
            have hstep := ih _ hlt (G.induce P) rfl (hG.induce P) hcard anchor
            apply lift_removal_from_induced anchor root _ _ hstep
            · intro u hu hEq
              apply hr
              refine ⟨hEq ▸ u.property, ?_⟩
              intro hc
              exact hu (Subtype.ext (hEq.trans hc))
            · intro u hu v hv
              by_contra hvP
              have hvUnion : v ∈ P ∪ Q := by rw [hcov]; exact Set.mem_univ v
              have hvQ := hvUnion.resolve_left hvP
              have hvne : v ∉ ({c} : Set V) := fun hcv ↦ hvP (hcv.symm ▸ anchor.property)
              exact hno u ⟨u.property, fun huc ↦ hu (Subtype.ext huc)⟩ v ⟨hvQ, hvne⟩ hv
          by_cases hr : root ∈ S \ {c}
          · apply removeSide T S (Set.union_comm T S ▸ hcov) (Set.inter_comm T S ▸ hint)
              hT hS (fun u hu v hv h ↦ hno v hv u hu h.symm)
            intro hr'
            have hBoth : root ∈ S ∩ T := ⟨hr.1,hr'.1⟩
            exact hr.2 (hint ▸ hBoth)
          · exact removeSide S T hcov hint hS hT hno hr
        · push Not at hcut
          have hm : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; omega
          obtain ⟨e,he,hInterval,hclose⟩ :=
            hG.exists_noncrossingInterval_equiv_of_not_isCutVertex hconn hcut hm root
          let iso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
          obtain ⟨ear,havoid⟩ := exists_cycleEar_of_noncrossingInterval hm hInterval hclose
          refine Or.inr ⟨ear.map iso, ?_⟩
          rintro ⟨i,h0,hl,hi⟩
          have heq : e (ear.embed i) = root := hi
          exact havoid ⟨i,h0,hl,e.injective (heq.trans he.symm)⟩
      · have : Nonempty V := ⟨root⟩
        obtain ⟨w, hw⟩ : ∃ w, ¬ G.Reachable root w := by
          by_contra! hall
          exact hconn ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
        let S : Set V := {v | G.Reachable w v}
        let anchor : S := ⟨w, Reachable.refl w⟩
        have hroot : root ∉ S := fun h ↦ hw h.symm
        by_cases hSmall : Fintype.card S ≤ 1
        · have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hSmall
          have hwneq : w ≠ root := fun he ↦ hroot (he ▸ anchor.property)
          refine Or.inl ⟨w, hwneq, fun x hx y hy ↦ ?_⟩
          exact congrArg Subtype.val (hsub.elim (⟨x, hx.reachable⟩ : S) ⟨y, hy.reachable⟩)
        · have hlt : Fintype.card S < n := by
            rw [← hn]
            apply Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
              (b := root)
            rintro ⟨u, hu⟩
            exact hroot (hu ▸ u.property)
          have hstep := ih _ hlt (G.induce S) rfl (hG.induce S) (by omega) anchor
          apply lift_removal_from_induced anchor root _ _ hstep
          · intro u _ he
            exact hroot (he ▸ u.property)
          · exact fun u _ _ h ↦ u.property.trans h.reachable

/-- A finite outerplanar graph with at least two vertices has a removable
pendant or isolated vertex, or an induced cycle ear, avoiding a prescribed
vertex. This supplies the removal step for the structural decomposition. -/
theorem exists_vertex_or_cycleEar_of_outerplanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hn : 2 ≤ Nat.card V) (root : V) :
    (∃ v, v ≠ root ∧ (G.neighborSet v).Subsingleton) ∨
      ∃ e : OuterplanarCycleEar G, root ∉ e.interior := by
  classical
  let : Fintype V := Fintype.ofFinite V
  exact outerplanar_removal_aux (Nat.card V) G Nat.card_eq_fintype_card.symm hG hn root


open Classical in
/-- Induction by removing a leaf, an isolated vertex, or the interior of a
cycle ear from a finite outerplanar graph. -/
theorem outerplanar_induction
    (P : ∀ (W : Type u) [Fintype W], SimpleGraph W → Prop)
    (hSmall : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W), Fintype.card W ≤ 1 → P W H)
    (hVertex : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (v : W),
      (H.neighborSet v).Subsingleton → P ({w | w ≠ v} : Set W) (H.induce {w | w ≠ v}) → P W H)
    (hEar : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (e : OuterplanarCycleEar H),
      P (e.interiorᶜ : Set W) (H.induce e.interiorᶜ) → P W H)
    {W : Type u} [Fintype W] {H : SimpleGraph W} (hH : H.IsOuterplanar) : P W H := by
  classical
  suffices h : ∀ n : ℕ, ∀ {X : Type u} [Fintype X] (F : SimpleGraph X),
      Fintype.card X = n → F.IsOuterplanar → P X F from h _ H rfl hH
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X _ F hn hF
    by_cases h : n ≤ 1
    · exact hSmall F (hn.trans_le h)
    have hcard : 2 ≤ Nat.card X := by rw [Nat.card_eq_fintype_card, hn]; omega
    have hnX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨root⟩ := hnX
    rcases exists_vertex_or_cycleEar_of_outerplanar hF hcard root with ⟨v, -, hv⟩ | ⟨e, -⟩
    · apply hVertex F v hv
      apply ih _ _ _ rfl (hF.induce {w | w ≠ v})
      rw [← hn]
      exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        (fun hs ↦ by
          obtain ⟨w, hw⟩ := hs v
          exact w.property hw)
    · apply hEar F e
      apply ih _ _ _ rfl (hF.induce e.interiorᶜ)
      rw [← hn]
      let i : Fin (e.lengthOffset + 3) := ⟨1, by omega⟩
      have hi : e.embed i ∈ e.interior := by
        refine ⟨i, ?_, ?_, rfl⟩
        · intro he
          have hv := congrArg Fin.val he
          change 1 = 0 at hv
          omega
        · intro he
          have hv := congrArg Fin.val he
          change 1 = e.lengthOffset + 2 at hv
          omega
      exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        (fun hs ↦ by
          obtain ⟨w, hw⟩ := hs (e.embed i)
          exact w.property (by simpa only [hw] using hi))

end

end Papers.arxiv_2607_10119
