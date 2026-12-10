module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.Core

/-!
# Thomassé's directed path conjecture for oriented graphs (Theorem 1.1)

Theorem 1.1 (`main`) of `arXiv:2612.09406v1`: for every positive integer `d`, every finite
nonempty oriented graph of minimum outdegree at least `d` contains a directed path of length at
least `2d`. A directed path is a nonempty duplicate-free vertex list whose consecutive vertices
are joined by arcs (`Digraph.IsDirectedPath`); its length is its number of arcs, one less than
its number of vertices.

* `thomasse`: the theorem, as a path on at least `2d + 1` vertices.
* `thomasse_length_eq`: a prefix gives a path of length exactly `2d`.

The proof takes the least failing degree, passes to a strongly connected component with no
outgoing arc (Section 3), and derives a contradiction from `setting_false`.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset

private theorem exists_path_finset :
    ∀ d : ℕ, ∀ {V : Type*} (G : Digraph V) [DecidableRel G.Adj],
      G.IsOriented → ∀ T : Finset V, T.Nonempty →
      (∀ x ∈ T, d ≤ #(T.filter (G.Adj x))) →
      ∃ P : List V, G.IsDirectedPath P ∧
        (∀ x ∈ P, x ∈ T) ∧ 2 * d + 1 ≤ P.length := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro V G _ hG T hT hdeg
      classical
      rcases hT with ⟨v, hv⟩
      by_cases hd0 : d = 0
      · subst d
        refine ⟨[v], Digraph.isDirectedPath_singleton G v, ?_, by simp⟩
        intro x hx
        simpa [List.mem_singleton.mp hx] using hv
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
        let good : Finset (Finset V) :=
          T.powerset.filter fun S =>
            S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → y ∈ S
        have hgood : good.Nonempty := by
          refine ⟨T, ?_⟩
          simp only [good, Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr (by exact Finset.Subset.rfl), ?_⟩
          exact ⟨⟨v, hv⟩, by intro x hx y hy hxy; exact hy⟩
        obtain ⟨U, hUmem, hUmin⟩ :=
          Finset.exists_min_image good Finset.card hgood
        have hUmem' : U ∈
            T.powerset.filter
              (fun S => S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → y ∈ S) := by
          simpa [good] using hUmem
        have hUprops := Finset.mem_filter.mp hUmem'
        have hUsub : U ⊆ T := Finset.mem_powerset.mp hUprops.1
        have hUne : U.Nonempty := hUprops.2.1
        have hUclosed : ∀ x ∈ U, ∀ y ∈ T, G.Adj x y → y ∈ U :=
          hUprops.2.2
        let H : Digraph U := G.induce (U : Set V)
        have hHorient : H.IsOriented := by
          dsimp [H]
          exact hG.induce _
        have hreach :
            ∀ a b : U,
              Relation.ReflTransGen
                (fun x y : V => G.Adj x y ∧ y ∈ T) a.1 b.1 := by
          intro a b
          let R : Finset V :=
            U.filter
              (fun y => Relation.ReflTransGen
                (fun x z : V => G.Adj x z ∧ z ∈ T) a.1 y)
          have hRsub : R ⊆ U := Finset.filter_subset _ _
          have hRne : R.Nonempty := by
            refine ⟨a.1, Finset.mem_filter.mpr ⟨a.2, .refl⟩⟩
          have hRclosed : ∀ x ∈ R, ∀ y ∈ T, G.Adj x y → y ∈ R := by
            intro x hx y hy hxy
            have hxU := (Finset.mem_filter.mp hx).1
            have hxreach := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨hUclosed x hxU y hy hxy, ?_⟩
            exact hxreach.tail ⟨hxy, hy⟩
          have hRgood : R ∈ good := by
            have hRmem : R ∈
                T.powerset.filter
                  (fun S =>
                    S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → y ∈ S) := by
              refine Finset.mem_filter.mpr ?_
              exact ⟨Finset.mem_powerset.mpr (hRsub.trans hUsub), hRne, hRclosed⟩
            simpa [good] using hRmem
          have hReq : R = U :=
            Finset.eq_of_subset_of_card_le hRsub (hUmin R hRgood)
          have hb : b.1 ∈ R := by
            rw [hReq]
            exact b.2
          exact (Finset.mem_filter.mp hb).2
        have hlift :
            ∀ {a b : V} (ha : a ∈ U),
              Relation.ReflTransGen
                (fun x y : V => G.Adj x y ∧ y ∈ T) a b →
              ∃ hb : b ∈ U,
                Relation.ReflTransGen H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b ha hab
          induction hab with
          | refl =>
              exact ⟨ha, .refl⟩
          | tail _ hxy ih =>
              obtain ⟨hy, hpath⟩ := ih
              have hz := hUclosed _ hy _ hxy.2 hxy.1
              refine ⟨hz, hpath.tail ?_⟩
              have hadj : (G.induce (U : Set V)).Adj ⟨_, hy⟩ ⟨_, hz⟩ :=
                Digraph.induce_adj.mpr hxy.1
              simpa [H] using hadj
        have hHconn : ∀ x y : U, Relation.ReflTransGen H.Adj x y := by
          intro x y
          obtain ⟨hy, hpath⟩ := hlift x.2 (hreach x y)
          simpa using hpath
        have hHdeg : ∀ x : U, d ≤ #(Finset.univ.filter (H.Adj x)) := by
          intro x
          have hxT : x.1 ∈ T := hUsub x.2
          have hbase := hdeg x.1 hxT
          let e : U ↪ V :=
            ⟨fun y => y.1, by
              intro a b hab
              exact Subtype.ext hab⟩
          have hmap :
              (Finset.univ.filter (H.Adj x)).map e =
                T.filter (G.Adj x.1) := by
            ext y
            constructor
            · intro hy
              rcases Finset.mem_map.1 hy with ⟨z, hz, hzy⟩
              subst y
              have hzH := (Finset.mem_filter.mp hz).2
              have hzG : G.Adj x.1 z.1 := by
                exact Digraph.induce_adj.mp hzH
              change z.1 ∈ T.filter (G.Adj x.1)
              exact Finset.mem_filter.mpr ⟨hUsub z.2, hzG⟩
            · intro hy
              have hyT : y ∈ T := (Finset.mem_filter.mp hy).1
              have hyG : G.Adj x.1 y := (Finset.mem_filter.mp hy).2
              have hyU := hUclosed x.1 x.2 y hyT hyG
              let z : U := ⟨y, hyU⟩
              have hzH : H.Adj x z := by
                change (G.induce (U : Set V)).Adj x z
                exact Digraph.induce_adj.mpr hyG
              refine Finset.mem_map.mpr ⟨z, ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzH⟩
              · change z.1 = y
                rfl
          have hcard :
              #(Finset.univ.filter (H.Adj x)) = #(T.filter (G.Adj x.1)) := by
            rw [← hmap, Finset.card_map]
          rw [hcard]
          exact hbase
        by_cases hlong :
            ∃ P : List U, H.IsDirectedPath P ∧ 2 * d + 1 ≤ P.length
        · obtain ⟨P, hP, hlen⟩ := hlong
          have hGP : G.IsDirectedPath (P.map Subtype.val) :=
            hP.map_subtypeVal
          refine ⟨P.map Subtype.val, hGP, ?_, ?_⟩
          · intro x hx
            rcases List.mem_map.1 hx with ⟨z, hz, rfl⟩
            exact hUsub z.2
          · simpa using hlen
        · have hS : Setting H d :=
            { oriented := hHorient
              one_le := by omega
              nonempty := Set.nonempty_coe_sort.mpr hUne
              conn := fun x y => hHconn x y
              deg := hHdeg
              short := by
                intro P hP
                by_contra hle
                have hlong' : 2 * d + 1 ≤ P.length := by omega
                exact hlong ⟨P, hP, hlong'⟩
              ih := by
                intro d' hd' T' hT' hdeg'
                exact ih d' hd' H hHorient T' hT' hdeg' }
          exact (setting_false hS).elim

/-- **Theorem 1.1** (Thomassé's conjecture for oriented graphs): every finite nonempty oriented
graph of minimum outdegree at least `d ≥ 1` has a directed path of length at least `2d`, i.e.
on at least `2d + 1` vertices. -/
theorem thomasse {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V) (hG : G.IsOriented)
    {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, d ≤ G.outDegree v) :
    ∃ P : List V, G.IsDirectedPath P ∧ 2 * d + 1 ≤ P.length := by
  classical
  have _hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hdeg' : ∀ v, d ≤ #(Finset.univ.filter (G.Adj v)) := by
    intro v
    have hv := hdeg v
    rw [G.outDegree_eq_card_filter] at hv
    exact hv
  obtain ⟨P, hP, _, hlen⟩ :=
    exists_path_finset d G hG Finset.univ (by simp) (by
      intro x hx
      exact hdeg' x)
  exact ⟨P, hP, hlen⟩

/-- Theorem 1.1, exact form: a directed path of length exactly `2d` (on `2d + 1` vertices). -/
theorem thomasse_length_eq {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    (hG : G.IsOriented) {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, d ≤ G.outDegree v) :
    ∃ P : List V, G.IsDirectedPath P ∧ P.length = 2 * d + 1 := by
  obtain ⟨P, hP, hlen⟩ := thomasse G hG hd hdeg
  let Q := P.take (2 * d + 1)
  refine ⟨Q, hP.take (by omega), ?_⟩
  simp [Q, List.length_take, Nat.min_eq_left hlen]

end Papers.arxiv_2612_09406
