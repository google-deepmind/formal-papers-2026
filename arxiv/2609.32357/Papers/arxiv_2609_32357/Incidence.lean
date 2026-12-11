/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.CSP
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.InformationTheory.Hamming

/-!
# Disagreement paths in a CSP incidence graph

Definitions 3.2 and 3.3, Lemma 3.4, and Corollary 3.5 of arXiv:2609.32357v1.
-/

namespace Papers.arxiv_2609_32357

public section

namespace Instance

variable {V : Type} [DecidableEq V]

/-- An unsatisfiable instance for which every single deletion is satisfiable. -/
@[expose] def MinimallyUnsatisfiable (I : Instance V) : Prop :=
  ¬ I.Satisfiable ∧ ∀ c ∈ I, Satisfiable (I.erase c)

/-- A minimal unsatisfiable instance has no repeated constraints. -/
theorem MinimallyUnsatisfiable.nodup {I : Instance V} (hI : I.MinimallyUnsatisfiable) :
    I.Nodup := by
  refine Multiset.nodup_iff_count_le_one.mpr fun c ↦ ?_
  by_contra! hc
  have hc' : c ∈ I.erase c := Multiset.count_pos.mp (by
    rw [Multiset.count_erase_self]
    omega)
  obtain ⟨x, hx⟩ := hI.2 c (Multiset.mem_of_le (Multiset.erase_le _ _) hc')
  apply hI.1
  refine ⟨x, fun d hd ↦ hx d ?_⟩
  by_cases he : d = c
  · simpa only [he] using hc'
  · exact (Multiset.mem_erase_of_ne he).2 hd

/-- A constraint occurrence pairs a multiset member with an index among its copies. -/
abbrev Occurrence (I : Instance V) :=
  Σ c : {c // c ∈ I}, Fin (I.count c.val)

/-- The first occurrence of a constraint in an instance. -/
@[expose] def firstOccurrence (I : Instance V) (c : Constraint V) (hc : c ∈ I) : I.Occurrence :=
  ⟨⟨c, hc⟩, ⟨0, Multiset.count_pos.mpr hc⟩⟩

/-- The bipartite incidence graph, with a vertex for each variable and constraint occurrence. -/
@[expose] def incidenceGraph (I : Instance V) : SimpleGraph (V ⊕ I.Occurrence) where
  Adj a b := match a, b with
    | .inl v, .inr c | .inr c, .inl v => ∃ i, c.1.1.scope i = v
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (v | c) h <;> exact h⟩

private def disagreementNodes (I : Instance V) (x y : V → Bool) : Set (V ⊕ I.Occurrence) :=
  {u | match u with
    | .inl v => x v ≠ y v
    | .inr _ => True}

/-- Lemma 3.4. Solutions of different deletions disagree along a path joining the deleted
constraints. Each constraint in a minimal unsatisfiable instance has a unique occurrence. -/
theorem disagreement_path {I : Instance V} (hI : I.MinimallyUnsatisfiable)
    {c d : Constraint V} (hc : c ∈ I) (hd : d ∈ I) (_hcd : c ≠ d)
    {x y : V → Bool} (hx : IsSolution (I.erase c) x) (hy : IsSolution (I.erase d) y) :
    ∃ p : I.incidenceGraph.Walk (.inr (I.firstOccurrence c hc)) (.inr (I.firstOccurrence d hd)),
      p.IsPath ∧ ∀ v, Sum.inl v ∈ p.support → x v ≠ y v := by
  classical
  let S := disagreementNodes I x y
  let G := I.incidenceGraph.induce S
  let node (a : I.Occurrence) : S := ⟨.inr a, trivial⟩
  let source := node (I.firstOccurrence c hc)
  let target := node (I.firstOccurrence d hd)
  suffices reachable : G.Reachable source target by
    obtain ⟨w⟩ := reachable
    let includ : G →g I.incidenceGraph := ⟨Subtype.val, fun h ↦ h⟩
    let p : G.Path source target := w.toPath
    refine ⟨(p : G.Walk source target).map includ, p.2.map Subtype.val_injective, ?_⟩
    intro v hv
    rw [SimpleGraph.Walk.support_map] at hv
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hv
    have hz' : z.val = Sum.inl v := hz
    have hzmem := z.property
    rwa [hz'] at hzmem
  by_contra hreach
  let z : V → Bool := fun v ↦ if hv : x v ≠ y v then
    if G.Reachable source ⟨.inl v, hv⟩ then y v else x v
    else x v
  have hScope {a : Constraint V} (ha : a ∈ I) (i : Fin a.relation.arity)
      (hi : x (a.scope i) ≠ y (a.scope i)) :
      G.Reachable source ⟨.inl (a.scope i), hi⟩ ↔
        G.Reachable source (node (I.firstOccurrence a ha)) := by
    have hEdge : G.Adj (node (I.firstOccurrence a ha)) ⟨.inl (a.scope i), hi⟩ := ⟨i, rfl⟩
    exact ⟨fun h ↦ h.trans hEdge.reachable.symm, fun h ↦ h.trans hEdge.reachable⟩
  apply hI.1
  refine ⟨z, ?_⟩
  intro a ha
  by_cases hnode : G.Reachable source (node (I.firstOccurrence a ha))
  · have had : a ≠ d := by
      rintro rfl
      exact hreach hnode
    have heq : (fun i ↦ z (a.scope i)) = fun i ↦ y (a.scope i) := by
      funext i
      by_cases hi : x (a.scope i) ≠ y (a.scope i)
      · have hind := (hScope ha i hi).mpr hnode
        simp [z, hi, hind]
      · simp [z, not_not.mp hi]
    unfold Constraint.Satisfies
    rw [heq]
    exact hy a ((Multiset.mem_erase_of_ne had).2 ha)
  · have hac : a ≠ c := by
      rintro rfl
      exact hnode (SimpleGraph.Reachable.refl _)
    have heq : (fun i ↦ z (a.scope i)) = fun i ↦ x (a.scope i) := by
      funext i
      by_cases hi : x (a.scope i) ≠ y (a.scope i)
      · have hind : ¬ G.Reachable source ⟨.inl (a.scope i), hi⟩ :=
          fun h ↦ hnode ((hScope ha i hi).mp h)
        simp [z, hi, hind]
      · simp [z, hi]
    unfold Constraint.Satisfies
    rw [heq]
    exact hx a ((Multiset.mem_erase_of_ne hac).2 ha)

private def variableVertex {E : Type} : V ⊕ E → Option V
  | .inl v => some v
  | .inr _ => none

private def variableWeight {E : Type} : V ⊕ E → ℕ
  | .inl _ => 1
  | .inr _ => 0

private theorem walk_length_eq_variable_count {I : Instance V} {u v : V ⊕ I.Occurrence}
    (p : I.incidenceGraph.Walk u v) :
    p.length + variableWeight u + variableWeight v =
      2 * (p.support.filterMap variableVertex).length := by
  induction p with
  | @nil u => cases u <;> simp [variableWeight, variableVertex]
  | @cons a b c hab p ih =>
    have hab' : variableWeight a + variableWeight b = 1 := by
      cases a <;> cases b <;> first | rfl | exact False.elim hab
    have hcount : (List.filterMap variableVertex (a :: p.support)).length =
        (List.filterMap variableVertex p.support).length + variableWeight a := by
      cases a <;> simp [List.filterMap_cons, variableVertex, variableWeight]
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons, hcount]
    omega

/-- Corollary 3.5. The Hamming distance is at least half the incidence-graph distance. -/
theorem incidence_dist_le_twice_hammingDist {I : Instance V} [Fintype V]
    (hI : I.MinimallyUnsatisfiable) {c d : Constraint V} (hc : c ∈ I) (hd : d ∈ I) (hcd : c ≠ d)
    {x y : V → Bool} (hx : IsSolution (I.erase c) x) (hy : IsSolution (I.erase d) y) :
    I.incidenceGraph.dist (.inr (I.firstOccurrence c hc)) (.inr (I.firstOccurrence d hd)) ≤
      2 * hammingDist x y := by
  obtain ⟨p, hp, hDiff⟩ := disagreement_path hI hc hd hcd hx hy
  let vars := p.support.filterMap variableVertex
  have hvars : vars.Nodup := hp.support_nodup.filterMap fun a b v ha hb ↦ by
    cases a <;> cases b <;> simp_all [variableVertex]
  have hcard : vars.length ≤ hammingDist x y := by
    rw [← List.toFinset_card_of_nodup hvars]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨u, hu, huv⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hv)
    have hu' : u = Sum.inl v := by
      cases u <;> simp_all [variableVertex]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hDiff v (hu' ▸ hu)⟩
  have hpLen := walk_length_eq_variable_count p
  change p.length + 0 + 0 = 2 * vars.length at hpLen
  exact (I.incidenceGraph.dist_le p).trans (by omega)

end Instance

end

end Papers.arxiv_2609_32357
