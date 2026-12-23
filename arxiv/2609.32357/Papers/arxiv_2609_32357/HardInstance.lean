/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Incidence
public import Papers.arxiv_2609_32357.LayerSeparation
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic

/-!
# Minimal unsatisfiable instances of large diameter

Lemma 3.8 of arXiv:2609.32357v1. Remove the isolated variables of a
minimal unsatisfiable link subinstance and assign heights to its incidence
graph using the original layer and link numbers.
-/

namespace Papers.arxiv_2609_32357

public section

namespace Instance

variable {V : Type} [DecidableEq V] {I : Instance V}

private theorem occurrence_eq_first (hI : I.MinimallyUnsatisfiable) (c : I.Occurrence) :
    c = I.firstOccurrence c.1.val c.1.property := by
  obtain ⟨c, i⟩ := c
  have hi : I.count c.val ≤ 1 := Multiset.nodup_iff_count_le_one.mp hI.nodup _
  change (⟨c, i⟩ : I.Occurrence) = ⟨c, ⟨0, Multiset.count_pos.mpr c.property⟩⟩
  have hij := i.isLt
  have heq : i = ⟨0, Multiset.count_pos.mpr c.property⟩ := Fin.ext (by omega)
  rw [heq]

/-- A minimal unsatisfiable instance whose variables appear in constraints has a
connected incidence graph. -/
theorem MinimallyUnsatisfiable.connected_incidenceGraph
    (hI : I.MinimallyUnsatisfiable) (hused : ∀ v, ∃ c ∈ I, v ∈ c.variables) :
    I.incidenceGraph.Connected := by
  classical
  have hnonempty : I ≠ 0 := by
    rintro rfl
    exact hI.1 ⟨fun _ => false, by simp [Instance.IsSolution]⟩
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hnonempty)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inr (I.firstOccurrence c hc), ?_⟩
  have reach (d : Constraint V) (hd : d ∈ I) :
      I.incidenceGraph.Reachable (.inr (I.firstOccurrence c hc))
        (.inr (I.firstOccurrence d hd)) := by
    by_cases hcd : c = d
    · subst d
      exact SimpleGraph.Reachable.refl _
    · obtain ⟨x, hx⟩ := hI.2 c hc
      obtain ⟨y, hy⟩ := hI.2 d hd
      obtain ⟨p, _, _⟩ := Instance.disagreement_path hI hc hd hcd hx hy
      exact ⟨p⟩
  rintro (v | d)
  · obtain ⟨d, hd, hv⟩ := hused v
    have hadj : I.incidenceGraph.Adj (.inr (I.firstOccurrence d hd)) (.inl v) := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact ⟨i, hi⟩
    exact (reach d hd).trans hadj.reachable
  · rw [occurrence_eq_first hI d]
    exact reach d.1.val d.1.property

end Instance

namespace Constraint

/-- Relabel the variables of a constraint without changing its relation. -/
@[expose] def mapScope {V W : Type} (c : Constraint V) (f : V → W) : Constraint W :=
  ⟨c.relation, f ∘ c.scope⟩

end Constraint

section Support

variable {V : Type} [DecidableEq V] (E : Finset (Constraint V))

/-- Variables mentioned by a constraint in the finite set. -/
def usedScope : Finset V :=
  E.biUnion Constraint.variables

/-- Restrict a constraint to the set of used variables. -/
def restrictScope (c : ↥E) : Constraint ↥(usedScope E) :=
  ⟨c.val.relation, fun i => ⟨c.val.scope i, Finset.mem_biUnion.mpr
    ⟨c.val, c.property, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩⟩

theorem mapScope_restrictScope (c : ↥E) :
    (restrictScope E c).mapScope Subtype.val = c.val := by
  rcases c with ⟨⟨r, s⟩, h⟩
  rfl

private theorem restrictScope_injective : Function.Injective (restrictScope E) := by
  intro c d h
  apply Subtype.ext
  simpa only [mapScope_restrictScope] using congrArg (fun x => x.mapScope Subtype.val) h

/-- The instance on exactly the variables mentioned in the subinstance. -/
def usedInstance : Instance ↥(usedScope E) :=
  E.attach.val.map (restrictScope E)

private theorem mem_usedInstance_iff {c : Constraint ↥(usedScope E)} :
    c ∈ usedInstance E ↔ ∃ d : ↥E, restrictScope E d = c := by
  rw [usedInstance, Multiset.mem_map]
  exact ⟨fun ⟨d, _, hd⟩ => ⟨d, hd⟩, fun ⟨d, hd⟩ => ⟨d, Finset.mem_attach _ _, hd⟩⟩

theorem usedInstance_over {Γ : Language} (hE : ∀ c ∈ E, c.relation ∈ Γ) :
    (usedInstance E).Over Γ := by
  intro c hc
  obtain ⟨d, rfl⟩ := (mem_usedInstance_iff E).mp hc
  exact hE d.val d.property

theorem usedInstance_card : (usedInstance E).card = E.card := by
  rw [usedInstance, Multiset.card_map]
  exact Finset.card_attach

theorem usedInstance_minimal (hunsat : ¬ Instance.Satisfiable E.val)
    (hsat : ∀ c ∈ E, Instance.Satisfiable (E.val.erase c)) :
    (usedInstance E).MinimallyUnsatisfiable := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    apply hunsat
    let y (v : V) := if hv : v ∈ usedScope E then x ⟨v, hv⟩ else false
    refine ⟨y, fun c hc => ?_⟩
    let d : ↥E := ⟨c, hc⟩
    have hd := hx _ ((mem_usedInstance_iff E).mpr ⟨d, rfl⟩)
    have heq : (fun i => y (c.scope i)) = fun i => x ((restrictScope E d).scope i) := by
      funext i
      have hv := ((restrictScope E d).scope i).property
      exact dite_eq_left hv
    unfold Constraint.Satisfies
    rwa [heq]
  · intro c hc
    obtain ⟨d, rfl⟩ := (mem_usedInstance_iff E).mp hc
    obtain ⟨x, hx⟩ := hsat d.val d.property
    refine ⟨fun v => x v.val, fun e he => ?_⟩
    unfold usedInstance at he
    rw [← Multiset.map_erase _ (restrictScope_injective E)] at he
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp he
    have hne : a.val ≠ d.val := by
      intro h
      have heq : a = d := Subtype.ext h
      subst a
      have hpos := Multiset.count_pos.mpr ha
      rw [Multiset.count_erase_self] at hpos
      have hcount := Multiset.nodup_iff_count_le_one.mp E.attach.nodup d
      omega
    exact hx a.val ((Multiset.mem_erase_of_ne hne).mpr a.property)

theorem usedInstance_allVariables (v : ↥(usedScope E)) :
    ∃ c ∈ usedInstance E, v ∈ c.variables := by
  obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.mp v.property
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
  let d : ↥E := ⟨c, hc⟩
  exact ⟨restrictScope E d, (mem_usedInstance_iff E).mpr ⟨d, rfl⟩,
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext hi⟩⟩

end Support

private theorem linksInstance_scope_layers {Γ : Language} {n : ℕ}
    {c : Constraint (LinksVertex n)} (hc : c ∈ linksInstance Γ n) :
    ∃ j : Fin (n + 1), ∀ i, (c.scope i).layer = j.val ∨ (c.scope i).layer = j.val + 1 := by
  obtain ⟨j, s, rfl⟩ := mem_linksInstance.mp hc
  exact ⟨j, layer_of_scope j s⟩

/-- Lemma 3.8. Arbitrarily long link products contain minimal unsatisfiable instances
with linearly many variables and constraints, and incidence diameter at least twice
the number of links. -/
theorem exists_minimal_large_diameter {Γ : Language} (hΓ : Γ.WellFormed)
    (hfd : ¬ Γ.FiniteDuality) :
    ∃ κ : ℕ, ∀ N : ℕ, 1 ≤ N →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (I : Instance V),
        I.Over Γ ∧ I.MinimallyUnsatisfiable ∧ I.incidenceGraph.Connected ∧
        Fintype.card V ≤ 4 * N ∧ I.card ≤ κ * N ∧ 2 * N ≤ I.incidenceGraph.diam := by
  classical
  refine ⟨Fintype.card (LinkShape Γ), fun N hN => ?_⟩
  let n := N - 1
  have hn : n + 1 = N := by dsimp [n]; omega
  obtain ⟨E, hE, hunsat, hsat⟩ :=
    exists_minimal_unsatisfiable (linksInstance_unsatisfiable hΓ hfd n)
  let W := ↥(usedScope E)
  let J := usedInstance E
  have hmin : J.MinimallyUnsatisfiable := usedInstance_minimal E hunsat hsat
  have hconn : J.incidenceGraph.Connected :=
    hmin.connected_incidenceGraph (usedInstance_allVariables E)
  have hEcard : E.card ≤ Fintype.card (LinkShape Γ) * N := by
    have hle : E.val ≤ linksInstance Γ n :=
      (Multiset.le_iff_subset E.nodup).mpr (fun {c} hc => hE c hc)
    have hcard := Multiset.card_le_card hle
    rw [linksInstance_card, hn, Nat.mul_comm N] at hcard
    exact hcard
  refine ⟨W, inferInstance, inferInstance, J, usedInstance_over E (fun c hc =>
    linksInstance_over Γ n c (hE c hc)), hmin, hconn, ?_, ?_, ?_⟩
  · dsimp [W]
    rw [Fintype.card_coe, ← hn, ← LinksVertex.card, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  · exact (usedInstance_card E).le.trans hEcard
  have hj (c : J.Occurrence) :
      ∃ j : Fin (n + 1), ∀ i, ((c.1.val.scope i).val).layer = j.val ∨
        ((c.1.val.scope i).val).layer = j.val + 1 := by
    obtain ⟨d, he⟩ := (mem_usedInstance_iff E).mp c.1.property
    obtain ⟨j, hh⟩ := linksInstance_scope_layers (hE d.val d.property)
    refine ⟨j, ?_⟩
    rw [← he]
    exact hh
  choose j hj using hj
  let height : W ⊕ J.Occurrence → ℕ
    | .inl v => 2 * v.val.layer
    | .inr c => 2 * (j c).val + 1
  have adj_height {a b : W ⊕ J.Occurrence} (hab : J.incidenceGraph.Adj a b) :
      height b ≤ height a + 1 := by
    rcases a with a | a <;> rcases b with b | b
    · exact hab.elim
    · obtain ⟨i, rfl⟩ := hab
      dsimp [height]
      rcases hj b i with h | h <;> omega
    · obtain ⟨i, rfl⟩ := hab
      dsimp [height]
      rcases hj a i with h | h <;> omega
    · exact hab.elim
  have path_height {a b : W ⊕ J.Occurrence} (p : J.incidenceGraph.Walk a b) :
      height b ≤ height a + p.length := by
    induction p with
    | nil => simp
    | cons hab _ ih =>
      have := adj_height hab
      simp only [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨c, hc, ⟨i, hi⟩, _⟩ := exists_crossing_of_unsatisfiable hE hunsat (0 : Fin (n + 1))
  obtain ⟨d, hd, _, ⟨l, hl⟩⟩ := exists_crossing_of_unsatisfiable hE hunsat (Fin.last n)
  let u : W := ⟨c.scope i,
    Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩
  let v : W := ⟨d.scope l,
    Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (.inl u) (.inl v)
  have hdistance : 2 * N ≤ J.incidenceGraph.dist (.inl u) (.inl v) := by
    have h := path_height p
    simpa [u, v, height, hi, hl, hp, hn] using h
  let occToConstraint (c : J.Occurrence) : ↥J.toFinset :=
    ⟨c.1.val, Multiset.mem_toFinset.mpr c.1.property⟩
  have hinj : Function.Injective occToConstraint := by
    intro e f hef
    have heq : e.1.val = f.1.val := congrArg (fun c : ↥J.toFinset => c.val) hef
    rw [Instance.occurrence_eq_first hmin e, Instance.occurrence_eq_first hmin f]
    congr
  let _ : Finite J.Occurrence := Finite.of_injective _ hinj
  let _ : Nonempty (W ⊕ J.Occurrence) := ⟨.inl u⟩
  exact hdistance.trans <|
    SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)

end

end Papers.arxiv_2609_32357
