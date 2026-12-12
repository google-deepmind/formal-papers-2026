/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Links
import Mathlib.Tactic

/-!
# Separation in a minimal link subinstance

For the solvability lower bound in §3.2 of arXiv:2609.32357v1, we count
disagreements directly across the layers between two deleted constraints.
-/

namespace Papers.arxiv_2609_32357

public section

/-- A constraint has scoped variables on both sides of the indicated link. -/
@[expose] def Crosses {n : ℕ} (c : Constraint (LinksVertex n)) (j : ℕ) : Prop :=
  (∃ i, (c.scope i).layer = j) ∧ (∃ i, (c.scope i).layer = j + 1)

theorem crosses_eq_link {Γ : Language} {n : ℕ} {j : Fin (n + 1)} {s : LinkShape Γ}
    {k : ℕ} (hc : Crosses (linkConstraint j s) k) : j.val = k := by
  obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hc
  rcases layer_of_scope j s i with h | h <;>
    rcases layer_of_scope j s i' with h' | h' <;> omega

theorem crosses_unique {Γ : Language} {n : ℕ} {c : Constraint (LinksVertex n)}
    (hc : c ∈ linksInstance Γ n) {i j : ℕ} (hi : Crosses c i) (hj : Crosses c j) :
    i = j := by
  obtain ⟨k, s, rfl⟩ := mem_linksInstance.mp hc
  exact (crosses_eq_link hi).symm.trans (crosses_eq_link hj)

/-- Any unsatisfiable subinstance must include a constraint crossing each link. -/
theorem exists_crossing_of_unsatisfiable {Γ : Language} {n : ℕ}
    {E : Finset (Constraint (LinksVertex n))}
    (hE : ∀ c ∈ E, c ∈ linksInstance Γ n) (hunsat : ¬ Instance.Satisfiable E.val)
    (k : Fin (n + 1)) : ∃ c ∈ E, Crosses c k.val := by
  classical
  by_contra! hmissing
  apply hunsat
  refine ⟨LinksVertex.projection (k.val + 1), fun c hc => ?_⟩
  have hmiss := hmissing c hc
  obtain ⟨j, s, rfl⟩ := mem_linksInstance.mp (hE c hc)
  have hside : (∀ i, ((linkConstraint j s).scope i).layer < k.val + 1) ∨
      (∀ i, k.val + 1 ≤ ((linkConstraint j s).scope i).layer) := by
    by_contra! hn
    obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hn
    apply hmiss
    rcases layer_of_scope j s i with h | h <;>
      rcases layer_of_scope j s i' with h' | h'
    all_goals first | omega | exact ⟨⟨i', by omega⟩, ⟨i, by omega⟩⟩
  rcases hside with hleft | hright
  · have heq : (fun i => LinksVertex.projection (k.val + 1)
        ((linkConstraint j s).scope i)) = s.2.1.1.val := by
      funext i
      have hi := hleft i
      simp only [linkConstraint, LinksVertex.layer_atLayer] at hi ⊢
      exact LinksVertex.projection_atLayer_left (by omega) _ _ _ hi
    unfold Constraint.Satisfies
    rw [heq]
    exact s.2.1.1.property
  · have heq : (fun i => LinksVertex.projection (k.val + 1)
        ((linkConstraint j s).scope i)) = s.2.1.2.val := by
      funext i
      have hi := hright i
      simp only [linkConstraint, LinksVertex.layer_atLayer] at hi ⊢
      exact LinksVertex.projection_atLayer_right (by omega) _ _ _ hi
    unfold Constraint.Satisfies
    rw [heq]
    exact s.2.1.2.property

/-- Choose a minimal unsatisfiable set of constraint values from an unsatisfiable multiset.
Repeated copies of the same constraint have identical satisfaction predicates. -/
theorem exists_minimal_unsatisfiable {V : Type} [DecidableEq V] {I : Instance V}
    (hI : ¬ I.Satisfiable) :
    ∃ E : Finset (Constraint V), (∀ c ∈ E, c ∈ I) ∧ ¬ Instance.Satisfiable E.val ∧
      ∀ c ∈ E, Instance.Satisfiable (E.val.erase c) := by
  classical
  have hex : ∃ k, ∃ E : Finset (Constraint V),
      E.card = k ∧ (∀ c ∈ E, c ∈ I) ∧ ¬ Instance.Satisfiable E.val := by
    refine ⟨I.toFinset.card, I.toFinset, rfl, fun c hc => Multiset.mem_toFinset.mp hc, ?_⟩
    rintro ⟨x, hx⟩
    exact hI ⟨x, fun c hc => hx c (Multiset.mem_toFinset.mpr hc)⟩
  obtain ⟨E, hcard, hsub, hunsat⟩ := Nat.find_spec hex
  refine ⟨E, hsub, hunsat, fun c hc => ?_⟩
  by_contra hbad
  have hlt : (E.erase c).card < Nat.find hex := hcard ▸ Finset.card_erase_lt_of_mem hc
  have hnot := Nat.find_min hex hlt
  apply hnot
  refine ⟨E.erase c, rfl, fun d hd => hsub d (Finset.mem_of_mem_erase hd), ?_⟩
  simpa only [Finset.erase_val] using hbad

private theorem splice_satisfies {n : ℕ} {x y : LinksVertex n → Bool} {k : ℕ}
    (agree : ∀ v, v.layer = k → x v = y v) (c : Constraint (LinksVertex n)) :
    ((∀ i, (c.scope i).layer ≤ k) → c.Satisfies y →
      c.Satisfies (fun v => if v.layer ≤ k then y v else x v)) ∧
    ((∀ i, k ≤ (c.scope i).layer) → c.Satisfies x →
      c.Satisfies (fun v => if v.layer ≤ k then y v else x v)) := by
  constructor
  · intro hleft hy
    unfold Constraint.Satisfies at *
    convert hy using 1
    funext i
    exact ite_eq_left (hleft i)
  · intro hright hx
    unfold Constraint.Satisfies at *
    convert hx using 1
    funext i
    by_cases hle : (c.scope i).layer ≤ k
    · simpa only [ite_eq_left hle] using (agree _ (le_antisymm hle (hright i))).symm
    · exact ite_eq_right hle

/-- Assignments satisfying two distinct one-constraint deletions of the same unsatisfiable
subinstance disagree at a variable in each layer between the deleted constraints. -/
theorem exists_layer_disagreement {Γ : Language} {n : ℕ}
    {E : Finset (Constraint (LinksVertex n))}
    (hE : ∀ c ∈ E, c ∈ linksInstance Γ n) (hunsat : ¬ Instance.Satisfiable E.val)
    {c d : Constraint (LinksVertex n)} (hc : c ∈ E) (hd : d ∈ E)
    {i j k : ℕ} (hci : Crosses c i) (hdj : Crosses d j) (hij : i < j)
    (hik : i < k) (hkj : k ≤ j) {x y : LinksVertex n → Bool}
    (hx : Instance.IsSolution (E.val.erase c) x)
    (hy : Instance.IsSolution (E.val.erase d) y) :
    ∃ v, v.layer = k ∧ x v ≠ y v := by
  classical
  by_contra! hagree
  have hcd : c ≠ d := by
    intro heq
    subst d
    exact (Nat.ne_of_lt hij) (crosses_unique (hE c hc) hci hdj)
  apply hunsat
  refine ⟨fun v => if v.layer ≤ k then y v else x v, fun e he => ?_⟩
  have hmem (a b : Constraint (LinksVertex n)) (hb : b ∈ E) (hne : b ≠ a) :
      b ∈ E.val.erase a := by
    rw [← Finset.erase_val]
    exact Finset.mem_erase.mpr ⟨hne, hb⟩
  have hsplice := splice_satisfies hagree e
  obtain ⟨l, s, hs⟩ := mem_linksInstance.mp (hE e he)
  by_cases hac : e = c
  · have heq := crosses_eq_link ((hs.trans hac).symm ▸ hci)
    apply hsplice.1 ?_ (hy e (hmem d e he (fun h => hcd (hac.symm.trans h))))
    rw [← hs]
    intro p
    rcases layer_of_scope l s p with h | h <;> omega
  by_cases had : e = d
  · have heq := crosses_eq_link ((hs.trans had).symm ▸ hdj)
    apply hsplice.2 ?_ (hx e (hmem c e he (fun h => hcd (h.symm.trans had))))
    rw [← hs]
    intro p
    rcases layer_of_scope l s p with h | h <;> omega
  by_cases hl : l.val < k
  · apply hsplice.1 ?_ (hy e (hmem d e he had))
    rw [← hs]
    intro p
    rcases layer_of_scope l s p with h | h <;> omega
  · apply hsplice.2 ?_ (hx e (hmem c e he hac))
    rw [← hs]
    intro p
    rcases layer_of_scope l s p with h | h <;> omega

/-- A set of consecutive separating layers gives the same lower bound on Hamming distance. -/
theorem hammingDist_ge_of_separating_layers {n t k : ℕ}
    (x y : LinksVertex n → Bool)
    (h : ∀ i : Fin t, ∃ v, v.layer = k + i.val ∧ x v ≠ y v) :
    t ≤ hammingDist x y := by
  classical
  choose f hfl hfd using h
  let e (i : Fin t) : ↥(Finset.univ.filter fun v => x v ≠ y v) :=
    ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfd i⟩⟩
  have he : Function.Injective e := by
    intro i j hij
    have hv : f i = f j := congrArg Subtype.val hij
    apply Fin.ext
    have hl := congrArg LinksVertex.layer hv
    rw [hfl, hfl] at hl
    omega
  simpa only [hammingDist, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective e he

end

end Papers.arxiv_2609_32357
