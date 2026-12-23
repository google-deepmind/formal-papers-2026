/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BijunctiveWidth
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Implication multigraph of a bijunctive instance

The directed multigraph in §4.2.2 of arXiv:2609.32357v1, and the feasibility
invariants used when scoring its positive and negative literals.
-/

namespace Papers.arxiv_2609_32357

public section

open BooleanFunction

/-- A variable and the value at which its literal is true. -/
abbrev SignedLiteral (V : Type) := V × Bool

/-- A 2-CNF clause, duplicating the literal in unit clauses. -/
abbrev BinaryClause (V : Type) := SignedLiteral V × SignedLiteral V

/-- Reverse the polarity of a literal. -/
@[expose] def SignedLiteral.neg {V : Type} (a : SignedLiteral V) : SignedLiteral V :=
  (a.1, !a.2)

/-- The variable assignment makes the literal true. -/
@[expose] def SignedLiteral.Holds {V : Type} (a : SignedLiteral V) (x : V → Bool) : Prop :=
  x a.1 = a.2

@[simp] theorem SignedLiteral.neg_neg {V : Type} (a : SignedLiteral V) : a.neg.neg = a := by
  simp [SignedLiteral.neg]

theorem SignedLiteral.holds_neg_iff {V : Type} (a : SignedLiteral V) (x : V → Bool) :
    a.neg.Holds x ↔ ¬ a.Holds x := by
  rcases a with ⟨v, b⟩
  cases b <;> cases hx : x v <;> simp [SignedLiteral.neg, SignedLiteral.Holds, hx]

/-- One or both literals in the clause hold. -/
@[expose] def BinaryClause.Holds {V : Type} (C : BinaryClause V) (x : V → Bool) : Prop :=
  C.1.Holds x ∨ C.2.Holds x

/-- Substitution of a scope into a fixed 2-CNF definition. The resulting list discards
tautologies; unit clauses contribute the same implication twice. -/
@[expose] def Constraint.binaryClauses {V : Type} [DecidableEq V] (c : Constraint V)
    (F : List (BinaryClause (Fin c.relation.arity))) : List (BinaryClause V) :=
  (F.map fun C => ((c.scope C.1.1, C.1.2), (c.scope C.2.1, C.2.2))).filter
    fun C => decide (C.1.neg ≠ C.2)

theorem Constraint.binaryClauses_correct {V : Type} [DecidableEq V] {c : Constraint V}
    (F : List (BinaryClause (Fin c.relation.arity)))
    (hF : ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ F, C.Holds a) (x : V → Bool) :
    c.Satisfies x ↔ ∀ C ∈ c.binaryClauses F, C.Holds x := by
  rw [Constraint.Satisfies, hF]
  constructor
  · intro h C hC
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hC).1
    exact h E hE
  · intro h C hC
    let E : BinaryClause V := ((c.scope C.1.1, C.1.2), (c.scope C.2.1, C.2.2))
    change E.Holds x
    by_cases ht : E.1.neg = E.2
    · by_cases h1 : E.1.Holds x
      · exact Or.inl h1
      · exact Or.inr (ht ▸ (E.1.holds_neg_iff x).mpr h1)
    · apply h E
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨C, hC, rfl⟩, decide_eq_true ht⟩

private theorem clause_as_pair {r : ℕ} (C : Finset (Literal r)) (hne : C.Nonempty)
    (hcard : C.card ≤ 2) :
    ∃ E : BinaryClause (Fin r), ∀ x, evalClause C x = true ↔ E.Holds x := by
  classical
  have hc : C.card = 1 ∨ C.card = 2 := by
    have := Finset.card_pos.mpr hne
    omega
  rcases hc with h | h
  · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨((l.var, l.polarity), (l.var, l.polarity)), fun x => ?_⟩
    simp [evalClause_eq_true_iff, BinaryClause.Holds, SignedLiteral.Holds,
      Literal.eval_eq_true_iff]
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h
    refine ⟨((a.var, a.polarity), (b.var, b.polarity)), fun x => ?_⟩
    simp [evalClause_eq_true_iff, BinaryClause.Holds, SignedLiteral.Holds,
      Literal.eval_eq_true_iff]

/-- Every nonempty bijunctive relation can be presented by a list of literal pairs. -/
theorem BooleanRelation.exists_binaryPresentation {R : BooleanRelation}
    (hR : R.Bijunctive) (hne : R.tuples.Nonempty) :
    ∃ F : List (BinaryClause (Fin R.arity)),
      ∀ x, x ∈ R.tuples ↔ ∀ C ∈ F, C.Holds x := by
  classical
  obtain ⟨F, hcard, hdef⟩ := hR
  obtain ⟨z, hz⟩ := hne
  have hpair (C : ↥F) : ∃ E : BinaryClause (Fin R.arity),
      ∀ x, evalClause C x = true ↔ E.Holds x := by
    obtain ⟨l, hl, _⟩ := evalClause_eq_true_iff.mp ((hdef z).mp hz C C.property)
    exact clause_as_pair C ⟨l, hl⟩ (hcard C C.property)
  choose E hE using hpair
  refine ⟨F.attach.toList.map E, fun x => ?_⟩
  rw [hdef]
  constructor
  · intro h C hC
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hC
    exact (hE C x).mp (h C C.property)
  · intro h C hC
    exact (hE ⟨C, hC⟩ x).mpr (h _ (List.mem_map.mpr ⟨⟨C, hC⟩, by simp, rfl⟩))

/-- The arcs contributed by every clause occurrence of each constraint. -/
@[expose] def Instance.implicationArcs {V : Type} [DecidableEq V] (I : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) :
    Multiset (SignedLiteral V × SignedLiteral V) :=
  I.bind fun c => (↑(c.binaryClauses (present c.relation)) : Multiset (BinaryClause V)).bind
    fun C => ↑([(C.1.neg, C.2), (C.2.neg, C.1)] : List _)

/-- Every arc is a sound implication for a satisfying assignment. -/
theorem Instance.holds_of_implicationArc {V : Type} [DecidableEq V] {I : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hpresent : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    {x : V → Bool} (hx : I.IsSolution x) {a b : SignedLiteral V}
    (hab : (a, b) ∈ I.implicationArcs present) (ha : a.Holds x) : b.Holds x := by
  obtain ⟨c, hc, hab⟩ := Multiset.mem_bind.mp hab
  obtain ⟨C, hC, hab⟩ := Multiset.mem_bind.mp hab
  have ht := (c.binaryClauses_correct (present c.relation) (hpresent c hc) x).mp
    (hx c hc) C hC
  rcases List.mem_cons.mp hab with heq | hab
  · cases heq
    exact ht.resolve_left ((C.1.holds_neg_iff x).mp ha)
  · have heq := List.mem_singleton.mp hab
    cases heq
    exact ht.resolve_right ((C.2.holds_neg_iff x).mp ha)

/-- A path in the implication graph preserves the truth of its start literal. -/
theorem Instance.holds_of_implicationPath {V : Type} [DecidableEq V] {I : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hpresent : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    {x : V → Bool} (hx : I.IsSolution x) {a b : SignedLiteral V}
    (hab : Relation.ReflTransGen (fun u v => (u, v) ∈ I.implicationArcs present) a b)
    (ha : a.Holds x) : b.Holds x := by
  induction hab with
  | refl => exact ha
  | tail _ hstep ih => exact I.holds_of_implicationArc hpresent hx hstep ih

/-- A literal is feasible if some satisfying assignment makes it true. -/
@[expose] def Instance.FeasibleLiteral {V : Type} (I : Instance V) (a : SignedLiteral V) :
    Prop :=
  ∃ x, I.IsSolution x ∧ a.Holds x

/-- A feasible literal for the larger subinstance cannot reach opposite signs of a
variable in the implication graph of the smaller subinstance. -/
theorem Instance.not_reaches_opposite_of_feasible {V : Type} [DecidableEq V]
    {I J : Instance V} (hIJ : I ≤ J)
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hpresent : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    {a b : SignedLiteral V} (ha : J.FeasibleLiteral a) :
    ¬ (Relation.ReflTransGen (fun u v => (u, v) ∈ I.implicationArcs present) a b ∧
      Relation.ReflTransGen (fun u v => (u, v) ∈ I.implicationArcs present) a b.neg) := by
  rintro ⟨hb, hn⟩
  obtain ⟨x, hx, hax⟩ := ha
  have hI := Instance.isSolution_of_le hIJ hx
  exact (b.holds_neg_iff x).mp (I.holds_of_implicationPath hpresent hI hn hax)
    (I.holds_of_implicationPath hpresent hI hb hax)

end

end Papers.arxiv_2609_32357
