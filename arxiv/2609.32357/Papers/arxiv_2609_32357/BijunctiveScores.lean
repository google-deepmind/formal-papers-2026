/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.ArcShift
public import Papers.arxiv_2609_32357.Implication

import Mathlib.Tactic

/-!
# Deterministic geometry of the bijunctive algorithm

The smaller instance determines implication distances and the larger instance
determines feasible roots. Scores preserve the interpretation of unreachable
literals, and a violated clause gives competing maxima over disjoint root sets.
-/

namespace Papers.arxiv_2609_32357

public section

variable {V : Type} [Fintype V]

/-- The feasible literals, used as candidate roots by the larger subinstance. -/
@[expose] noncomputable def Instance.feasibleRoots (J : Instance V) : Finset (SignedLiteral V) :=
  open scoped Classical in Finset.univ.filter J.FeasibleLiteral

@[simp]
theorem Instance.mem_feasibleRoots (J : Instance V) (a : SignedLiteral V) :
    a ∈ J.feasibleRoots ↔ J.FeasibleLiteral a := by
  simp [Instance.feasibleRoots]

variable [DecidableEq V]

/-- The candidate roots with finite distance to a given literal. -/
@[expose] noncomputable def Instance.reachingRoots (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (a : SignedLiteral V) :
    Finset (SignedLiteral V) :=
  open scoped Classical in
  J.feasibleRoots.filter (fun r => Nonempty (ArcWalk (I.implicationArcs present) r a))

@[simp]
theorem Instance.mem_reachingRoots (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (r a : SignedLiteral V) :
    r ∈ I.reachingRoots J present a ↔
      J.FeasibleLiteral r ∧ Nonempty (ArcWalk (I.implicationArcs present) r a) := by
  simp [Instance.reachingRoots]

/-- The score of a literal in the smaller implication graph using the feasible roots
of the larger subinstance. -/
@[expose] noncomputable def Instance.bijunctiveScore (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity)))
    (δ : SignedLiteral V → ℝ) (a : SignedLiteral V) : WithBot ℝ :=
  shiftedScore (I.implicationArcs present) J.feasibleRoots δ a

/-- The deterministic output at fixed subinstances and shifts in Definition `def:alg-bijunctive`. -/
@[expose] noncomputable def Instance.bijunctiveAssignment (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity)))
    (δ : SignedLiteral V → ℝ) (v : V) : Bool :=
  decide (I.bijunctiveScore J present δ (v, false) < I.bijunctiveScore J present δ (v, true))

section FixedInstances

variable {I J : Instance V}
variable {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
variable {δ : SignedLiteral V → ℝ}

/-- A literal that the output makes false has score at most its negation's score. -/
theorem Instance.bijunctiveScore_le_neg_of_not_holds {a : SignedLiteral V}
    (ha : ¬ a.Holds (I.bijunctiveAssignment J present δ)) :
    I.bijunctiveScore J present δ a ≤ I.bijunctiveScore J present δ a.neg := by
  obtain ⟨v, b⟩ := a
  cases b
  · simp only [SignedLiteral.Holds, Instance.bijunctiveAssignment, Bool.not_eq_false,
      decide_eq_true_eq] at ha
    exact ha.le
  · simp only [SignedLiteral.Holds, Instance.bijunctiveAssignment, decide_eq_true_eq,
      not_lt] at ha
    exact ha

/-- Feasible literals have positive score because they can serve as their own roots. -/
theorem Instance.bijunctiveScore_pos_of_feasible (hδ : ∀ r, 0 < δ r)
    {a : SignedLiteral V} (ha : J.FeasibleLiteral a) :
    (↑(0 : ℝ) : WithBot ℝ) < I.bijunctiveScore J present δ a :=
  (WithBot.coe_lt_coe.mpr (hδ a)).trans_le (le_shiftedScore_self
    ((J.mem_feasibleRoots a).mpr ha) δ)

/-- The literal opposite an output-false literal has positive score. -/
theorem Instance.bijunctiveScore_neg_pos_of_not_holds (hJ : J.Satisfiable)
    (hδ : ∀ r, 0 < δ r) {a : SignedLiteral V}
    (ha : ¬ a.Holds (I.bijunctiveAssignment J present δ)) :
    (↑(0 : ℝ) : WithBot ℝ) < I.bijunctiveScore J present δ a.neg := by
  obtain ⟨x, hx⟩ := hJ
  by_cases h : a.Holds x
  · exact (Instance.bijunctiveScore_pos_of_feasible (I := I) (present := present) hδ
      ⟨x, hx, h⟩).trans_le (Instance.bijunctiveScore_le_neg_of_not_holds ha)
  · exact Instance.bijunctiveScore_pos_of_feasible hδ ⟨x, hx, (a.holds_neg_iff x).mpr h⟩

omit [Fintype V] in
/-- An implication arc from the negation of the first literal to the second. -/
theorem Instance.binaryClause_first_arc {c : Constraint V} (hc : c ∈ I)
    {C : BinaryClause V} (hC : C ∈ c.binaryClauses (present c.relation)) :
    (C.1.neg, C.2) ∈ I.implicationArcs present :=
  Multiset.mem_bind.mpr ⟨c, hc, Multiset.mem_bind.mpr ⟨C, hC, by simp⟩⟩

omit [Fintype V] in
/-- The complementary implication arc of the same clause. -/
theorem Instance.binaryClause_second_arc {c : Constraint V} (hc : c ∈ I)
    {C : BinaryClause V} (hC : C ∈ c.binaryClauses (present c.relation)) :
    (C.2.neg, C.1) ∈ I.implicationArcs present :=
  Multiset.mem_bind.mpr ⟨c, hc, Multiset.mem_bind.mpr ⟨C, hC, by simp⟩⟩

/-- For any retained clause, no feasible root can reach the negations of both literals. -/
theorem Instance.disjoint_reachingRoots_of_binaryClause (hIJ : I ≤ J)
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    {c : Constraint V} (hc : c ∈ I) {C : BinaryClause V}
    (hC : C ∈ c.binaryClauses (present c.relation)) :
    Disjoint (I.reachingRoots J present C.1.neg) (I.reachingRoots J present C.2.neg) := by
  rw [Finset.disjoint_left]
  intro r h₁ h₂
  obtain ⟨⟨x, hx, hr⟩, ⟨P⟩⟩ := (I.mem_reachingRoots J present r C.1.neg).mp h₁
  obtain ⟨_, ⟨Q⟩⟩ := (I.mem_reachingRoots J present r C.2.neg).mp h₂
  have hIx := Instance.isSolution_of_le hIJ hx
  have hf₁ := (C.1.holds_neg_iff x).mp (I.holds_of_implicationPath hF hIx P.reachable hr)
  have hf₂ := (C.2.holds_neg_iff x).mp (I.holds_of_implicationPath hF hIx Q.reachable hr)
  have htrue := (c.binaryClauses_correct (present c.relation) (hF c hc) x).mp (hIx c hc) C hC
  exact htrue.elim hf₁ hf₂

/-- A violation of a retained clause forces its negated literals' positive scores
to differ by at most one. -/
theorem Instance.neg_score_gap_of_binaryClause_violation (hJ : J.Satisfiable)
    (hδ : ∀ r, 0 < δ r) {c : Constraint V} (hc : c ∈ I) {C : BinaryClause V}
    (hC : C ∈ c.binaryClauses (present c.relation))
    (hbad : ¬ C.Holds (I.bijunctiveAssignment J present δ)) :
    ∃ s t : ℝ, I.bijunctiveScore J present δ C.1.neg = ↑s ∧
      I.bijunctiveScore J present δ C.2.neg = ↑t ∧ s ≤ t + 1 ∧ t ≤ s + 1 := by
  have hnot₁ : ¬ C.1.Holds (I.bijunctiveAssignment J present δ) := fun h => hbad (Or.inl h)
  have hnot₂ : ¬ C.2.Holds (I.bijunctiveAssignment J present δ) := fun h => hbad (Or.inr h)
  have h₁ := Instance.bijunctiveScore_neg_pos_of_not_holds hJ hδ hnot₁
  have h₂ := Instance.bijunctiveScore_neg_pos_of_not_holds hJ hδ hnot₂
  obtain ⟨s, hs⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt ((WithBot.bot_lt_coe 0).trans h₁))
  obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt ((WithBot.bot_lt_coe 0).trans h₂))
  have ha₁ := le_shiftedScore_of_arc (Instance.binaryClause_first_arc hc hC) hs.symm
  have ha₂ := le_shiftedScore_of_arc (Instance.binaryClause_second_arc hc hC) ht.symm
  have hle₁ := ha₁.trans (Instance.bijunctiveScore_le_neg_of_not_holds hnot₂)
  have hle₂ := ha₂.trans (Instance.bijunctiveScore_le_neg_of_not_holds hnot₁)
  rw [← ht, WithBot.coe_le_coe] at hle₁
  rw [← hs, WithBot.coe_le_coe] at hle₂
  exact ⟨s, t, hs.symm, ht.symm, by linarith, by linarith⟩

/-- Every finite literal score is realized by a root in the corresponding reachability set. -/
theorem Instance.exists_reachingRoot_of_score_ne_bot {a : SignedLiteral V}
    (h : I.bijunctiveScore J present δ a ≠ ⊥) :
    ∃ r ∈ I.reachingRoots J present a,
      shiftContribution (I.implicationArcs present) δ r a = I.bijunctiveScore J present δ a := by
  obtain ⟨r, hr, he⟩ := exists_root_of_shiftedScore_ne_bot h
  obtain ⟨P, _, _⟩ := exists_arcWalk_of_contribution_ne_bot (fun hb => h (he.symm.trans hb))
  exact ⟨r, (I.mem_reachingRoots J present r a).mpr ⟨(J.mem_feasibleRoots r).mp hr, ⟨P⟩⟩, he⟩

/-- A retained unit clause is always satisfied by the deterministic output at positive shifts. -/
theorem Instance.bijunctiveAssignment_holds_unit (hIJ : I ≤ J) (hJ : J.Satisfiable)
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    (hδ : ∀ r, 0 < δ r) {c : Constraint V} (hc : c ∈ I) {a : SignedLiteral V}
    (hC : (a, a) ∈ c.binaryClauses (present c.relation)) :
    a.Holds (I.bijunctiveAssignment J present δ) := by
  by_contra ha
  have hpos := Instance.bijunctiveScore_neg_pos_of_not_holds hJ hδ ha
  obtain ⟨r, hr, _⟩ := Instance.exists_reachingRoot_of_score_ne_bot
    (ne_of_gt ((WithBot.bot_lt_coe 0).trans hpos))
  have hd := Instance.disjoint_reachingRoots_of_binaryClause hIJ hF hc hC
  exact (Finset.disjoint_left.mp hd) hr hr

end FixedInstances

end

end Papers.arxiv_2609_32357
