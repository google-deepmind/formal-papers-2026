/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BijunctiveClauseBound
public import Papers.arxiv_2609_32357.OffsetScores

import Mathlib.Tactic

/-!
# Fixed candidate offsets for the root-set comparison

Each feasible root reaching a variable reaches at most one sign. The sign
and the distance are fixed by the implication graph, and increasing the
feasibility instance can only deactivate candidates.
-/

namespace Papers.arxiv_2609_32357

public section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The pair of signs of a variable. Its negated literals again give the two signs. -/
abbrev oppositeSigns (v : V) : BinaryClause V := ((v, false), (v, true))

/-- The fixed family of all feasible roots of the base instance reaching a sign of `v`. -/
noncomputable abbrev Instance.variableRoots (I : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (v : V) :
    Finset (SignedLiteral V) :=
  I.clauseRoots I present (oppositeSigns v)

/-- Roots still feasible in the larger instance. -/
noncomputable def Instance.activeRoots (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (v : V) :
    Finset ↥(I.variableRoots present v) := open scoped Classical in
  Finset.univ.filter (fun r => J.FeasibleLiteral r.val)

@[simp]
theorem Instance.mem_activeRoots (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) {v : V}
    (r : ↥(I.variableRoots present v)) :
    r ∈ I.activeRoots J present v ↔ J.FeasibleLiteral r.val := by
  simp [Instance.activeRoots]

/-- The fixed sign selected by this candidate. -/
noncomputable def Instance.variableRootSign (I : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (v : V)
    (r : ↥(I.variableRoots present v)) : Bool :=
  (I.clauseRootTarget I present (oppositeSigns v) r).2

/-- The fixed nonnegative offset of the candidate. -/
noncomputable abbrev Instance.variableRootCost (I : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (v : V)
    (r : ↥(I.variableRoots present v)) : ℝ :=
  I.clauseRootCost I present (oppositeSigns v) r

theorem Instance.variableRootCost_nonneg (I : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (v : V)
    (r : ↥(I.variableRoots present v)) : 0 ≤ I.variableRootCost present v r := by
  unfold Instance.variableRootCost Instance.clauseRootCost
  exact Nat.cast_nonneg _

private theorem target_eq_sign {I : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))} {v : V}
    (r : ↥(I.variableRoots present v)) :
    I.clauseRootTarget I present (oppositeSigns v) r = (v, I.variableRootSign present v r) := by
  unfold Instance.variableRootSign Instance.clauseRootTarget
  split_ifs <;> rfl

private theorem target_eq_of_reaching {I : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    {v : V} (r : ↥(I.variableRoots present v)) {b : Bool}
    (hb : r.val ∈ I.reachingRoots I present (v, b)) :
    I.clauseRootTarget I present (oppositeSigns v) r = (v, b) := by
  unfold Instance.clauseRootTarget
  change (if r.val ∈ I.reachingRoots I present (v, true) then (v, true) else (v, false)) = (v, b)
  cases b
  · have hn : r.val ∉ I.reachingRoots I present (v, true) := by
      intro htrue
      obtain ⟨hfeas, ⟨P⟩⟩ := (I.mem_reachingRoots _ _ _ _).mp htrue
      obtain ⟨_, ⟨Q⟩⟩ := (I.mem_reachingRoots _ _ _ _).mp hb
      exact Instance.not_reaches_opposite_of_feasible le_rfl hF hfeas
        ⟨P.reachable, Q.reachable⟩
    rw [ite_eq_right hn]
  · rw [ite_eq_left hb]

private theorem root_mem_variableRoots {I : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {v : V} {b : Bool} {r : SignedLiteral V} (hr : r ∈ I.reachingRoots I present (v, b)) :
    r ∈ I.variableRoots present v := by
  cases b
  · exact Finset.mem_union_right _ hr
  · exact Finset.mem_union_left _ hr

/-- The active set only shrinks when the larger subinstance gains constraints. -/
theorem Instance.activeRoots_subset_of_le {I J K : Instance V} (hJK : J ≤ K)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (v : V) :
    I.activeRoots K present v ⊆ I.activeRoots J present v := by
  intro r hr
  obtain ⟨x, hx, hv⟩ := (I.mem_activeRoots K present r).mp hr
  exact (I.mem_activeRoots J present r).mpr ⟨x, Instance.isSolution_of_le hJK hx, hv⟩

/-- The scores of a variable are maxima of its fixed tagged offsets on the active root set. -/
theorem Instance.bijunctiveScore_eq_offsetTagScore {I J : Instance V} (hIJ : I ≤ J)
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    (δ : SignedLiteral V → ℝ) (v : V) (b : Bool) :
    I.bijunctiveScore J present δ (v, b) =
      offsetTagScore (I.activeRoots J present v) (I.variableRootCost present v)
        (I.variableRootSign present v) (fun r => δ r.val) b := by
  classical
  apply le_antisymm
  · by_cases hfin : I.bijunctiveScore J present δ (v, b) ≠ ⊥
    · obtain ⟨r, hr, hmax⟩ := Instance.exists_reachingRoot_of_score_ne_bot hfin
      obtain ⟨⟨x, hx, hxr⟩, hpath⟩ := (I.mem_reachingRoots J present r (v, b)).mp hr
      have hrI := (I.mem_reachingRoots I present r (v, b)).mpr
        ⟨⟨x, Instance.isSolution_of_le hIJ hx, hxr⟩, hpath⟩
      let k : ↥(I.variableRoots present v) := ⟨r, root_mem_variableRoots hrI⟩
      have htarget := target_eq_of_reaching hF k hrI
      have hbit : I.variableRootSign present v k = b := congrArg Prod.snd htarget
      have hk : k ∈ (I.activeRoots J present v).filter
          (fun j => I.variableRootSign present v j = b) :=
        Finset.mem_filter.mpr ⟨(I.mem_activeRoots J present k).mpr ⟨x, hx, hxr⟩, hbit⟩
      have hscore := Instance.shiftContribution_clauseRoot k δ
      rw [htarget] at hscore
      exact (hmax.symm.trans hscore).le.trans
        (Finset.le_sup (f := fun j => (↑(δ j.val - I.variableRootCost present v j) : WithBot ℝ)) hk)
    · rw [not_ne_iff.mp hfin]
      exact bot_le
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hactive, hbit⟩ := Finset.mem_filter.mp hk
    have ht := target_eq_sign k
    rw [hbit] at ht
    have hcon := Instance.shiftContribution_clauseRoot k δ
    rw [ht] at hcon
    exact hcon.symm.le.trans (Finset.le_sup (f := fun r =>
      shiftContribution (I.implicationArcs present) δ r (v, b))
        ((J.mem_feasibleRoots k.val).mpr ((I.mem_activeRoots J present k).mp hactive)))

/-- The output bit agrees with the generic tagged maximum on the fixed candidates. -/
theorem Instance.bijunctiveAssignment_eq_offsetTagAssignment {I J : Instance V} (hIJ : I ≤ J)
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    (δ : SignedLiteral V → ℝ) (v : V) :
    I.bijunctiveAssignment J present δ v =
      offsetTagAssignment (I.activeRoots J present v) (I.variableRootCost present v)
        (I.variableRootSign present v) (fun r => δ r.val) := by
  simp only [Instance.bijunctiveAssignment, offsetTagAssignment,
    Instance.bijunctiveScore_eq_offsetTagScore hIJ hF]

/-- A satisfiable superset guarantees an active candidate at offset zero for every variable. -/
theorem Instance.exists_activeRoot_cost_zero {I J : Instance V} (hIJ : I ≤ J)
    (hJ : J.Satisfiable) {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a) (v : V) :
    ∃ r ∈ I.activeRoots J present v, I.variableRootCost present v r = 0 := by
  obtain ⟨x, hx⟩ := hJ
  let a : SignedLiteral V := (v, x v)
  have ha : J.FeasibleLiteral a := ⟨x, hx, rfl⟩
  have hwalk : Nonempty (ArcWalk (I.implicationArcs present) a a) := ⟨ArcWalk.nil a⟩
  have haI : a ∈ I.reachingRoots I present a := (I.mem_reachingRoots I present a a).mpr
    ⟨⟨x, Instance.isSolution_of_le hIJ hx, rfl⟩, hwalk⟩
  let r : ↥(I.variableRoots present v) := ⟨a, root_mem_variableRoots haI⟩
  refine ⟨r, (I.mem_activeRoots J present r).mpr ha, ?_⟩
  have ht : I.clauseRootTarget I present (oppositeSigns v) r = a :=
    target_eq_of_reaching hF r haI
  have hdist := arcDistance_self (I.implicationArcs present) a
  have hc := Instance.shiftContribution_clauseRoot r (fun _ => 0)
  rw [ht, shiftContribution_eq_of_distance hdist] at hc
  have hcost := WithBot.coe_inj.mp hc
  change (0 : ℝ) - ↑(0 : ℕ) = 0 - I.variableRootCost present v r at hcost
  norm_num at hcost
  linarith

end

end Papers.arxiv_2609_32357
