/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BijunctiveScores
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic

/-!
# Path changes under a constraint deletion

Holding feasible roots fixed, an output value changes only when a shortest
walk to its winning literal loses an arc. The multiset count of possible
deletions is bounded by the length of that walk.
-/

namespace Papers.arxiv_2609_32357

public section

variable {V : Type} [DecidableEq V]

/-- The variables appearing in at least one of the constraint scopes. -/
@[expose] def Instance.nonisolatedVariables (I : Instance V) : Finset V :=
  I.toFinset.biUnion Constraint.variables

theorem Instance.mem_nonisolatedVariables (I : Instance V) (v : V) :
    v ∈ I.nonisolatedVariables ↔ ∃ c ∈ I, v ∈ Constraint.variables c := by
  simp [Instance.nonisolatedVariables]

theorem Instance.nonisolatedVariables_mono {I K : Instance V} (hKI : K ≤ I) :
    K.nonisolatedVariables ⊆ I.nonisolatedVariables := by
  intro v hv
  obtain ⟨c, hc, hcv⟩ := (K.mem_nonisolatedVariables v).mp hv
  exact (I.mem_nonisolatedVariables v).mpr ⟨c, Multiset.mem_of_le hKI hc, hcv⟩

/-- The nonisolated variables are bounded by scope arity times the number of occurrences. -/
theorem Instance.nonisolatedVariables_card_le {Γ : Language} {I : Instance V} (hI : I.Over Γ) :
    I.nonisolatedVariables.card ≤ Γ.maxArity * I.card := by
  calc
    _ ≤ ∑ c ∈ I.toFinset, (Constraint.variables c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ I.toFinset, Γ.maxArity := Finset.sum_le_sum fun c hc =>
      (c.variables_card_le_arity).trans (Language.arity_le_maxArity (hI c (by simpa using hc)))
    _ ≤ Γ.maxArity * I.card := by
      simpa [mul_comm] using Nat.mul_le_mul_left Γ.maxArity I.toFinset_card_le

/-- The target of every implication arc is a nonisolated variable. -/
theorem Instance.nonisolated_of_arc_target {I : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {a b : SignedLiteral V} (hab : (a, b) ∈ I.implicationArcs present) :
    b.1 ∈ I.nonisolatedVariables := by
  obtain ⟨c, hc, hab'⟩ := Multiset.mem_bind.mp hab
  obtain ⟨C, hC, hab''⟩ := Multiset.mem_bind.mp hab'
  have hscope (i : Fin c.relation.arity) : c.scope i ∈ Constraint.variables c :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hC).1
  apply (I.mem_nonisolatedVariables b.1).mpr
  refine ⟨c, hc, ?_⟩
  rcases List.mem_cons.mp hab'' with he | he
  · cases he
    exact hscope D.2.1
  · have he' := List.mem_singleton.mp he
    cases he'
    exact hscope D.1.1

/-- Inclusion of constraint multisets preserves inclusion of their implication arcs. -/
theorem Instance.implicationArcs_subset_of_le {I K : Instance V} (hKI : K ≤ I)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) :
    K.implicationArcs present ⊆ I.implicationArcs present := by
  intro e he
  obtain ⟨c, hc, he'⟩ := Multiset.mem_bind.mp he
  exact Multiset.mem_bind.mpr ⟨c, Multiset.mem_of_le hKI hc, he'⟩

private theorem arc_mem_after_erase_of_surviving_source {I : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {e : SignedLiteral V × SignedLiteral V} (he : e ∈ I.implicationArcs present)
    {c : Constraint V} (hc : c ∈ I.erase c) :
    e ∈ Instance.implicationArcs (I.erase c) present := by
  obtain ⟨d, hd, hab⟩ := Multiset.mem_bind.mp he
  by_cases hdc : d = c
  · exact Multiset.mem_bind.mpr ⟨d, hdc.symm ▸ hc, hab⟩
  · exact Multiset.mem_bind.mpr ⟨d, (Multiset.mem_erase_of_ne hdc).mpr hd, hab⟩

private theorem deleting_same_arc_implies_equal {I : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {e : SignedLiteral V × SignedLiteral V} (he : e ∈ I.implicationArcs present)
    {c d : Constraint V} (hc : e ∉ Instance.implicationArcs (I.erase c) present)
    (hd : e ∉ Instance.implicationArcs (I.erase d) present) : c = d := by
  obtain ⟨b, hb, hab⟩ := Multiset.mem_bind.mp he
  have heq (a : Constraint V) (ha : e ∉ Instance.implicationArcs (I.erase a) present) : b = a :=
    Classical.byContradiction fun h => ha (Multiset.mem_bind.mpr
      ⟨b, (Multiset.mem_erase_of_ne h).mpr hb, hab⟩)
  exact (heq c hc).symm.trans (heq d hd)

/-- At most as many constraint occurrences as walk steps can destroy a walk by deletion. -/
theorem Instance.card_deletions_losing_walk_le (I : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity)))
    {r a : SignedLiteral V} (P : ArcWalk (I.implicationArcs present) r a) :
    open scoped Classical in
    (I.filter fun c => ∃ e ∈ P.pairs, e ∉ Instance.implicationArcs (I.erase c) present).card ≤
      ArcWalk.length P := by
  classical
  let S : Multiset (Constraint V) := I.filter fun c =>
    ∃ e ∈ P.pairs, e ∉ Instance.implicationArcs (I.erase c) present
  have hnodup : S.Nodup := Multiset.nodup_iff_count_le_one.mpr fun c => by
    by_cases hc : c ∈ S
    · obtain ⟨e, he, hm⟩ := (Multiset.mem_filter.mp hc).2
      have herr : c ∉ I.erase c := fun h => hm
        (arc_mem_after_erase_of_surviving_source (P.mem_of_pair_mem he) h)
      have hz : (I.erase c).count c = 0 := Multiset.count_eq_zero.mpr herr
      rw [Multiset.count_erase_self] at hz
      exact (Multiset.count_le_of_le c (Multiset.filter_le _ _)).trans (by omega)
    · simp [Multiset.count_eq_zero.mpr hc]
  have hchoice (c : ↥S.toFinset) :
      ∃ e : ↥P.pairs.toFinset, e.val ∉ Instance.implicationArcs (I.erase c.val) present := by
    have hc := Multiset.mem_toFinset.mp c.property
    obtain ⟨e, he, h⟩ := (Multiset.mem_filter.mp hc).2
    exact ⟨⟨e, List.mem_toFinset.mpr he⟩, h⟩
  choose f hf using hchoice
  have hinj : Function.Injective f := by
    intro c d heq
    have he := P.mem_of_pair_mem (List.mem_toFinset.mp (f c).property)
    exact Subtype.ext (deleting_same_arc_implies_equal he (hf c) (heq ▸ hf d))
  have hc := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe] at hc
  rw [Multiset.toFinset_card_of_nodup hnodup] at hc
  exact hc.trans (List.toFinset_card_le P.pairs) |>.trans_eq (P.length_pairs)

section FixedShifts

variable [Fintype V]
variable {I J K : Instance V}
variable {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
variable {δ : SignedLiteral V → ℝ}

/-- A positive winning score admits a shortest walk shorter than its root's shift. -/
theorem Instance.exists_bijunctive_winning_walk (hJ : J.Satisfiable) (hδ : ∀ r, 0 < δ r) (v : V) :
    ∃ r ∈ J.feasibleRoots,
      ∃ P : ArcWalk (I.implicationArcs present) r (v, I.bijunctiveAssignment J present δ v),
        arcDistance (I.implicationArcs present) r (v, I.bijunctiveAssignment J present δ v) =
          ArcWalk.length P ∧
        shiftContribution (I.implicationArcs present) δ r
          (v, I.bijunctiveAssignment J present δ v) =
            I.bijunctiveScore J present δ (v, I.bijunctiveAssignment J present δ v) ∧
        (ArcWalk.length P : ℝ) < δ r := by
  let a : SignedLiteral V := (v, !(I.bijunctiveAssignment J present δ v))
  have ha : ¬ a.Holds (I.bijunctiveAssignment J present δ) := by
    simp [a, SignedLiteral.Holds]
  have hpos := Instance.bijunctiveScore_neg_pos_of_not_holds hJ hδ ha
  have hpos' : (↑(0 : ℝ) : WithBot ℝ) <
      I.bijunctiveScore J present δ (v, I.bijunctiveAssignment J present δ v) := by
    simpa only [a, SignedLiteral.neg, Bool.not_not] using hpos
  have hnot := ne_of_gt ((WithBot.bot_lt_coe 0).trans hpos')
  obtain ⟨r, hr, he⟩ := exists_root_of_shiftedScore_ne_bot hnot
  change shiftContribution (I.implicationArcs present) δ r
    (v, I.bijunctiveAssignment J present δ v) =
      I.bijunctiveScore J present δ (v, I.bijunctiveAssignment J present δ v) at he
  obtain ⟨P, hP, hs⟩ := exists_arcWalk_of_contribution_ne_bot (fun hb => hnot (he.symm.trans hb))
  rw [← he, hs, WithBot.coe_lt_coe] at hpos'
  exact ⟨r, hr, P, hP, he, sub_pos.mp hpos'⟩

/-- Keeping all the arcs on a winning shortest walk preserves the output bit when
the feasible-root set is held fixed. -/
theorem Instance.bijunctiveAssignment_eq_of_winning_walk (hKI : K ≤ I) (v : V)
    {r : SignedLiteral V} (hr : r ∈ J.feasibleRoots)
    (P : ArcWalk (I.implicationArcs present) r (v, I.bijunctiveAssignment J present δ v))
    (hP : arcDistance (I.implicationArcs present) r (v, I.bijunctiveAssignment J present δ v) =
      ArcWalk.length P)
    (hscore : shiftContribution (I.implicationArcs present) δ r
      (v, I.bijunctiveAssignment J present δ v) =
        I.bijunctiveScore J present δ (v, I.bijunctiveAssignment J present δ v))
    (hret : ∀ e ∈ P.pairs, e ∈ K.implicationArcs present) :
    K.bijunctiveAssignment J present δ v = I.bijunctiveAssignment J present δ v := by
  have hsub := Instance.implicationArcs_subset_of_le hKI present
  let a : SignedLiteral V := (v, I.bijunctiveAssignment J present δ v)
  have hdist := arcDistance_eq_of_shortest_retained hsub P hP hret
  have hcontrib : shiftContribution (K.implicationArcs present) δ r a =
      shiftContribution (I.implicationArcs present) δ r a := by
    rw [shiftContribution, shiftContribution, hdist]
  have hmono (l : SignedLiteral V) :
      K.bijunctiveScore J present δ l ≤ I.bijunctiveScore J present δ l :=
    shiftedScore_mono hsub J.feasibleRoots δ l
  have hscore' : K.bijunctiveScore J present δ a = I.bijunctiveScore J present δ a :=
    le_antisymm (hmono a) <| (hscore.symm.trans hcontrib.symm).le.trans
      (Finset.le_sup (f := fun b => shiftContribution (K.implicationArcs present) δ b a) hr)
  by_cases hpos : I.bijunctiveScore J present δ (v, false) <
      I.bijunctiveScore J present δ (v, true)
  · have hs : K.bijunctiveScore J present δ (v, true) =
        I.bijunctiveScore J present δ (v, true) := by
      simpa only [a, Instance.bijunctiveAssignment, decide_eq_true hpos] using hscore'
    have hlt := ((hmono (v, false)).trans_lt hpos).trans_le hs.ge
    simp only [Instance.bijunctiveAssignment, decide_eq_true hpos, decide_eq_true hlt]
  · have hs : K.bijunctiveScore J present δ (v, false) =
        I.bijunctiveScore J present δ (v, false) := by
      simpa only [a, Instance.bijunctiveAssignment, decide_eq_false_iff_not.mpr hpos] using hscore'
    have hle := ((hmono (v, true)).trans (le_of_not_gt hpos)).trans hs.ge
    simp only [Instance.bijunctiveAssignment, decide_eq_false_iff_not.mpr hpos,
      decide_eq_false_iff_not.mpr (not_lt_of_ge hle)]

private theorem card_bijunctive_path_changes_le (hJ : J.Satisfiable) (hδ : ∀ r, 0 < δ r)
    (M : ℝ) (hM : ∀ r, δ r ≤ M) (v : V) :
    (↑(I.filter (fun c => (Instance.bijunctiveAssignment (I.erase c) J present δ v) ≠
      I.bijunctiveAssignment J present δ v)).card : ℝ) ≤
        if v ∈ I.nonisolatedVariables then M else 0 := by
  obtain ⟨r, hr, P, hp, hscore, hlen⟩ := Instance.exists_bijunctive_winning_walk
    (I := I) (present := present) hJ hδ v
  have hlost (c : Constraint V) (hc : Instance.bijunctiveAssignment (I.erase c) J present δ v ≠
      I.bijunctiveAssignment J present δ v) :
      ∃ e ∈ P.pairs, e ∉ Instance.implicationArcs (I.erase c) present := by
    by_contra h
    apply hc
    apply Instance.bijunctiveAssignment_eq_of_winning_walk (Multiset.erase_le c I) v hr
      P hp hscore
    intro e he
    by_contra hm
    exact h ⟨e, he, hm⟩
  have hsub := Multiset.monotone_filter_right I hlost
  have hcard := (Multiset.card_le_card hsub).trans (I.card_deletions_losing_walk_le present P)
  by_cases hv : v ∈ I.nonisolatedVariables
  · rw [ite_eq_left hv]
    exact (Nat.cast_le.mpr hcard).trans (hlen.le.trans (hM r))
  · rw [ite_eq_right hv]
    have hzero : ArcWalk.length P = 0 := by
      cases P with
      | nil => rfl
      | cons P e => exact (hv (Instance.nonisolated_of_arc_target e.down)).elim
    exact Nat.cast_nonpos.mpr (Nat.le_zero.mp (hcard.trans_eq hzero))

/-- Summing a zero-one indicator over occurrences counts the filtered multiset. -/
theorem sum_map_indicator_one {C : Type} (E : Multiset C) (P : C → Prop)
    [DecidablePred P] :
    (E.map fun c => if P c then (1 : ℝ) else 0).sum = ((E.filter P).card : ℝ) := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih => by_cases h : P a <;> simp [h, ih, add_comm]

omit [DecidableEq V] in
private theorem sum_map_sum_comm {C : Type} (E : Multiset C) (f : C → V → ℝ) :
    (E.map fun c => ∑ v, f c v).sum = ∑ v, (E.map fun c => f c v).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons c E ih => simp [ih, Finset.sum_add_distrib]

/-- Summed Hamming disagreement caused by path changes at fixed shifts. -/
theorem Instance.sum_hammingDist_bijunctive_paths_le (hJ : J.Satisfiable) (hδ : ∀ r, 0 < δ r)
    (M : ℝ) (hM : ∀ r, δ r ≤ M) :
    (I.map fun c => (hammingDist (Instance.bijunctiveAssignment (I.erase c) J present δ)
      (I.bijunctiveAssignment J present δ) : ℝ)).sum ≤ (I.nonisolatedVariables.card : ℝ) * M := by
  classical
  let P (c : Constraint V) (v : V) : Prop :=
    Instance.bijunctiveAssignment (I.erase c) J present δ v ≠ I.bijunctiveAssignment J present δ v
  have hcard (c : Constraint V) :
      (hammingDist (Instance.bijunctiveAssignment (I.erase c) J present δ)
        (I.bijunctiveAssignment J present δ) : ℝ) = ∑ v, if P c v then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [hammingDist, P]
  simp_rw [hcard]
  rw [sum_map_sum_comm]
  simp_rw [sum_map_indicator_one]
  calc
    _ ≤ ∑ v, if v ∈ I.nonisolatedVariables then M else 0 :=
      Finset.sum_le_sum fun v _ => card_bijunctive_path_changes_le hJ hδ M hM v
    _ = (I.nonisolatedVariables.card : ℝ) * M := by simp

end FixedShifts

end

end Papers.arxiv_2609_32357
