/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BijunctiveScores
public import Papers.arxiv_2609_32357.ExponentialShifts

import Mathlib.Tactic

/-!
# Clause violation probability for the bijunctive algorithm

The deterministic geometry of negated literal scores identifies a fixed family
of independent shifted exponentials to which the gap bound applies.
-/

namespace Papers.arxiv_2609_32357

public section

open MeasureTheory

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Candidate roots reaching either negated literal. -/
@[expose] noncomputable def Instance.clauseRoots (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity)))
    (C : BinaryClause V) : Finset (SignedLiteral V) :=
  I.reachingRoots J present C.1.neg ∪ I.reachingRoots J present C.2.neg

/-- A root's target in the clause comparison. The two possible root sets are disjoint
for a retained clause. -/
@[expose] noncomputable def Instance.clauseRootTarget (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity)))
    (C : BinaryClause V) (r : ↥(I.clauseRoots J present C)) : SignedLiteral V :=
  if r.val ∈ I.reachingRoots J present C.1.neg then C.1.neg else C.2.neg

private theorem clauseRootTarget_mem {I J : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {C : BinaryClause V} (r : ↥(I.clauseRoots J present C)) :
    r.val ∈ I.reachingRoots J present (I.clauseRootTarget J present C r) := by
  unfold Instance.clauseRootTarget
  split_ifs with hr
  · exact hr
  · exact (Finset.mem_union.mp r.property).resolve_left hr

/-- The target is reachable for every root in the comparison. -/
theorem clauseRootDist_ne_top {I J : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {C : BinaryClause V} (r : ↥(I.clauseRoots J present C)) :
    arcDistance (I.implicationArcs present) r.val (I.clauseRootTarget J present C r) ≠ ⊤ :=
  fun h => (arcDistance_eq_top_iff _ _ _).mp h ((Instance.mem_reachingRoots ..).mp
    (clauseRootTarget_mem r)).2

/-- The finite distance to the root's corresponding negated literal. -/
@[expose] noncomputable def Instance.clauseRootCost (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity)))
    (C : BinaryClause V) (r : ↥(I.clauseRoots J present C)) : ℝ :=
  ((arcDistance (I.implicationArcs present) r.val (I.clauseRootTarget J present C r)).untop
    (clauseRootDist_ne_top r) : ℕ)

theorem Instance.shiftContribution_clauseRoot {I J : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {C : BinaryClause V} (r : ↥(I.clauseRoots J present C)) (δ : SignedLiteral V → ℝ) :
    shiftContribution (I.implicationArcs present) δ r.val (I.clauseRootTarget J present C r) =
      ↑(δ r.val - I.clauseRootCost J present C r) :=
  shiftContribution_eq_of_distance (WithTop.coe_untop _ (clauseRootDist_ne_top r)).symm δ

/-- A violated clause has a winning root and a distinct competitor at most one unit behind. -/
theorem Instance.clauseRoot_near_tie_of_violation {I J : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {δ : SignedLiteral V → ℝ} (hIJ : I ≤ J) (hJ : J.Satisfiable)
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    (hδ : ∀ r, 0 < δ r) {c : Constraint V} (hc : c ∈ I) {C : BinaryClause V}
    (hC : C ∈ c.binaryClauses (present c.relation))
    (hbad : ¬ C.Holds (I.bijunctiveAssignment J present δ)) :
    (fun r : ↥(I.clauseRoots J present C) => δ r.val) ∈
      smallShiftGap (I.clauseRootCost J present C) 1 := by
  classical
  obtain ⟨s, t, hs, ht, hst, hts⟩ :=
    Instance.neg_score_gap_of_binaryClause_violation hJ hδ hc hC hbad
  obtain ⟨a, ha, he₁⟩ := Instance.exists_reachingRoot_of_score_ne_bot (hs ▸ WithBot.coe_ne_bot)
  obtain ⟨b, hb, he₂⟩ := Instance.exists_reachingRoot_of_score_ne_bot (ht ▸ WithBot.coe_ne_bot)
  let r : ↥(I.clauseRoots J present C) := ⟨a, Finset.mem_union_left _ ha⟩
  let q : ↥(I.clauseRoots J present C) := ⟨b, Finset.mem_union_right _ hb⟩
  have hdis := Instance.disjoint_reachingRoots_of_binaryClause hIJ hF hc hC
  have hb' : b ∉ I.reachingRoots J present C.1.neg :=
    fun hh => (Finset.disjoint_left.mp hdis) hh hb
  have hne : r ≠ q := by
    intro he
    have he' : a = b := congrArg Subtype.val he
    exact hb' (he' ▸ ha)
  have htarget₁ : I.clauseRootTarget J present C r = C.1.neg := by
    simp only [Instance.clauseRootTarget, r, ite_eq_left ha]
  have htarget₂ : I.clauseRootTarget J present C q = C.2.neg := by
    simp only [Instance.clauseRootTarget, q, ite_eq_right hb']
  have hval₁ : δ r.val - I.clauseRootCost J present C r = s := by
    apply WithBot.coe_inj.mp
    rw [← Instance.shiftContribution_clauseRoot r δ, htarget₁]
    exact he₁.trans hs
  have hval₂ : δ q.val - I.clauseRootCost J present C q = t := by
    apply WithBot.coe_inj.mp
    rw [← Instance.shiftContribution_clauseRoot q δ, htarget₂]
    exact he₂.trans ht
  have hmax (k : ↥(I.clauseRoots J present C)) :
      δ k.val - I.clauseRootCost J present C k ≤ max s t := by
    have hk := (I.mem_reachingRoots J present k.val _).mp (clauseRootTarget_mem k)
    have hbound : shiftContribution (I.implicationArcs present) δ k.val
        (I.clauseRootTarget J present C k) ≤
          I.bijunctiveScore J present δ (I.clauseRootTarget J present C k) :=
      Finset.le_sup (f := fun u => shiftContribution (I.implicationArcs present) δ u
        (I.clauseRootTarget J present C k)) ((J.mem_feasibleRoots k.val).mpr hk.1)
    rw [Instance.shiftContribution_clauseRoot k δ, Instance.clauseRootTarget] at hbound
    split_ifs at hbound with h
    · rw [hs, WithBot.coe_le_coe] at hbound
      exact hbound.trans (le_max_left _ _)
    · rw [ht, WithBot.coe_le_coe] at hbound
      exact hbound.trans (le_max_right _ _)
  rcases le_total s t with h | h
  · refine ⟨q, r, hne.symm, fun k => ?_, ?_⟩
    · simpa only [hval₂, max_eq_right h] using hmax k
    · simpa only [hval₁, hval₂] using hts
  · refine ⟨r, q, hne, fun k => ?_, ?_⟩
    · simpa only [hval₁, max_eq_left h] using hmax k
    · simpa only [hval₁, hval₂] using hst

/-- At fixed nested subinstances, each retained binary clause is violated with probability
at most the exponential shift rate. -/
theorem Instance.bijunctiveClause_violation_le {I J : Instance V}
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hIJ : I ≤ J) (hJ : J.Satisfiable)
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    {c : Constraint V} (hc : c ∈ I) {C : BinaryClause V}
    (hC : C ∈ c.binaryClauses (present c.relation)) {β : ℝ} (hβ : 0 < β) :
    (expShiftLaw (SignedLiteral V) β).real
      {δ | ¬ C.Holds (I.bijunctiveAssignment J present δ)} ≤ β := by
  classical
  let Ω := I.clauseRoots J present C
  let U := smallShiftGap (I.clauseRootCost J present C) 1
  let f (δ : SignedLiteral V → ℝ) (r : ↥Ω) := δ r.val
  let μ := expShiftLaw (SignedLiteral V) β
  let _ : IsProbabilityMeasure μ := expShiftLaw_isProbabilityMeasure _ hβ
  have hsub : {δ | ¬ C.Holds (I.bijunctiveAssignment J present δ)} ≤ᵐ[μ] f ⁻¹' U :=
    (expShiftLaw_ae_pos hβ).mono fun _ hδ hv =>
      Instance.clauseRoot_near_tie_of_violation hIJ hJ hF hδ hc hC hv
  calc
    _ ≤ μ.real (f ⁻¹' U) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ = (expShiftLaw ↥Ω β).real U := (measurePreserving_restrict_expShiftLaw hβ Ω)
      |>.measureReal_preimage (measurableSet_smallShiftGap _ _).nullMeasurableSet
    _ ≤ β := by
      by_cases hcard : 2 ≤ Fintype.card ↥Ω
      · simpa only [mul_one] using expShiftLaw_smallShiftGap_le_mul hcard hβ
          (I.clauseRootCost J present C) 1 zero_le_one
      · have hempty : U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨a, b, hab, _⟩ =>
          hcard (Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩)
        rw [hempty, measureReal_empty]
        exact hβ.le

end

end Papers.arxiv_2609_32357
