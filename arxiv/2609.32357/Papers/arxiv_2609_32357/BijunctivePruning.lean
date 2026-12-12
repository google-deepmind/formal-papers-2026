/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BijunctiveCandidates
public import Papers.arxiv_2609_32357.BijunctivePathStability
public import Papers.arxiv_2609_32357.BijunctiveShiftLaw
public import Papers.arxiv_2609_32357.OffsetScorePruning

import Mathlib.Tactic

/-!
# Averaged effect of changing feasible roots

With the implication graph fixed, the expected number of bit changes is bounded
by the change of a monotone potential. Its summands are negative expected
harmonic numbers of the active positive-score candidate counts.
-/

namespace Papers.arxiv_2609_32357

public section

open MeasureTheory

variable {V : Type} [DecidableEq V]

/-- Both signs are feasible if the variable is absent from all constraint scopes. -/
theorem Instance.feasibleLiteral_of_not_nonisolated {I : Instance V} (hI : I.Satisfiable)
    {a : SignedLiteral V} (ha : a.1 ∉ I.nonisolatedVariables) : I.FeasibleLiteral a := by
  obtain ⟨x, hx⟩ := hI
  refine ⟨Function.update x a.1 a.2, fun c hc => ?_, ?_⟩
  · have hscope (i : Fin c.relation.arity) : c.scope i ≠ a.1 := by
      intro he
      exact ha ((I.mem_nonisolatedVariables a.1).mpr
        ⟨c, hc, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩⟩)
    have heq : (fun i => Function.update x a.1 a.2 (c.scope i)) = fun i => x (c.scope i) :=
      funext fun i => Function.update_of_ne (hscope i) _ _
    simpa only [Constraint.Satisfies, heq] using hx c hc
  · exact Function.update_self ..

private theorem first_eq_of_walk_to_isolated {I K : Instance V} (hIK : I ≤ K)
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {r a : SignedLiteral V} (ha : a.1 ∉ K.nonisolatedVariables)
    (P : ArcWalk (I.implicationArcs present) r a) : r.1 = a.1 := by
  cases P with
  | nil => rfl
  | cons P e =>
    have hnon := Instance.nonisolated_of_arc_target e.down
    exact (ha (Instance.nonisolatedVariables_mono hIK hnon)).elim

variable [Fintype V]

/-- Every base candidate for an isolated variable remains feasible in the larger instance. -/
theorem Instance.activeRoots_eq_univ_of_isolated {I K : Instance V} (hIK : I ≤ K)
    (hK : K.Satisfiable) {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    {v : V} (hv : v ∉ K.nonisolatedVariables) : I.activeRoots K present v = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro r
  apply (I.mem_activeRoots K present r).mpr
  have hr : r.val.1 = v := by
    rcases Finset.mem_union.mp r.property with h | h
    · obtain ⟨_, ⟨P⟩⟩ := (I.mem_reachingRoots I present r.val (v, true)).mp h
      exact first_eq_of_walk_to_isolated hIK hv P
    · obtain ⟨_, ⟨P⟩⟩ := (I.mem_reachingRoots I present r.val (v, false)).mp h
      exact first_eq_of_walk_to_isolated hIK hv P
  exact Instance.feasibleLiteral_of_not_nonisolated hK (hr.symm ▸ hv)

/-- The monotone potential for a chosen encompassing set of variables. The implication graph
does not vary as the root feasibility instance varies. -/
@[expose] noncomputable def Instance.bijunctivePruningPotential (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (β : ℝ)
    (U : Finset V) : ℝ :=
  -∑ v ∈ U, positiveRootHarmonic β (I.variableRootCost present v) (I.activeRoots J present v)

/-- The potential is nondecreasing under inclusion of the feasibility instance. -/
theorem Instance.bijunctivePruningPotential_mono (I : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (β : ℝ)
    (U : Finset V) : Monotone (fun J => I.bijunctivePruningPotential J present β U) := by
  intro J K hJK
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro v _
  exact positiveRootHarmonic_mono β _ (Instance.activeRoots_subset_of_le hJK present v)

/-- The potential's range has length at most the number of tracked variables times the
harmonic bound for the total number of literals. -/
theorem Instance.bijunctivePruningPotential_bounds (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) {β : ℝ} (hβ : 0 < β)
    (U : Finset V) :
    -((U.card : ℝ) * (1 + Real.log (Fintype.card (SignedLiteral V)))) ≤
        I.bijunctivePruningPotential J present β U ∧
      I.bijunctivePruningPotential J present β U ≤ 0 := by
  let H := 1 + Real.log (Fintype.card (SignedLiteral V))
  let f (v : V) := positiveRootHarmonic β (I.variableRootCost present v)
    (I.activeRoots J present v)
  have hupper (v : V) : f v ≤ H := by
    have hc : (I.activeRoots J present v).card ≤ Fintype.card (SignedLiteral V) :=
      (Finset.card_le_univ _).trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    have hmon := sub_nonneg.mp ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (cardinal_ratio_le_harmonic_sub hc))
    exact (positiveRootHarmonic_le_harmonic_card hβ _ _).trans
      (hmon.trans (harmonic_le_one_add_log _))
  have hnonneg (v : V) : 0 ≤ f v := by
    apply Finset.sum_nonneg
    intro A _
    apply mul_nonneg measureReal_nonneg
    have h := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (cardinal_ratio_le_harmonic_sub (Nat.zero_le (A ∩ I.activeRoots J present v).card))
    simpa only [harmonic_zero, Rat.cast_zero, sub_zero] using h
  constructor
  · apply neg_le_neg
    calc
      ∑ v ∈ U, f v ≤ ∑ _v ∈ U, H := Finset.sum_le_sum fun v _ => hupper v
      _ = (U.card : ℝ) * H := by simp
  · exact neg_nonpos.mpr (Finset.sum_nonneg fun v _ => hnonneg v)

private theorem instance_bit_change_measure_le {I J K : Instance V} (hIJ : I ≤ J) (hJK : J ≤ K)
    (hK : K.Satisfiable) {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    {β : ℝ} (hβ : 0 < β) (v : V) :
    (expShiftLaw (SignedLiteral V) β).real
      {δ | I.bijunctiveAssignment J present δ v ≠ I.bijunctiveAssignment K present δ v} ≤
        positiveRootHarmonic β (I.variableRootCost present v) (I.activeRoots J present v) -
          positiveRootHarmonic β (I.variableRootCost present v) (I.activeRoots K present v) := by
  let Ω := I.variableRoots present v
  let S := I.activeRoots J present v
  let T := I.activeRoots K present v
  let d := I.variableRootCost present v
  let tag := I.variableRootSign present v
  let E : Set (↥Ω → ℝ) := {s | offsetTagAssignment S d tag s ≠ offsetTagAssignment T d tag s}
  let proj (δ : SignedLiteral V → ℝ) (r : ↥Ω) := δ r.val
  have hm : MeasurableSet E := (measurableSet_eq_fun (measurable_offsetTagAssignment S d tag)
    (measurable_offsetTagAssignment T d tag)).compl
  have he : {δ | I.bijunctiveAssignment J present δ v ≠ I.bijunctiveAssignment K present δ v} =
      proj ⁻¹' E := by
    ext δ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, S, T, d, tag, proj,
      Instance.bijunctiveAssignment_eq_offsetTagAssignment hIJ hF,
      Instance.bijunctiveAssignment_eq_offsetTagAssignment (hIJ.trans hJK) hF]
    rfl
  rw [he, (measurePreserving_restrict_expShiftLaw hβ Ω).measureReal_preimage hm.nullMeasurableSet]
  exact offsetTagAssignment_changeProb_le hβ d (I.variableRootCost_nonneg present v) tag
    (Instance.activeRoots_subset_of_le hJK present v)
    (Instance.exists_activeRoot_cost_zero (hIJ.trans hJK) hK hF v)

/-- A shared-shift comparison with fixed arcs is bounded by the increase in the potential. -/
theorem wasserstein_bijunctive_pruning_le {I J K : Instance V} (hIJ : I ≤ J) (hJK : J ≤ K)
    (hK : K.Satisfiable) {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    {β : ℝ} (hβ : 0 < β) {U : Finset V} (hU : K.nonisolatedVariables ⊆ U) :
    wasserstein (I.bijunctiveShiftLaw J present hβ) (I.bijunctiveShiftLaw K present hβ) ≤
      I.bijunctivePruningPotential K present β U - I.bijunctivePruningPotential J present β U := by
  let μ := expShiftLaw (SignedLiteral V) β
  let _ : IsProbabilityMeasure μ := expShiftLaw_isProbabilityMeasure _ hβ
  let R (J : Instance V) (v : V) :=
    positiveRootHarmonic β (I.variableRootCost present v) (I.activeRoots J present v)
  apply (wasserstein_bijunctiveShiftLaw_le I J I K present hβ).trans
  rw [integral_hammingDist_eq_sum_measureReal μ (I.measurable_bijunctiveAssignment J present)
    (I.measurable_bijunctiveAssignment K present)]
  calc
    _ ≤ ∑ v, if v ∈ U then R J v - R K v else 0 := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : v ∈ U
      · rw [ite_eq_left hv]
        exact instance_bit_change_measure_le hIJ hJK hK hF hβ v
      · rw [ite_eq_right hv]
        have hK' := Instance.activeRoots_eq_univ_of_isolated (hIJ.trans hJK) hK
          (present := present) (fun h => hv (hU h))
        have hJ' : I.activeRoots J present v = Finset.univ := Finset.eq_univ_of_forall fun r =>
          Instance.activeRoots_subset_of_le hJK present v (hK'.symm ▸ Finset.mem_univ r)
        have hnil : {δ | I.bijunctiveAssignment J present δ v ≠
            I.bijunctiveAssignment K present δ v} = ∅ := by
          ext δ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            Instance.bijunctiveAssignment_eq_offsetTagAssignment hIJ hF,
            Instance.bijunctiveAssignment_eq_offsetTagAssignment (hIJ.trans hJK) hF, hJ', hK',
            ne_self_iff_false]
        rw [hnil, measureReal_empty]
    _ = _ := by
      simp [R, Instance.bijunctivePruningPotential, Finset.sum_sub_distrib]
      ring

end

end Papers.arxiv_2609_32357
