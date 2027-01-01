/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BijunctiveClauseBound
public import Papers.arxiv_2609_32357.BijunctivePathBounds
public import Papers.arxiv_2609_32357.NestedRetentionLaw

import Mathlib.Tactic

/-!
# Approximation guarantee for the bijunctive algorithm

A retained constraint contributes at most its clause count times the shift
rate in expected violations. Constraints omitted at the first threshold
contribute at most their number, and independent retention controls that number.
-/

namespace Papers.arxiv_2609_32357

public section

open MeasureTheory

/-- A well-formed bijunctive language admits fixed binary presentations with a common
positive bound on their lengths. -/
theorem Language.exists_bounded_binaryPresentation {Γ : Language} (hΓ : Γ.WellFormed)
    (hB : Γ.Bijunctive) :
    ∃ (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (b : ℕ),
      0 < b ∧ (∀ R ∈ Γ, ∀ a, a ∈ R.tuples ↔ ∀ C ∈ present R, C.Holds a) ∧
        ∀ R ∈ Γ, (present R).length ≤ b := by
  classical
  have hlocal (R : ↥Γ) :=
    BooleanRelation.exists_binaryPresentation (hB R R.property) (hΓ.2 R R.property).2
  choose pres hpres using hlocal
  let present (R : BooleanRelation) : List (BinaryClause (Fin R.arity)) :=
    if h : R ∈ Γ then pres ⟨R, h⟩ else []
  let b := max 1 (Γ.sup (fun R => (present R).length))
  refine ⟨present, b, (Nat.zero_lt_succ 0).trans_le (le_max_left _ _), ?_, ?_⟩
  · intro R hR
    simpa only [present, dite_eq_left hR] using hpres ⟨R, hR⟩
  · intro R hR
    exact (Finset.le_sup (f := fun R => (present R).length) hR).trans (le_max_right _ _)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Expected violations for fixed nested subinstances, with the remaining constraints
charged at most one per omitted occurrence. -/
theorem expectedViolations_bijunctiveShiftLaw_le {M I J : Instance V} (hIM : I ≤ M)
    (hIJ : I ≤ J) (hJ : J.Satisfiable)
    {present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))}
    (hF : ∀ c ∈ I, ∀ a, a ∈ c.relation.tuples ↔ ∀ C ∈ present c.relation, C.Holds a)
    {b : ℕ} (hcount : ∀ c ∈ I, (present c.relation).length ≤ b) {β : ℝ} (hβ : 0 < β) :
    expectedViolations M (I.bijunctiveShiftLaw J present hβ) ≤
      ((b : ℝ) * β) * I.card + ((M.card : ℝ) - I.card) := by
  classical
  let μ := expShiftLaw (SignedLiteral V) β
  let _ : IsProbabilityMeasure μ := expShiftLaw_isProbabilityMeasure _ hβ
  let A := I.bijunctiveAssignment J present
  let Bad (c : Constraint V) : Set (SignedLiteral V → ℝ) := {δ | ¬ c.Satisfies (A δ)}
  have hbad_meas (c : Constraint V) : MeasurableSet (Bad c) :=
    (I.measurable_bijunctiveAssignment J present)
      (Set.to_countable {x | ¬ c.Satisfies x}).measurableSet
  have hcost (δ : SignedLiteral V → ℝ) : (M.violations (A δ) : ℝ) =
      (M.map fun c => (Bad c).indicator (fun _ => (1 : ℝ)) δ).sum := by
    simpa only [Instance.violations, Bad, Set.indicator_apply, Set.mem_ofPred_eq] using
      (sum_map_indicator_one M (fun c => ¬ c.Satisfies (A δ))).symm
  have hmeasure (c : Constraint V) (hc : c ∈ I) : μ.real (Bad c) ≤ b * β := by
    let F := (c.binaryClauses (present c.relation)).toFinset
    let E (C : BinaryClause V) : Set (SignedLiteral V → ℝ) := {δ | ¬ C.Holds (A δ)}
    have hsub : Bad c ⊆ ⋃ C ∈ F, E C := by
      intro δ hδ
      change ¬ c.Satisfies (A δ) at hδ
      rw [c.binaryClauses_correct (present c.relation) (hF c hc)] at hδ
      push Not at hδ
      obtain ⟨C, hC, hbad⟩ := hδ
      exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr hC, hbad⟩⟩
    have hlen : F.card ≤ b := (List.toFinset_card_le _).trans
      ((List.length_filter_le _ _).trans (by simpa only [List.length_map] using hcount c hc))
    calc
      _ ≤ μ.real (⋃ C ∈ F, E C) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ C ∈ F, μ.real (E C) := measureReal_biUnion_finset_le F E
      _ ≤ ∑ _C ∈ F, β := Finset.sum_le_sum fun C hC =>
        Instance.bijunctiveClause_violation_le hIJ hJ hF hc (List.mem_toFinset.mp hC) hβ
      _ = (F.card : ℝ) * β := by simp
      _ ≤ b * β := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hβ.le
  have hmeasure' (c : Constraint V) : μ.real (Bad c) ≤ 1 := by
    calc
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [measureReal_def]
  have heq : expectedViolations M (I.bijunctiveShiftLaw J present hβ) =
      (M.map fun c => μ.real (Bad c)).sum := by
    rw [expectedViolations, Instance.measure_bijunctiveShiftLaw]
    have hmeas : Measurable (fun δ => Hamming.toHamming (A δ)) :=
      (measurable_of_countable (Hamming.toHamming : (V → Bool) → HammingAssignment V)).comp
        (I.measurable_bijunctiveAssignment J present)
    rw [integral_map hmeas.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    simp only [Hamming.ofHamming_toHamming]
    change (∫ δ, (M.violations (A δ) : ℝ) ∂μ) = _
    simp_rw [hcost]
    rw [integral_multiset_map_sum μ M (fun c => (Bad c).indicator (fun _ => (1 : ℝ)))
      (fun c => (integrable_const _).indicator (hbad_meas c))]
    apply congrArg Multiset.sum
    exact Multiset.map_congr rfl (fun c _ => integral_indicator_one (hbad_meas c))
  let K := M - I
  have hsplit : I + K = M := add_tsub_cancel_of_le hIM
  rw [heq]
  calc
    _ = (I.map fun c => μ.real (Bad c)).sum + (K.map fun c => μ.real (Bad c)).sum := by
      rw [← hsplit, Multiset.map_add, Multiset.sum_add]
    _ ≤ (I.map fun _ => (b : ℝ) * β).sum + (K.map fun _ => (1 : ℝ)).sum :=
      add_le_add (Multiset.sum_map_le_sum_map _ _ hmeasure)
        (Multiset.sum_map_le_sum_map _ _ (fun c _ => hmeasure' c))
    _ = ((b : ℝ) * β) * I.card + ((M.card : ℝ) - I.card) := by
      simp [K, Multiset.card_sub hIM, Nat.cast_sub (Multiset.card_le_card hIM), mul_comm]

/-- The two-threshold algorithm with the shift rate of `def:alg-bijunctive`. -/
@[expose] noncomputable def bijunctiveRetentionAlgorithm
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (b : ℕ) (hb : 0 < b)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) : Algorithm :=
  fun I => nestedRetentionLaw I (1 - ε / 2) (by linarith) (by linarith)
    (fun E T => Instance.bijunctiveShiftLaw E (E + T) present (β := ε / (2 * (b : ℝ)))
      (div_pos hε (by positivity)))

/-- The approximation guarantee in the bijunctive upper bound. -/
theorem bijunctiveRetentionAlgorithm_approximates {Γ : Language}
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (b : ℕ) (hb : 0 < b)
    (hF : ∀ R ∈ Γ, ∀ a, a ∈ R.tuples ↔ ∀ C ∈ present R, C.Holds a)
    (hcount : ∀ R ∈ Γ, (present R).length ≤ b) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    Approximates (bijunctiveRetentionAlgorithm present b hb ε hε hε') Γ ε := by
  intro W _ _ I hI hI_sat
  let a := 1 - ε / 2
  let β := ε / (2 * (b : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hβ : 0 < β := div_pos hε (by positivity)
  let Law (E T : Instance W) := E.bijunctiveShiftLaw (E + T) present hβ
  let cost (E T : Instance W) := expectedViolations I (Law E T)
  change expectedViolations I (nestedRetentionLaw I a ha ha' Law) ≤ ε * I.card
  rw [expectedViolations, integral_nestedRetentionLaw]
  change retentionExpectation I (fun E => uniformRetentionExpectation (I - E) (cost E)) a ≤ _
  have hstep (E : Instance W) (hE : E ≤ I) :
      uniformRetentionExpectation (I - E) (cost E) ≤
        ((b : ℝ) * β) * I.card + ((I.card : ℝ) - E.card) := by
    let K := I - E
    let bound := ((b : ℝ) * β) * I.card + ((I.card : ℝ) - E.card)
    have hinner (T : Instance W) (hT : T ∈ K.powerset) : cost E T ≤ bound := by
      have hJ : E + T ≤ I := calc
        E + T ≤ E + K := add_le_add_right (Multiset.mem_powerset.mp hT) E
        _ = I := add_tsub_cancel_of_le hE
      have hβ' : 0 ≤ (b : ℝ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
      apply (expectedViolations_bijunctiveShiftLaw_le hE (le_self_add : E ≤ E + T)
        (Instance.satisfiable_of_le hJ hI_sat)
        (fun c hc => hF _ (hI c (Multiset.mem_of_le hE hc)))
        (fun c hc => hcount _ (hI c (Multiset.mem_of_le hE hc))) hβ).trans
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Multiset.card_le_card hE)) hβ') _
    calc
      _ ≤ (K.powerset.map fun T => averagedRetentionWeight 1 K T * bound).sum :=
        Multiset.sum_map_le_sum_map _ _ fun T hT => mul_le_mul_of_nonneg_left (hinner T hT)
          (averagedRetentionWeight_nonneg _ _ zero_le_one le_rfl)
      _ = bound := by
        rw [Multiset.sum_map_mul_right, averagedRetentionWeight_sum K one_pos, one_mul]
  apply (retentionExpectation_mono ha ha' hstep).trans
  rw [retentionExpectation_add_fun, retentionExpectation_const, retentionExpectation_missing]
  dsimp [a, β]
  have hb' : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  field_simp
  linarith

end

end Papers.arxiv_2609_32357
