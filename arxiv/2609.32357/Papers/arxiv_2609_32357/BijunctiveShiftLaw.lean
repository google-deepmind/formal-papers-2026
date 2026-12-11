/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BijunctiveScores
public import Papers.arxiv_2609_32357.ExponentialShifts
public import Papers.arxiv_2609_32357.Sensitivity

import Mathlib.Tactic

/-!
# Output laws and shared-shift couplings

For fixed subinstances, the scores select a Boolean assignment by measurable
comparisons of finitely many shifted real values. The same shifts couple every
such pair of output laws.
-/

namespace Papers.arxiv_2609_32357

public section

open MeasureTheory TauCeti

variable {V : Type}

private theorem measurableSet_shiftContribution_ne_bot {E : Multiset (V × V)} (r a : V) :
    MeasurableSet {δ : V → ℝ | shiftContribution E δ r a ≠ ⊥} := by
  by_cases h : Nonempty (ArcWalk E r a)
  · obtain ⟨P, hp, _⟩ := exists_arcWalk_shortest h
    simp [shiftContribution_eq_of_distance hp]
  · simp [shiftContribution_eq_bot_of_unreachable h]

private theorem measurableSet_shiftContribution_lt (E F : Multiset (V × V)) (r a s b : V) :
    MeasurableSet {δ : V → ℝ | shiftContribution E δ r a < shiftContribution F δ s b} := by
  by_cases hp : Nonempty (ArcWalk E r a)
  · obtain ⟨P, hp', _⟩ := exists_arcWalk_shortest hp
    by_cases hq : Nonempty (ArcWalk F s b)
    · obtain ⟨Q, hq', _⟩ := exists_arcWalk_shortest hq
      simp only [shiftContribution_eq_of_distance hp', shiftContribution_eq_of_distance hq',
        WithBot.coe_lt_coe]
      exact measurableSet_lt ((measurable_pi_apply r).sub_const _)
        ((measurable_pi_apply s).sub_const _)
    · simp [shiftContribution_eq_bot_of_unreachable hq]
  · by_cases hq : Nonempty (ArcWalk F s b)
    · obtain ⟨Q, hq', _⟩ := exists_arcWalk_shortest hq
      simp [shiftContribution_eq_bot_of_unreachable hp, shiftContribution_eq_of_distance hq']
    · simp [shiftContribution_eq_bot_of_unreachable hp, shiftContribution_eq_bot_of_unreachable hq]

/-- Every strict comparison of finite-family scores is a measurable event. -/
theorem measurableSet_shiftedScore_lt (E F : Multiset (V × V)) (S T : Finset V) (a b : V) :
    MeasurableSet {δ : V → ℝ | shiftedScore E S δ a < shiftedScore F T δ b} := by
  classical
  let U : T → Set (V → ℝ) := fun t => {δ | shiftContribution F δ t.val b ≠ ⊥} ∩
    ⋂ s : S, {δ | shiftContribution E δ s.val a < shiftContribution F δ t.val b}
  have he : {δ : V → ℝ | shiftedScore E S δ a < shiftedScore F T δ b} = ⋃ t : T, U t := by
    ext δ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, U, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      have hb : shiftedScore F T δ b ≠ ⊥ := ne_of_gt (bot_le.trans_lt h)
      obtain ⟨r, hr, he⟩ := exists_root_of_shiftedScore_ne_bot hb
      refine ⟨⟨r, hr⟩, fun h' => hb (he.symm.trans h'), fun s => ?_⟩
      rw [he]
      exact (Finset.le_sup (f := fun k => shiftContribution E δ k a) s.property).trans_lt h
    · rintro ⟨r, hr, h⟩
      have hlt : shiftedScore E S δ a < shiftContribution F δ r.val b :=
        (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr hr)).mpr (fun s hs => h ⟨s, hs⟩)
      exact hlt.trans_le (Finset.le_sup (f := fun k => shiftContribution F δ k b) r.property)
  rw [he]
  exact MeasurableSet.iUnion fun t => (measurableSet_shiftContribution_ne_bot t.val b).inter
    (MeasurableSet.iInter fun s => measurableSet_shiftContribution_lt E F s.val a t.val b)

variable [Fintype V] [DecidableEq V]

/-- The Boolean assignment sampled by exponential shifts is measurable. -/
theorem Instance.measurable_bijunctiveAssignment (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) :
    Measurable (I.bijunctiveAssignment J present) := by
  apply Measurable.of_eval
  intro v
  apply measurable_to_countable'
  intro b
  have h := measurableSet_shiftedScore_lt (I.implicationArcs present) (I.implicationArcs present)
    J.feasibleRoots J.feasibleRoots (v, false) (v, true)
  cases b
  · convert h.compl using 1
    ext δ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Instance.bijunctiveAssignment, Instance.bijunctiveScore]
    exact decide_eq_false_iff_not
  · convert h using 1
    ext δ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Instance.bijunctiveAssignment, Instance.bijunctiveScore]
    exact decide_eq_true_iff

private theorem measurable_bijunctive_hamming (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) :
    Measurable (fun δ => Hamming.toHamming (I.bijunctiveAssignment J present δ)) :=
  (measurable_of_countable (Hamming.toHamming : (V → Bool) → HammingAssignment V)).comp
    (I.measurable_bijunctiveAssignment J present)

/-- The assignment law for fixed nested subinstances and independent exponential shifts. -/
noncomputable def Instance.bijunctiveShiftLaw (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) {β : ℝ} (hβ : 0 < β) :
    OutputLaw V :=
  let P : ProbabilityMeasure (SignedLiteral V → ℝ) :=
    ⟨expShiftLaw (SignedLiteral V) β, expShiftLaw_isProbabilityMeasure _ hβ⟩
  OutputLaw.ofProbabilityMeasure (P.map (fun δ =>
    Hamming.toHamming (I.bijunctiveAssignment J present δ)))

theorem Instance.measure_bijunctiveShiftLaw (I J : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) {β : ℝ} (hβ : 0 < β) :
    (I.bijunctiveShiftLaw J present hβ).measure = (expShiftLaw (SignedLiteral V) β).map
      (fun δ => Hamming.toHamming (I.bijunctiveAssignment J present δ)) := by
  let P : ProbabilityMeasure (SignedLiteral V → ℝ) :=
    ⟨expShiftLaw (SignedLiteral V) β, expShiftLaw_isProbabilityMeasure _ hβ⟩
  rw [Instance.bijunctiveShiftLaw, OutputLaw.measure_ofProbabilityMeasure]
  change (P.map (fun δ => Hamming.toHamming (I.bijunctiveAssignment J present δ))).toMeasure = _
  exact ProbabilityMeasure.toMeasure_map P

/-- Coupling two runs on the same shifts bounds Wasserstein distance by their expected
Hamming disagreement. -/
theorem wasserstein_bijunctiveShiftLaw_le (I J K L : Instance V)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) {β : ℝ} (hβ : 0 < β) :
    wasserstein (I.bijunctiveShiftLaw J present hβ) (K.bijunctiveShiftLaw L present hβ) ≤
      ∫ δ, (hammingDist (I.bijunctiveAssignment J present δ)
        (K.bijunctiveAssignment L present δ) : ℝ) ∂expShiftLaw (SignedLiteral V) β := by
  let μ := expShiftLaw (SignedLiteral V) β
  let f (δ : SignedLiteral V → ℝ) := Hamming.toHamming (I.bijunctiveAssignment J present δ)
  let g (δ : SignedLiteral V → ℝ) := Hamming.toHamming (K.bijunctiveAssignment L present δ)
  let pair (δ : SignedLiteral V → ℝ) := (f δ, g δ)
  have hf : Measurable f := measurable_bijunctive_hamming I J present
  have hg : Measurable g := measurable_bijunctive_hamming K L present
  have hpair : Measurable pair := hf.prodMk hg
  have hπ : IsCoupling (μ.map pair) (I.bijunctiveShiftLaw J present hβ).measure
      (K.bijunctiveShiftLaw L present hβ).measure := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst hpair, Instance.measure_bijunctiveShiftLaw]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hpair, Instance.measure_bijunctiveShiftLaw]
      rfl
  have h := wasserstein_le_couplingCost _ _ _ hπ
  rw [integral_map hpair.aemeasurable (measurable_of_countable _).aestronglyMeasurable] at h
  simpa only [pair, f, g, Hamming.ofHamming_toHamming] using h

omit [DecidableEq V] in
/-- Hamming distance between measurable Boolean assignments is a bounded integrable cost. -/
theorem integrable_hammingDist_of_measurable {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω → V → Bool} (hf : Measurable f)
    (hg : Measurable g) : Integrable (fun ω => (hammingDist (f ω) (g ω) : ℝ)) μ := by
  classical
  let E (v : V) : Set Ω := {ω | f ω v ≠ g ω v}
  have hE (v : V) : MeasurableSet (E v) := (measurableSet_eq_fun (hf.eval (a := v))
    (hg.eval (a := v))).compl
  have hdist (ω : Ω) : (hammingDist (f ω) (g ω) : ℝ) =
      ∑ v, (E v).indicator (fun _ => (1 : ℝ)) ω := by
    simp only [Set.indicator_apply, E, Set.mem_ofPred_eq, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, hammingDist]
  simp_rw [hdist]
  exact integrable_finsetSum Finset.univ (fun v _ => (integrable_const _).indicator (hE v))

omit [DecidableEq V] in
/-- Expected Hamming disagreement is the sum of individual bit-disagreement probabilities. -/
theorem integral_hammingDist_eq_sum_measureReal {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω → V → Bool} (hf : Measurable f)
    (hg : Measurable g) :
    (∫ ω, (hammingDist (f ω) (g ω) : ℝ) ∂μ) = ∑ v, μ.real {ω | f ω v ≠ g ω v} := by
  classical
  let E (v : V) : Set Ω := {ω | f ω v ≠ g ω v}
  have hE (v : V) : MeasurableSet (E v) := (measurableSet_eq_fun (hf.eval (a := v))
    (hg.eval (a := v))).compl
  have hdist (ω : Ω) : (hammingDist (f ω) (g ω) : ℝ) =
      ∑ v, (E v).indicator (fun _ => (1 : ℝ)) ω := by
    simp only [Set.indicator_apply, E, Set.mem_ofPred_eq, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, hammingDist]
  simp_rw [hdist]
  rw [integral_finsetSum Finset.univ (fun v _ => (integrable_const _).indicator (hE v))]
  exact Finset.sum_congr rfl (fun v _ => integral_indicator_one (hE v))

end

end Papers.arxiv_2609_32357
