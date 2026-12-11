/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.CSP
public import Mathlib.InformationTheory.Hamming
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Assignment laws and average sensitivity

This file formalizes the randomized algorithms in §2.1 and the Wasserstein distance
and average sensitivity in §2.3 of arXiv:2609.32357v1.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open Filter MeasureTheory TauCeti
open scoped ENNReal

/-- The space of Boolean assignments with the unnormalized Hamming metric. -/
abbrev HammingAssignment (V : Type) := Hamming (fun _ : V ↦ Bool)

/-- On Boolean assignments, use the Borel sigma algebra of Hamming distance. -/
scoped instance hammingAssignmentMeasurableSpace (V : Type) [Fintype V] :
    MeasurableSpace (HammingAssignment V) :=
  borel _

scoped instance hammingAssignmentBorelSpace (V : Type) [Fintype V] :
    BorelSpace (HammingAssignment V) :=
  ⟨rfl⟩

scoped instance hammingAssignmentSecondCountable (V : Type) [Fintype V] :
    SecondCountableTopology (HammingAssignment V) := by
  classical
  infer_instance

/-- Probability laws on the finite Boolean assignment space, with finite first moment. -/
abbrev OutputLaw (V : Type) [Fintype V] := WassersteinSpace 1 (HammingAssignment V)

namespace OutputLaw

variable {V : Type} [Fintype V]

/-- The probability measure of an output law. -/
@[expose] def measure (μ : OutputLaw V) : Measure (HammingAssignment V) :=
  μ.toProbabilityMeasure.toMeasure

instance measure_isProbabilityMeasure (μ : OutputLaw V) :
    IsProbabilityMeasure μ.measure :=
  inferInstanceAs (IsProbabilityMeasure μ.toProbabilityMeasure.toMeasure)

/-- Every distribution on Boolean assignments automatically has finite first moment. -/
def ofProbabilityMeasure (μ : ProbabilityMeasure (HammingAssignment V)) : OutputLaw V := by
  classical
  exact WassersteinSpace.mk μ (hasFiniteMoment_of_boundedSpace μ.toMeasure)

@[simp]
theorem measure_ofProbabilityMeasure (μ : ProbabilityMeasure (HammingAssignment V)) :
    (ofProbabilityMeasure μ).measure = μ.toMeasure := by
  rw [ofProbabilityMeasure, measure, WassersteinSpace.coe_mk]

/-- The law of a deterministic Boolean assignment. -/
def dirac (x : V → Bool) : OutputLaw V :=
  ofProbabilityMeasure (diracProba (Hamming.toHamming x))

@[simp]
theorem measure_dirac (x : V → Bool) :
    (dirac x).measure = Measure.dirac (Hamming.toHamming x) := by
  rw [dirac, measure_ofProbabilityMeasure]
  rfl

/-- A law is supported on a predicate if it holds with probability one. -/
@[expose] def SupportedOn (μ : OutputLaw V) (P : (V → Bool) → Prop) : Prop :=
  ∀ᵐ x ∂μ.measure, P (Hamming.ofHamming x)

@[simp]
theorem dirac_supportedOn_iff (x : V → Bool) (P : (V → Bool) → Prop) :
    (dirac x).SupportedOn P ↔ P x := by
  simp [SupportedOn, ae_dirac_eq]

end OutputLaw

section Wasserstein

variable {V : Type} [Fintype V]

local instance : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

/-- The real-valued 1-Wasserstein distance for unnormalized Hamming cost. -/
@[expose] def wasserstein (μ ν : OutputLaw V) : ℝ :=
  dist μ ν

theorem wasserstein_nonneg (μ ν : OutputLaw V) : 0 ≤ wasserstein μ ν :=
  dist_nonneg

@[simp]
theorem wasserstein_self (μ : OutputLaw V) : wasserstein μ μ = 0 :=
  dist_self _

theorem wasserstein_comm (μ ν : OutputLaw V) : wasserstein μ ν = wasserstein ν μ :=
  dist_comm _ _

theorem wasserstein_triangle (μ ν ρ : OutputLaw V) :
    wasserstein μ ρ ≤ wasserstein μ ν + wasserstein ν ρ :=
  dist_triangle _ _ _

/-- The assignment distance agrees with the transport cost for Hamming distance. -/
theorem wasserstein_eq_transportCost (μ ν : OutputLaw V) :
    wasserstein μ ν =
      (transportCost (fun z ↦ edist z.1 z.2) μ.measure ν.measure).toReal := by
  rw [wasserstein, WassersteinSpace.dist_def, wassersteinEDist_one_eq_transportCost
    measurable_edist]
  rfl

private theorem couplingCost_eq_integral (π : Measure (HammingAssignment V × HammingAssignment V)) :
    (∫⁻ z, edist z.1 z.2 ∂π).toReal =
      ∫ z, (hammingDist (Hamming.ofHamming z.1) (Hamming.ofHamming z.2) : ℝ) ∂π := by
  rw [← integral_toReal measurable_edist.aemeasurable
    (Eventually.of_forall fun _ ↦ edist_lt_top _ _)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change (edist z.1 z.2).toReal = _
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Hamming.dist_eq_hammingDist]

private theorem couplingCost_ne_top (π : Measure (HammingAssignment V × HammingAssignment V))
    [IsProbabilityMeasure π] : (∫⁻ z, edist z.1 z.2 ∂π) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top (Fintype.card V)) ?_
  calc
    (∫⁻ z, edist z.1 z.2 ∂π) ≤ ∫⁻ (_ : HammingAssignment V × HammingAssignment V),
        (Fintype.card V : ℝ≥0∞) ∂π := by
          apply lintegral_mono
          intro z
          change edist z.1 z.2 ≤ (Fintype.card V : ℝ≥0∞)
          rw [edist_nndist, Hamming.nndist_eq_hammingDist, ENNReal.coe_natCast]
          exact_mod_cast hammingDist_le_card_fintype
    _ = _ := by simp

/-- The cost of any coupling bounds Wasserstein distance from above. -/
theorem wasserstein_le_couplingCost (μ ν : OutputLaw V)
    (π : Measure (HammingAssignment V × HammingAssignment V))
    (hπ : IsCoupling π μ.measure ν.measure) :
    wasserstein μ ν ≤
      ∫ z, (hammingDist (Hamming.ofHamming z.1) (Hamming.ofHamming z.2) : ℝ) ∂π := by
  rw [wasserstein_eq_transportCost, ← couplingCost_eq_integral]
  let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact ENNReal.toReal_mono (couplingCost_ne_top π) (transportCost_le_lintegral hπ _)

/-- A Hamming-cost coupling attains the Wasserstein distance. -/
theorem exists_wasserstein_optimal_coupling (μ ν : OutputLaw V) :
    ∃ π : Measure (HammingAssignment V × HammingAssignment V),
      IsCoupling π μ.measure ν.measure ∧
        wasserstein μ ν =
          ∫ z, (hammingDist (Hamming.ofHamming z.1) (Hamming.ofHamming z.2) : ℝ) ∂π := by
  obtain ⟨π, hπ⟩ := exists_isOptimalCoupling_edist μ.measure ν.measure
  refine ⟨π, hπ.toIsCoupling, ?_⟩
  rw [wasserstein_eq_transportCost, ← hπ.lintegral_eq, couplingCost_eq_integral]

/-- If every pair from the two supports is far apart, their laws are far apart. -/
theorem le_wasserstein_of_supportedOn (μ ν : OutputLaw V) (r : ℝ)
    {P Q : (V → Bool) → Prop}
    (hμ : μ.SupportedOn P) (hν : ν.SupportedOn Q)
    (hsep : ∀ x y, P x → Q y → r ≤ (hammingDist x y : ℝ)) :
    r ≤ wasserstein μ ν := by
  obtain ⟨π, hπ, hopt⟩ := exists_wasserstein_optimal_coupling μ ν
  have hbound : ∀ᵐ z ∂π, ENNReal.ofReal r ≤ edist z.1 z.2 := by
    filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae hμ,
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae hν] with z hz₁ hz₂
    rw [edist_dist, Hamming.dist_eq_hammingDist]
    exact ENNReal.ofReal_le_ofReal (hsep _ _ hz₁ hz₂)
  by_cases hr : 0 ≤ r
  · let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    rw [hopt, ← couplingCost_eq_integral, ← ENNReal.toReal_ofReal hr]
    apply ENNReal.toReal_mono (couplingCost_ne_top π)
    simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono_ae hbound
  · exact (le_of_not_ge hr).trans (wasserstein_nonneg μ ν)

/-- The Wasserstein distance of two deterministic outputs is their Hamming distance. -/
@[simp]
theorem wasserstein_dirac_dirac (x y : V → Bool) :
    wasserstein (OutputLaw.dirac x) (OutputLaw.dirac y) = hammingDist x y := by
  unfold wasserstein
  rw [WassersteinSpace.dist_def]
  change (wassersteinEDist 1 (OutputLaw.dirac x).measure (OutputLaw.dirac y).measure).toReal = _
  rw [OutputLaw.measure_dirac, OutputLaw.measure_dirac, wassersteinEDist_dirac_dirac one_ne_zero]
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Hamming.dist_eq_hammingDist,
    Hamming.ofHamming_toHamming, Hamming.ofHamming_toHamming]

end Wasserstein

/-- A randomized algorithm assigns an output law to each finite Boolean CSP instance. -/
abbrev Algorithm :=
  {V : Type} → [Fintype V] → [DecidableEq V] → Instance V → OutputLaw V

/-- A deterministic algorithm chooses a Boolean assignment for each instance. -/
abbrev DeterministicAlgorithm :=
  {V : Type} → [Fintype V] → [DecidableEq V] → Instance V → (V → Bool)

/-- Regard a deterministic algorithm as an algorithm returning point masses. -/
def DeterministicAlgorithm.toAlgorithm (A : DeterministicAlgorithm) : Algorithm :=
  fun I ↦ OutputLaw.dirac (A I)

/-- An exact solver almost surely returns a solution on every satisfiable instance over Γ. -/
@[expose] def Solves (A : Algorithm) (Γ : Language) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V),
    I.Over Γ → I.Satisfiable → (A I).SupportedOn I.IsSolution

theorem deterministic_solves_iff (A : DeterministicAlgorithm) (Γ : Language) :
    Solves A.toAlgorithm Γ ↔
      ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V),
        I.Over Γ → I.Satisfiable → I.IsSolution (A I) := by
  simp [Solves, DeterministicAlgorithm.toAlgorithm]

/-- The expected number of constraint violations, as in §2.1. -/
@[expose] def expectedViolations {V : Type} [Fintype V] (I : Instance V) (μ : OutputLaw V) : ℝ :=
  ∫ x, (I.violations (Hamming.ofHamming x) : ℝ) ∂μ.measure

theorem integrable_violations {V : Type} [Fintype V] (I : Instance V) (μ : OutputLaw V) :
    Integrable (fun x ↦ (I.violations (Hamming.ofHamming x) : ℝ)) μ.measure := by
  classical
  refine (integrable_const (I.card : ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)

/-- A (1-ε)-approximation violates at most an ε-fraction of constraints in expectation. -/
@[expose] def Approximates (A : Algorithm) (Γ : Language) (ε : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V),
    I.Over Γ → I.Satisfiable → expectedViolations I (A I) ≤ ε * I.card

/-- Average distance to the laws after deleting one uniformly chosen constraint occurrence. -/
def averageSensitivity (A : Algorithm) {V : Type} [Fintype V] [DecidableEq V]
    (I : Instance V) : ℝ :=
  if I = 0 then 0
  else (I.map fun c ↦ wasserstein (A I) (A (I.erase c))).sum / I.card

@[simp]
theorem averageSensitivity_empty (A : Algorithm) {V : Type} [Fintype V] [DecidableEq V] :
    averageSensitivity A (0 : Instance V) = 0 := by
  simp [averageSensitivity]

theorem averageSensitivity_eq_div (A : Algorithm) {V : Type} [Fintype V] [DecidableEq V]
    (I : Instance V) (hI : I ≠ 0) :
    averageSensitivity A I =
      (I.map fun c ↦ wasserstein (A I) (A (I.erase c))).sum / I.card := by
  simp [averageSensitivity, hI]

theorem averageSensitivity_nonneg (A : Algorithm) {V : Type} [Fintype V] [DecidableEq V]
    (I : Instance V) : 0 ≤ averageSensitivity A I := by
  by_cases hI : I = 0
  · simp [hI]
  rw [averageSensitivity_eq_div A I hI]
  refine div_nonneg (Multiset.sum_nonneg ?_) (Nat.cast_nonneg _)
  intro r hr
  obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hr
  exact wasserstein_nonneg _ _

theorem averageSensitivity_le (A : Algorithm) {V : Type} [Fintype V] [DecidableEq V]
    (I : Instance V) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ c ∈ I, wasserstein (A I) (A (I.erase c)) ≤ C) :
    averageSensitivity A I ≤ C := by
  by_cases hI : I = 0
  · simpa [hI] using hC
  rw [averageSensitivity_eq_div A I hI]
  have hcard : (0 : ℝ) < I.card := by
    exact_mod_cast Multiset.card_pos.mpr hI
  apply (div_le_iff₀ hcard).2
  have hsum := Multiset.sum_le_card_nsmul
    (I.map fun c ↦ wasserstein (A I) (A (I.erase c))) C (by
      intro r hr
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hr
      exact h c hc)
  simpa [nsmul_eq_mul, mul_comm] using hsum

theorem averageSensitivity_toAlgorithm_le (A : DeterministicAlgorithm) {V : Type}
    [Fintype V] [DecidableEq V] (I : Instance V) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ c ∈ I, (hammingDist (A I) (A (I.erase c)) : ℝ) ≤ C) :
    averageSensitivity A.toAlgorithm I ≤ C :=
  averageSensitivity_le A.toAlgorithm I C hC <| by
    simpa [DeterministicAlgorithm.toAlgorithm] using h

theorem averageSensitivity_toAlgorithm_eq_div (A : DeterministicAlgorithm) {V : Type}
    [Fintype V] [DecidableEq V] (I : Instance V) (hI : I ≠ 0) :
    averageSensitivity A.toAlgorithm I =
      (I.map fun c ↦ (hammingDist (A I) (A (I.erase c)) : ℝ)).sum / I.card := by
  rw [averageSensitivity_eq_div A.toAlgorithm I hI]
  simp only [DeterministicAlgorithm.toAlgorithm, wasserstein_dirac_dirac]

private def unaryUnconstrained : BooleanRelation :=
  ⟨1, Finset.univ⟩

private def toggleOnEmpty : DeterministicAlgorithm :=
  fun I _ ↦ decide (I = 0)

/-- A solvable one-variable instance with positive sensitivity. -/
example :
    ∃ (A : Algorithm) (I : Instance Unit),
      I.Satisfiable ∧ averageSensitivity A I = 1 := by
  let c : Constraint Unit := ⟨unaryUnconstrained, fun _ ↦ ()⟩
  refine ⟨toggleOnEmpty.toAlgorithm, {c}, ⟨fun _ ↦ false, ?_⟩, ?_⟩
  · intro d hd
    obtain rfl : d = c := Multiset.mem_singleton.mp hd
    exact Finset.mem_univ _
  · rw [averageSensitivity_toAlgorithm_eq_div toggleOnEmpty {c} (by simp)]
    simp [toggleOnEmpty, hammingDist]

end

end

end Papers.arxiv_2609_32357
