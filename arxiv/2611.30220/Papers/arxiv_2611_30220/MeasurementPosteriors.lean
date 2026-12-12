/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PosteriorRefinement
public import Papers.arxiv_2611_30220.PosteriorPointMass
public import Papers.arxiv_2611_30220.PosteriorPureSignals

/-!
# Proposition 6: comparison with measurement posteriors

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix Representations Pinching Quadratic
open scoped BigOperators MatrixOrder ComplexOrder

variable {X B Y : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype Y]

/-- The two bounds, together with the pure Gram witness forced by positive upper equality. -/
theorem measurement_comparison (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef)
    (htr : (∑ x, A x).trace = 1) (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) :
    (0 ≤ conditionalQ A ∧ conditionalQ A ≤ posteriorAverage A F) ∧
    (0 < conditionalQ A → conditionalQ A = posteriorAverage A F →
      ∃ u, amplitude u u = 1 ∧ (rowRoot A).conjTranspose * rowRoot A = projector u) := by
  classical
  have hnX : Nonempty X := by
    by_contra! he
    have : IsEmpty X := he
    simp at htr
  have hnB : Nonempty B := by
    by_contra! he
    have : IsEmpty B := he
    simp [Matrix.trace] at htr
  let x₀ := Classical.choice hnX
  let i₀ : X × B := (x₀, Classical.choice hnB)
  let M := rowRoot A
  let G y := effectGram A (F y)
  have ht : ∑ y, G y = M.conjTranspose * M := by
    simp only [G, effectGram, ← Matrix.sum_mul, ← Matrix.mul_sum, hF.2, Matrix.mul_one, M]
  have htrace : (∑ y, G y).trace = 1 := by
    rw [ht, Matrix.trace_mul_comm, row_average A hA, htr]
  obtain ⟨w, hw, hws, v, hv, hdec, hub⟩ := refinement_of_gram_pieces G
    (fun y ↦ (hF.1 y).conjTranspose_mul_mul_same _) htrace x₀
  have hgram := ht.symm.trans hdec
  have hcond : conditionalQ A = gain (∑ i, w i • projector (v i)) :=
    (conditional_eq_gain A hA).trans (congrArg gain hgram)
  have hupper : ∑ i, w i * gain (projector (v i)) ≤ posteriorAverage A F := by
    simpa only [posteriorAverage, G, posterior_effect A hA, mass_effect A hA] using hub
  have hstates i : (projector (v i)).PosSemidef ∧ (projector (v i)).trace = 1 := by
    refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
    simpa only [projector, Matrix.trace_vecMulVec, amplitude, dotProduct_comm] using hv i
  have hlo : gain (∑ i, w i • projector (v i)) ≤ ∑ i, w i * gain (projector (v i)) :=
    (actual_pinching_gap_laws i₀).1.map_sum_le (fun i _ ↦ hw i) hws (fun i _ ↦ hstates i)
  have hpos : 0 ≤ conditionalQ A := by
    rw [conditional_eq_gain A hA]
    exact (actual_pinching_gap_laws i₀).2 _ (Matrix.posSemidef_conjTranspose_mul_self _)
      (ht ▸ htrace)
  refine ⟨⟨hpos, hcond.trans_le (hlo.trans hupper)⟩, ?_⟩
  intro hq he
  obtain ⟨u, hu, hP⟩ := projector_of_positive_gain_equality i₀ w hw hws v hv
    (hq.trans_eq hcond) (le_antisymm hlo (hupper.trans_eq (he.symm.trans hcond)))
  exact ⟨u, hu, hgram.trans hP⟩

theorem zero_posterior_equality (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) (hz : conditionalQ A = 0) :
    conditionalQ A = posteriorAverage A F ↔
      ∀ y, 0 < outcome A (F y) → ∃ x, posterior A (F y) = pointMass x := by
  classical
  have hp y (hy : 0 < outcome A (F y)) : posterior A (F y) ∈ Set.range (simplexCoordinates X) := by
    rw [← posterior_effect A hA]
    apply mem_simplexWeights.mpr
    exact labelPosterior_probability _ ((hF.1 y).conjTranspose_mul_mul_same _)
      ((mass_effect A hA _).symm ▸ hy)
  rw [hz, eq_comm, posteriorAverage, Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h y hy
      have he := h y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      exact (classical_zero _ (hp y hy)).2.mp ((mul_eq_zero.mp he).resolve_left hy.ne')
    · intro h y hy'
      have hy := (Finset.mem_filter.mp hy').2
      rw [(classical_zero _ (hp y hy)).2.mpr (h y hy), mul_zero]
  · intro y hy'
    have hy := (Finset.mem_filter.mp hy').2
    exact mul_nonneg hy.le (classical_zero _ (hp y hy)).1

/-- Identical pure signals on the support of the prior attain equality for every finite POVM. -/
theorem common_pure_saturates (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hc : ∃ u : B → ℂ, amplitude u u = 1 ∧ ∀ x, 0 < p x → ρ x = projector u)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) :
    conditionalQ (fun x ↦ p x • ρ x) = posteriorAverage (fun x ↦ p x • ρ x) F := by
  rw [mem_simplexWeights] at hp
  obtain ⟨u, hu, hall⟩ := hc
  have hblocks : (fun x ↦ p x • ρ x) = (fun x ↦ p x • projector u) := by
    funext x
    by_cases hx : 0 < p x
    · rw [hall x hx]
    · simp [le_antisymm (le_of_not_gt hx) (hp.1 x)]
  rw [hblocks]
  exact identical_saturates p hp.1 hp.2 u hu F hF

/-- Proposition 6. The label and outcome types are independent finite types. -/
theorem proposition_six (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) :
    let A := fun x ↦ p x • ρ x
    let Q := conditionalQ A
    let U := posteriorAverage A F
    (0 ≤ Q ∧ Q ≤ U) ∧
      (Q = 0 → (Q = U ↔ ∀ y, 0 < outcome A (F y) → ∃ x, posterior A (F y) = pointMass x)) ∧
      (0 < Q → (Q = U ↔ ∃ u : B → ℂ, amplitude u u = 1 ∧ ∀ x, 0 < p x → ρ x = projector u)) ∧
      (0 < Q → Q = U → ∀ (Z : Type*) [Fintype Z] (N : Z → Matrix B B ℂ),
        QuantumCounterexample.IsPOVM N → Q = posteriorAverage A N) := by
  obtain ⟨hpNonneg, hpSum⟩ := mem_simplexWeights.mp hp
  let A x := p x • ρ x
  have hA x : (A x).PosSemidef := (hρ x).1.smul (hpNonneg x)
  have ht : (∑ x, A x).trace = 1 := by
    simp only [A, Matrix.trace_sum, Matrix.trace_smul, fun x ↦ (hρ x).2, Complex.real_smul,
      mul_one, ← Complex.ofReal_sum, hpSum, Complex.ofReal_one]
  obtain ⟨hb, hg⟩ := measurement_comparison A hA ht F hF
  have common (hq : 0 < conditionalQ A) (he : conditionalQ A = posteriorAverage A F) :
      ∃ u : B → ℂ, amplitude u u = 1 ∧ ∀ x, 0 < p x → ρ x = projector u := by
    obtain ⟨u, hu, hG⟩ := hg hq he
    exact common_pure_of_gram p hpNonneg ρ hρ u hu hG
  exact ⟨hb, zero_posterior_equality A hA F hF, fun hq ↦
    ⟨common hq, fun hc ↦ common_pure_saturates p hp ρ hc F hF⟩,
    fun hq he _ _ N hN ↦ common_pure_saturates p hp ρ (common hq he) N hN⟩

end Papers.arxiv_2611_30220.Measurement
