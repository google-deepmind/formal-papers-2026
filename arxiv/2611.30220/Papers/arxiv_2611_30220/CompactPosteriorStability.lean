/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.EnsembleContinuity

/-!
# Fixed-dimension stability away from zero error

The compactness argument at the end of Section 3.5 of arXiv:2611.30220v1. Adapted from
the author's Lean companion.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.CompactStability

open Matrix Set Filter Representations ClassicalCurve Measurement
open MixedQubit (traceDistance)
open scoped Topology BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- Joint records attaining the sharp bound at their own strictly positive guessing error. -/
@[expose] def equalityRecords (m : ℕ) : Set (Matrix (X × B) (X × B) ℂ) :=
  {R | ∃ E : Ensemble X B, 0 < error E ∧ gap m E = 0 ∧ jointState (blocks E) = R}

/-- On the positive-error branch, the comparison records are exactly those from the
common pure signals and extremal priors of Theorem 1. -/
theorem equalityRecords_iff (m : ℕ) (hn : Fintype.card X = m + 2)
    (R : Matrix (X × B) (X × B) ℂ) :
    R ∈ equalityRecords m ↔ ∃ E : Ensemble X B, 0 < error E ∧
      extremalPure m E.1.val (fun x ↦ (E.2 x).val) (error E) ∧ jointState (blocks E) = R := by
  have heq (E : Ensemble X B) (hE : 0 < error E) : gap m E = 0 ↔
      extremalPure m E.1.val (fun x ↦ (E.2 x).val) (error E) := by
    rw [gap, sub_eq_zero, eq_comm]
    exact positive_equality_iff m hn E.1.val E.1.property _ (fun x ↦ (E.2 x).property) hE
  constructor
  · rintro ⟨E, he, h, rfl⟩
    exact ⟨E, he, (heq E he).mp h, rfl⟩
  · rintro ⟨E, he, h, rfl⟩
    exact ⟨E, he, (heq E he).mpr h, rfl⟩

/-- The equality set specializes to the set used in the preceding binary-qubit example. -/
theorem equalityRecords_two_qubits :
    equalityRecords (X := Fin 2) (B := Fin 2) 0 = MixedQubit.positiveEqualityRecords := by
  ext R
  constructor
  · rintro ⟨E, he, hz, rfl⟩
    exact ⟨E.1.val, fun x ↦ (E.2 x).val, E.1.property, fun x ↦ (E.2 x).property, he,
      (sub_eq_zero.mp hz).symm, rfl⟩
  · rintro ⟨p, ρ, hp, hρ, he, hq, rfl⟩
    exact ⟨(⟨p, hp⟩, fun x ↦ ⟨ρ x, hρ x⟩), he, sub_eq_zero.mpr hq.symm, rfl⟩

/-- Infimum of the joint trace distances to the full positive-error equality set. -/
@[expose] def distanceToEquality (m : ℕ) (R : Matrix (X × B) (X × B) ℂ) :=
  sInf (traceDistance R '' equalityRecords m)

omit [DecidableEq B] in
private theorem distance_continuous (T : Matrix (X × B) (X × B) ℂ) :
    Continuous (fun E : Ensemble X B ↦ traceDistance (jointState (blocks E)) T) := by
  classical
  have h := CFC.continuous_abs.comp (record_continuous.sub (continuous_const (y := T)))
  unfold traceDistance
  fun_prop (disch := assumption)

/-- For fixed registers, one deficit threshold works for all ensembles above the error floor. -/
theorem uniform_closeness (m : ℕ) (hn : Fintype.card X = m + 2) {a ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Ensemble X B, a ≤ error E → gap m E < δ →
      ∃ T ∈ equalityRecords m, traceDistance (jointState (blocks E)) T < ε := by
  let := compact_ensembles (X := X) (B := B)
  let K := {E : Ensemble X B | a ≤ error E ∧ ∀ T : ↥(equalityRecords (X := X) (B := B) m),
    ε ≤ traceDistance (jointState (blocks E)) T.val}
  have hclosed : IsClosed K := by
    change IsClosed ({E : Ensemble X B | a ≤ error E} ∩
      {E | ∀ T : ↥(equalityRecords (X := X) (B := B) m),
        ε ≤ traceDistance (jointState (blocks E)) T.val})
    apply IsClosed.inter (isClosed_le continuous_const error_continuous)
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun T ↦ isClosed_le continuous_const (distance_continuous T.val)
  have hpos (E : Ensemble X B) (hE : E ∈ K) : 0 < gap m E := by
    by_contra! h
    have hz := le_antisymm h (gap_nonneg m hn E)
    have hmem : jointState (blocks E) ∈ equalityRecords m := ⟨E, ha.trans_le hE.1, hz, rfl⟩
    have hfar := hE.2 ⟨_, hmem⟩
    simp [traceDistance, hε.not_ge] at hfar
  obtain ⟨δ, hδ, hmin⟩ :=
    hclosed.isCompact.exists_forall_le' (gap_continuous m hn).continuousOn hpos
  refine ⟨δ, hδ, ?_⟩
  intro E he hg
  by_contra! hfar
  exact hg.not_ge (hmin E ⟨he, fun T ↦ hfar T.val T.property⟩)

/-- At fixed label count and signal dimension, vanishing deficit above an eventual
positive error floor forces the distance to the positive-error equality set to vanish. -/
theorem fixed_dimension_stability (m : ℕ) (hn : Fintype.card X = m + 2)
    (p : ℕ → X → ℝ) (hp : ∀ k, p k ∈ Set.range (simplexCoordinates X)) (ρ : ℕ → X → Matrix B B ℂ)
    (hρ : ∀ k x, (ρ k x).PosSemidef ∧ (ρ k x).trace = 1) {a : ℝ} (ha : 0 < a)
    (herr : ∀ᶠ k in atTop, a ≤ 1 - guessingProbability (signalBlocks (p k) (ρ k)))
    (hlim : Tendsto (fun k ↦ phi m (1 - guessingProbability (signalBlocks (p k) (ρ k))) -
      conditionalQ (signalBlocks (p k) (ρ k))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ distanceToEquality m (jointState (signalBlocks (p k) (ρ k))))
      atTop (𝓝 0) := by
  let E (k : ℕ) : Ensemble X B := (⟨p k, hp k⟩, fun x ↦ ⟨ρ k x, hρ k x⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := uniform_closeness (B := B) m hn ha hε
  filter_upwards [herr, hlim (Iio_mem_nhds hδ)] with k he hg
  obtain ⟨T, hT, hd⟩ := hclose (E k) he hg
  let R := jointState (blocks (E k))
  let S := traceDistance R '' equalityRecords m
  have hmem : traceDistance R T ∈ S := ⟨T, hT, rfl⟩
  have hlo : 0 ∈ lowerBounds S := by
    rintro _ ⟨σ, _, rfl⟩
    exact div_nonneg (RCLike.nonneg_iff.mp (CFC.abs_nonneg (R - σ)).posSemidef.trace_nonneg).1
      (by norm_num)
  change dist (sInf S) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csInf ⟨_, hmem⟩ hlo)]
  exact (csInf_le ⟨0, hlo⟩ hmem).trans_lt hd

end Papers.arxiv_2611_30220.CompactStability
