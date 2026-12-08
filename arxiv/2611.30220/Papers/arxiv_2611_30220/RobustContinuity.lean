/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.BipartiteConditionalContinuity
public import Papers.arxiv_2611_30220.CQContinuityTheorem
public import Papers.arxiv_2611_30220.FixedMarginalContinuity
public import Papers.arxiv_2611_30220.CompactPosteriorStability
public import Papers.arxiv_2611_30220.AncillaContinuity
public import Papers.arxiv_2611_30220.ErrorCurveInverse
import all Papers.arxiv_2611_30220.EnsembleContinuity
import all Papers.arxiv_2611_30220.OptimalContinuity

/-! The state-error budget for numerical inversion in Section 6.4. -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Robust

open Matrix Set
open Representations Measurement CompactStability SpectralContinuity MixedQubit ClassicalCurve
open DeterminantComparison ConditionalContinuity
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- The modulus in dimension `d`, including the zero modulus for a one-dimensional system. -/
@[expose] def dimensionModulus (d : ℕ) (δ : ℝ) := if d ≤ 1 then 0 else Continuity.modulus (d - 2) δ

private theorem dimension_bound {R S : Matrix D D ℂ} (hR : R.PosSemidef) (hr : R.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) {δ : ℝ} (hd : traceDistance R S ≤ δ) :
    |matrixSubentropy R - matrixSubentropy S| ≤ dimensionModulus (Fintype.card D) δ := by
  unfold dimensionModulus
  split_ifs with h
  · rw [unit_trace_unique h hr hs, sub_self, abs_zero]
  · exact quantum_continuity_upper _ (by omega) hR hr hS hs hd

omit [Fintype D] [DecidableEq D] in
private theorem marginal_joint (A : X →
    Matrix D D ℂ) : partialTraceLeft (jointState A) = ∑ x, A x := by
  ext i j
  simp [partialTraceLeft, jointState]

private theorem record_bound (m : ℕ) (hn : Fintype.card X = m + 2) (E : Ensemble X D) :
    conditionalQ (blocks E) ∈ curveRange m := by
  have he := optimal_error_range m hn _ E.1.property _ (fun i ↦ (E.2 i).property)
  have hh := optimal_discrimination_bound m hn _ E.1.property _ (fun i ↦ (E.2 i).property)
  exact ⟨hh.1, hh.2.1.trans (phi_maps_to_curveRange m he).2⟩

/-- The separate moduli and the full range both bound the difference of conditional subentropies. -/
private theorem separate_bounds (m : ℕ) (hn : Fintype.card X = m + 2) (E F : Ensemble X D)
    {δ : ℝ} (hd : traceDistance (jointState (blocks E)) (jointState (blocks F)) ≤ δ) :
    |conditionalQ (blocks F) - conditionalQ (blocks E)| ≤
      min (dimensionModulus (Fintype.card X * Fintype.card D) δ +
        dimensionModulus (Fintype.card D) δ)
        (phi m (uniformError m)) := by
  obtain ⟨he, hte⟩ := record_density E
  obtain ⟨hf, htf⟩ := record_density F
  have hd₁ := dimension_bound he hte hf htf hd
  have hd₂ := dimension_bound (partialTraceLeft_posSemidef he)
    ((trace_partialTraceLeft _).trans hte)
    (partialTraceLeft_posSemidef hf) ((trace_partialTraceLeft _).trans htf)
    ((marginalLeft_traceDistance_le he hte hf htf).trans hd)
  simp only [marginal_joint] at hd₂
  rw [Fintype.card_prod] at hd₁
  refine le_min ?_ ?_
  · rw [abs_sub_comm, conditionalQ, conditionalQ, sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hd₁ hd₂)
  · obtain ⟨el, eu⟩ := record_bound m hn E
    obtain ⟨fl, fu⟩ := record_bound m hn F
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The three-term uncertainty radius in equation (conditional-continuity). -/
theorem conditional_continuity (m : ℕ) (hn : Fintype.card X = m + 2) (E F : Ensemble X D)
    {δ : ℝ} (hd : traceDistance (jointState (blocks E)) (jointState (blocks F)) ≤ δ) :
    |conditionalQ (blocks F) - conditionalQ (blocks E)| ≤ min δ
      (min (dimensionModulus (Fintype.card X * Fintype.card D) δ +
        dimensionModulus (Fintype.card D) δ)
        (phi m (uniformError m))) := by
  obtain ⟨he, hte⟩ := blocks_density _ E.1.property _ (fun i ↦ (E.2 i).property)
  obtain ⟨hf, htf⟩ := blocks_density _ F.1.property _ (fun i ↦ (F.2 i).property)
  have h := (cq_continuity_theorem X D).1 (blocks E) (blocks F) he hf hte htf
  exact le_min (h.1.trans (h.2.1.trans hd)) (separate_bounds m hn E F hd)

/-- The fixed-marginal radius uses the norm of the marginal spatial sign. -/
theorem fixed_conditional_continuity (m : ℕ) (hn : Fintype.card X = m + 2) (E F : Ensemble X D)
    (hsame : (∑ x, blocks E x) = ∑ x, blocks F x) {δ : ℝ}
    (hd : traceDistance (jointState (blocks E)) (jointState (blocks F)) ≤ δ) :
    |conditionalQ (blocks F) - conditionalQ (blocks E)| ≤
      min (‖spatialSign (∑ x, blocks E x)‖ * δ)
      (min (dimensionModulus (Fintype.card X * Fintype.card D) δ +
        dimensionModulus (Fintype.card D) δ)
        (phi m (uniformError m))) := by
  obtain ⟨he, hte⟩ := blocks_density _ E.1.property _ (fun i ↦ (E.2 i).property)
  obtain ⟨hf, htf⟩ := blocks_density _ F.1.property _ (fun i ↦ (F.2 i).property)
  have h := cq_fixed_marginal_bound X (∑ x,
    blocks E x) (blocks E) (blocks F) he hf hte htf rfl hsame.symm
  simp only [blockConditionalQ_eq, blockDiagonal_eq_reindex_joint, traceDistance_reindex] at h
  exact le_min (h.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
    (separate_bounds m hn E F hd)

end Papers.arxiv_2611_30220.Robust
