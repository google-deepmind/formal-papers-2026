/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.UniformAncillaLimit
public import Papers.arxiv_2611_30220.CalibratedDiscrimination
public import Papers.arxiv_2611_30220.CalibratedInverse
public import Papers.arxiv_2611_30220.QuadraticDiscrimination
public import Papers.arxiv_2611_30220.AncillaRegroup
public import Papers.arxiv_2611_30220.AncillaBlocks

/-! # Limits of the maximally mixed ancillary statistic and its calibrated curve -/
public section
noncomputable section

namespace Papers.arxiv_2611_30220.AncillaLimit

open Matrix Filter Set Representations Measurement ClassicalCurve ConditionalContinuity Ancilla
open scoped ComplexOrder MatrixOrder Topology Kronecker

/-- The original ensemble can have singular blocks and zero labels. -/
theorem uniform_ancilla_conditional_tendsto {X D : Type*} [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] (A : X → Matrix D D ℂ) (ha : ∀ x, (A x).PosSemidef)
    (ht : (∑ x, A x).trace = 1) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      blockConditionalQ (ancillaBlocks (uniformMatrix (Fin (k+1))) A)) atTop
      (𝓝 (Quadratic.statistic A)) := by
  have hJ := blocks_posSemidef A ha
  have hM : (∑ x, A x).PosSemidef := (Finset.sum_nonneg fun x _ ↦ (ha x).nonneg).posSemidef
  have htJ : (blockDiagonal A).trace = 1 := by rwa [trace_blockDiagonal, ← trace_sum]
  apply (replicated_state_difference_tendsto _ _ hJ hM htJ ht).congr
  intro k
  rw [blockConditionalQ, sum_ancillaBlocks]
  exact congrArg (fun z ↦ ((k + 1 : ℕ) : ℝ) * (z - _)) (subentropy_ancilla_regroup _ A).symm

private theorem extremal_purity (m : ℕ) (e : ℝ) :
    let p := extremalVector m e
    let M := diagonal fun i ↦ (p i : ℂ)
    (M * M).trace.re = (1-e)^2 + e^2 / (m+1 : ℝ) := by
  dsimp only
  rw [diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, Fintype.sum_option, extremalVector,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The scaled calibrated curve tends pointwise to the quadratic curve on its closed domain. -/
theorem uniform_ancilla_curve_tendsto (m : ℕ) {e : ℝ} (he : e ∈ Icc 0 (uniformError m)) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      calibratedPhi (uniformMatrix (Fin (k + 1))) m e) atTop (𝓝 (Quadratic.curve m e)) := by
  let M (s : ℝ) := diagonal fun i ↦ (extremalVector m s i : ℂ)
  obtain ⟨hR, htR⟩ := diagonal_density (extremal_probability_admissible m he)
  obtain ⟨hA, htA⟩ := diagonal_density (extremal_probability m (u := 0) ⟨le_rfl, zero_le_one⟩)
  have h := replicated_state_difference_tendsto (M e) (M 0) hR hA htR htA
  have hv : (((M 0) * M 0).trace.re - ((M e) * M e).trace.re) / 2 = Quadratic.curve m e := by
    rw [extremal_purity m 0, extremal_purity m e, Quadratic.curve_formula]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hv] at h
  apply h.congr
  intro k
  let U := uniformMatrix (Fin (k + 1))
  have hz := calibratedPhi_zero U (uniformMatrix_density _).1 m
  change matrixSubentropy (M 0 ⊗ₖ U) - matrixSubentropy U = 0 at hz
  change _ * (_ - _) = _ * (matrixSubentropy (M e ⊗ₖ U) - matrixSubentropy U)
  rw [sub_eq_zero.mp hz]

end Papers.arxiv_2611_30220.AncillaLimit
