/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventTraces
public import Papers.arxiv_2612_50207.PencilResolventExpansion
public import Papers.arxiv_2612_50207.SpectralBlockWeights
public import Papers.arxiv_2612_50207.RidgeMetricTraceBounds
import Mathlib.Tactic

/-! # Spectral representation of the finite-sample noise resolvent

Both marginal traces are sums over the same noise roots. Each trace weights a direction by
its squared Euclidean norm in the corresponding view, divided by the original
Gram divisor. The selected generalized eigenbasis is fixed across all shifts.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q

private theorem gram_psd_for_spectral_expansion (n : ℕ) (W : Matrix (Fin r) I ℝ) :
    (bulkGram n W).PosSemidef := by
  simpa only [bulkGram, conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self W).smul
      (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)

/-- At every real shift different from the ordered noise roots, the inverse
pencil is the sum of the generalized eigenvector outer products over the poles. -/
theorem bulkShiftedPencil_inverse_spectral_sum (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : ∀ j, t ≠ selectedRidgeRoot x y j (bulkGram n W)) :
    let S := bulkGram n W
    let v := fun j ↦ selectedRidgeDirection x y j S
    (bulkShiftedPencil n W x y t)⁻¹ =
      ∑ j, (t - selectedRidgeRoot x y j S)⁻¹ • vecMulVec (v j) (v j) := by
  obtain ⟨F, hr, hv⟩ := selectedRidgeBasis_spec _ (gram_psd_for_spectral_expansion n W) hx hy
  have h := F.shifted_inverse_eq_sum (t := t) (fun j ↦ by rw [hr j]; exact ht j)
  simpa only [bulkShiftedPencil, hr, hv] using h

/-- Both marginal traces as finite spectral sums. Repeated roots are included
with their multiplicities, with the same selected directions in both sums. -/
theorem bulkResolventTraces_spectral_sum (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : ∀ j, t ≠ selectedRidgeRoot x y j (bulkGram n W)) :
    let S := bulkGram n W
    let v := fun j ↦ selectedRidgeDirection x y j S
    let d := fun j ↦ selectedRidgeRoot x y j S
    bulkResolventTraces n W x y t =
      (∑ j, blockSpectralWeight n Sum.inl (v j) / (t-d j),
       ∑ j, blockSpectralWeight n Sum.inr (v j) / (t-d j)) := by
  intro S v d
  have htrace {m : ℕ} (f : Fin m → I) :
      bulkResolventTrace n W x y f t = ∑ j, blockSpectralWeight n f (v j) / (t-d j) := by
    unfold bulkResolventTrace
    rw [bulkShiftedPencil_inverse_spectral_sum n W hx hy ht]
    simpa only [div_eq_mul_inv, mul_comm (t - _)⁻¹] using
      normalized_trace_spectral_sum n f v (fun j ↦ (t-d j)⁻¹)
  exact Prod.ext (htrace Sum.inl) (htrace Sum.inr)

/-- For any coordinate selection, the weights sum to the normalized trace of
the corresponding principal submatrix of the inverse ridge metric. -/
theorem bulkSpectralWeight_sum_eq_trace (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ} (f : Fin m → I) :
    let S := bulkGram n W
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    (∑ j, blockSpectralWeight n f (selectedRidgeDirection x y j S)) =
      ((B⁻¹).submatrix f f).trace / n := by
  intro S B
  obtain ⟨F, _, hv⟩ := selectedRidgeBasis_spec S (gram_psd_for_spectral_expansion n W) hx hy
  change _ = (((ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)⁻¹).submatrix f f).trace / n
  rw [F.metric_inverse_eq_sum]
  simpa only [hv] using (normalized_trace_projector_sum n f (fun j ↦ F.basis j)).symm

/-- The two total spectral weights are bounded using each view's own dimension
and penalty. No bound on the entries of the noise design is needed. -/
theorem bulkSpectralWeight_total_bounds (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let v := fun j ↦ selectedRidgeDirection x y j (bulkGram n W)
    (∑ j, blockSpectralWeight n Sum.inl (v j)) ≤ (p : ℝ) / (n*x) ∧
    (∑ j, blockSpectralWeight n Sum.inr (v j)) ≤ (q : ℝ) / (n*y) := by
  dsimp only
  rw [bulkSpectralWeight_sum_eq_trace n W hx hy Sum.inl,
      bulkSpectralWeight_sum_eq_trace n W hx hy Sum.inr]
  exact ridgeMetric_inverse_trace_bounds n _ (gram_psd_for_spectral_expansion n W) hx hy

end Papers.arxiv_2612_50207.SphericalDesign
