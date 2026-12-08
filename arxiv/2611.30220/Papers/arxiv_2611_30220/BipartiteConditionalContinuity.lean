/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.OptimalContinuity
public import Papers.arxiv_2611_30220.BinaryPureHelstrom
import all Papers.arxiv_2611_30220.HelstromSpectral
import all Papers.arxiv_2611_30220.MixedQubitDistance

/-! The separate joint and marginal bounds at the beginning of Section 4.2. -/
public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
namespace Papers.arxiv_2611_30220.SpectralContinuity
open Representations DeterminantComparison MixedQubit

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
private theorem marginal_pairing (T : Matrix B B ℂ) (H : Matrix (A × B) (A × B) ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ T) * H).trace = (T * partialTraceLeft H).trace := by
  have entry (a : A) (b : B) :
      (((1 : Matrix A A ℂ) ⊗ₖ T) * H) (a,b) (a,b) = ∑ j, T b j * H (a,j) (a,b) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [kroneckerMap_apply]
    · intro c _ hca
      simp [kroneckerMap_apply, Ne.symm hca]
    · simp
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, entry, Matrix.mul_apply,
    partialTraceLeft, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

/-- The trace norm of a Hermitian matrix is the sum of its absolute eigenvalues. -/
theorem trace_abs_hermitian {D : Type*} [Fintype D] [DecidableEq D]
    {H : Matrix D D ℂ} (hH : H.IsHermitian) :
    (CFC.abs H).trace.re = ∑ i, |hH.eigenvalues i| := by
  rw [CFC.abs_eq_cfc_norm H hH, hH.cfc_eq]
  exact Helstrom.spectral_trace hH.eigenvectorUnitary (fun i ↦ |hH.eigenvalues i|)

omit [DecidableEq A] [DecidableEq B] in
/-- A test on the second system lifts to a joint test with the same bias. -/
theorem marginalLeft_traceDistance_le {R S : Matrix (A × B) (A × B) ℂ}
    (hR : R.PosSemidef) (hr : R.trace = 1) (hS : S.PosSemidef) (hs : S.trace = 1) :
    traceDistance (partialTraceLeft R) (partialTraceLeft S) ≤ traceDistance R S := by
  classical
  let H := partialTraceLeft R - partialTraceLeft S
  have hh : H.IsHermitian :=
    (partialTraceLeft_posSemidef hR).isHermitian.sub (partialTraceLeft_posSemidef hS).isHermitian
  have hz : H.trace = 0 := by
    simp [H, Matrix.trace_sub, trace_partialTraceLeft, hr, hs]
  obtain ⟨T, hT, hTc, _, he, _⟩ := Helstrom.spectral_test hh
  let Iₐ := (1 : Matrix A A ℂ)
  have hc : 1 - Iₐ ⊗ₖ T = Iₐ ⊗ₖ (1 - T) := by
    apply sub_eq_of_eq_add
    rw [← kronecker_add, sub_add_cancel, one_kronecker_one]
  have h := MixedQubit.test_le_half_trace_abs (hR.isHermitian.sub hS.isHermitian).isSelfAdjoint
    (by rw [Matrix.trace_sub, hr, hs, sub_self]) (PosSemidef.one.kronecker hT)
    (hc ▸ PosSemidef.one.kronecker hTc)
  change (CFC.abs H).trace.re / 2 ≤ _
  rw [trace_abs_hermitian hh, ← he, hz, Complex.zero_re, sub_zero,
    mul_div_cancel_left₀ _ two_ne_zero]
  rw [Matrix.mul_sub, Matrix.trace_sub, marginal_pairing, marginal_pairing] at h
  change (T * (partialTraceLeft R - partialTraceLeft S)).trace.re ≤ _
  rwa [Matrix.mul_sub, Matrix.trace_sub]

/-- Conditional subentropy of arbitrary bipartite states is 2-Lipschitz. -/
theorem bipartite_conditional_two_lipschitz {R S : Matrix (A × B) (A × B) ℂ}
    (hR : R.PosSemidef) (hr : R.trace = 1) (hS : S.PosSemidef) (hs : S.trace = 1) :
    |(matrixSubentropy R - matrixSubentropy (partialTraceLeft R)) -
      (matrixSubentropy S - matrixSubentropy (partialTraceLeft S))| ≤ 2 * traceDistance R S := by
  have hm := (quantum_lipschitz (partialTraceLeft_posSemidef hR)
    ((trace_partialTraceLeft R).trans hr) (partialTraceLeft_posSemidef hS)
    ((trace_partialTraceLeft S).trans hs)).1
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (quantum_lipschitz hR hr hS hs).1
    (hm.trans (marginalLeft_traceDistance_le hR hr hS hs))).trans_eq (two_mul _).symm)

end Papers.arxiv_2611_30220.SpectralContinuity
