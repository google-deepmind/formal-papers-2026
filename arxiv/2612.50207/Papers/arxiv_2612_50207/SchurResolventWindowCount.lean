/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HermitianComplexification
public import Papers.arxiv_2612_50207.ResolventWindowCount
public import Papers.arxiv_2612_50207.SignedSchurRootCount
public import Papers.arxiv_2612_50207.SignedSchurEigenvalue
import Mathlib.Tactic

/-! # Resolvent trace bounds for the Schur and pencil counts in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign
open scoped MatrixOrder

/-- For a real symmetric matrix the eigenvalues may be counted in its real ordered spectrum,
while the resolvent is evaluated after embedding the entries into the complex numbers. -/
theorem real_eigenvalue_count_le_resolvent_trace {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.IsHermitian) {w : ℝ} (hw : 0 < w) :
    ((Finset.univ.filter (fun j ↦ |hH.eigenvalues₀ j| ≤ w)).card : ℝ) ≤
      2*w*(((H.map Complex.ofReal - ((w : ℂ)*Complex.I) • 1)⁻¹).trace).im := by
  simpa only [realMatrix_complex_orderedEigenvalues hH] using
    hermitian_eigenvalue_count_le_resolvent_trace (realMatrix_complex_isHermitian hH) hw

variable {p q r : ℕ} (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)

/-- The Schur count in Proposition C.2 uses the actual indices of the real Schur eigenvalues. -/
theorem signedSampleSchur_eigenvalue_count_le_resolvent_trace (x y e : ℝ) {w : ℝ} (hw : 0 < w) :
    let H := signedSampleSchur n X Y x y e
    ((Finset.univ.filter (fun j ↦ |signedSampleSchurEigenvalue n X Y x y e j| ≤ w)).card : ℝ) ≤
      2*w*(((H.map Complex.ofReal - ((w : ℂ)*Complex.I) • 1)⁻¹).trace).im := by
  intro H
  let hH := signedSampleSchur_isHermitian n X Y x y e
  have hc : (Finset.univ.filter (fun j ↦ |signedSampleSchurEigenvalue n X Y x y e j| ≤ w)).card =
      (Finset.univ.filter (fun j ↦ |hH.eigenvalues₀ j| ≤ w)).card := by
    apply Finset.card_equiv (finCongr (Fintype.card_fin p).symm)
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hc]
  exact real_eigenvalue_count_le_resolvent_trace hH hw

/-- On the matrix increment event, the unnormalized Schur trace at iCR controls the
pencil root count in the closed interval of radius R about e. -/
theorem signedSampleSchur_rootCount_le_resolvent_trace {x y : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hmat : ∀ u v : ℝ, a ≤ u → u ≤ v →
      let Δ := signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u
      (x*(v-u)) • 1 ≤ Δ ∧ Δ ≤ (C*(v-u)) • 1)
    {e R : ℝ} (hR : 0 < R) (hwindow : a ≤ e-R) :
    let S := bulkGram n (fromCols X Y)
    let H := signedSampleSchur n X Y x y e
    ((Finset.univ.filter (fun j ↦ |selectedRidgeRoot x y j S - e| ≤ R)).card : ℝ) ≤
      2*(C*R)*(((H.map Complex.ofReal - (((C*R : ℝ) : ℂ)*Complex.I) • 1)⁻¹).trace).im := by
  intro S H
  exact (Nat.cast_le.mpr (signedSampleSchur_rootCount_le n X Y hn hx hy ha hC.le hmat
    hR.le hwindow)).trans (signedSampleSchur_eigenvalue_count_le_resolvent_trace n X Y x y e
    (mul_pos hC hR))

end Papers.arxiv_2612_50207
