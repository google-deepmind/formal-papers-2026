/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ProjectionAlignment
public import Papers.arxiv_2611_30220.ModulusPlateau

/-!
# Spectral coordinates of the extremizing pair

The two prescribed eigenvalues give a distinguished spectral projection. Conjugation
preserves trace distance, subentropy and the affine formula for the extremal state.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.SpectralContinuity

open Matrix Set Representations ClassicalCurve Pinching MixedQubit Continuity
open scoped MatrixOrder ComplexOrder BigOperators

variable {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}

/-- The diagonal attaining state with its distinguished eigenvector selected by the equivalence. -/
@[expose] def extremalDiagonal (e : D ≃ Option (Fin (m + 1))) (δ : ℝ) : Matrix D D ℂ :=
  diagonal (fun i ↦ (extremalVector m δ (e i) : ℂ))

omit [Fintype D] in
theorem extremalDiagonal_matrix (e : D ≃ Option (Fin (m + 1))) (δ : ℝ) :
    extremalDiagonal e δ = extremalMatrix m δ (extremalDiagonal e 0) := by
  ext i j
  by_cases hij : i = j
  · subst j
    cases hi : e i <;>
      simp [extremalDiagonal, extremalMatrix, Matrix.smul_apply, hi, extremalVector]
  · simp [extremalDiagonal, extremalMatrix, Matrix.smul_apply, hij]

theorem extremalMatrix_conj (U : Matrix.unitaryGroup D ℂ) (P : Matrix D D ℂ) (m : ℕ) (δ : ℝ) :
    Unitary.conjStarAlgAut ℂ _ U (extremalMatrix m δ P) =
      extremalMatrix m δ (Unitary.conjStarAlgAut ℂ _ U P) := by
  simp only [extremalMatrix, map_add, map_smul, map_sub, map_one]

theorem extremal_spectral_basis {σ : Matrix D D ℂ} (hσ : σ.PosSemidef) (hn : Fintype.card D = m + 2)
    {δ : ℝ}
    (hs : ∃ i, hσ.isHermitian.eigenvalues i = 1 - δ ∧
      ∀ j, j ≠ i → hσ.isHermitian.eigenvalues j = δ / (m + 1 : ℕ)) :
    ∃ (e : D ≃ Option (Fin (m + 1))) (U : Matrix.unitaryGroup D ℂ),
      σ = Unitary.conjStarAlgAut ℂ _ U (extremalDiagonal e δ) := by
  obtain ⟨i, hi, hj⟩ := hs
  let t : D ≃ Option (Fin (m + 1)) := Fintype.equivOfCardEq (by simp [hn, Nat.add_assoc])
  let e := t.trans (Equiv.swap (t i) none)
  have hei : e i = none := by simp [e]
  let hA := hσ.isHermitian
  have hw j : hA.eigenvalues j = extremalVector m δ (e j) := by
    by_cases h : j = i
    · subst j
      rw [hei]
      exact hi
    · have hne : e j ≠ none := fun eq ↦ h (e.injective (eq.trans hei.symm))
      cases hval : e j with
      | none => exact (hne hval).elim
      | some k => exact hj j h
  refine ⟨e, hA.eigenvectorUnitary, ?_⟩
  calc
    _ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (diagonal (fun b ↦ (hA.eigenvalues b : ℂ))) := hA.spectral_theorem
    _ = _ := by simp_rw [hw]; rfl

theorem pure_spectral_basis {A : Matrix D D ℂ} (hA : A.PosSemidef) (ht : A.trace = 1)
    (hn : Fintype.card D = m + 2) (hr : A.rank = 1) :
    ∃ (e : D ≃ Option (Fin (m + 1))) (U : Matrix.unitaryGroup D ℂ),
      A = Unitary.conjStarAlgAut ℂ _ U (extremalDiagonal e 0) := by
  obtain ⟨i, hi⟩ := (DeterminantComparison.rank_one_iff_point_spectrum hA ht).mp hr
  apply extremal_spectral_basis hA hn
  rw [hi]
  exact ⟨i, by simp, fun j hj ↦ by simp [hj]⟩

theorem pure_diagonal_projection (e : D ≃ Option (Fin (m + 1))) :
    let P := extremalDiagonal e 0
    P.IsHermitian ∧ P * P = P ∧ P.trace = 1 := by
  have hp := simplex_reindex _ (extremal_probability m (u := 0) (by constructor <;> norm_num)) e
  refine ⟨(diagonal_density hp).1.isHermitian, ?_, (diagonal_density hp).2⟩
  unfold extremalDiagonal
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  cases e i <;> simp [extremalVector]

theorem trace_conjugate (U : Matrix.unitaryGroup D ℂ) (A : Matrix D D ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp

theorem subentropy_conjugate (U : Matrix.unitaryGroup D ℂ) (A : Matrix D D ℂ) :
    matrixSubentropy (Unitary.conjStarAlgAut ℂ _ U A) = matrixSubentropy A :=
  matrixSubentropy_isometric_embedding _ _ (Unitary.coe_star_mul_self U)

theorem traceDistance_conjugate (U : Matrix.unitaryGroup D ℂ) (A B : Matrix D D ℂ) :
    traceDistance (Unitary.conjStarAlgAut ℂ _ U A) (Unitary.conjStarAlgAut ℂ _ U B) =
      traceDistance A B := by
  let f := Unitary.conjStarAlgAut ℂ _ U
  have habs (H : Matrix D D ℂ) : CFC.abs (f H) = f (CFC.abs H) := by
    have hpos : 0 ≤ f (CFC.abs H) := ((CFC.abs_nonneg H).posSemidef.mul_mul_conjTranspose_same
      (U : Matrix D D ℂ)).nonneg
    rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hpos, ← map_mul,
      CFC.abs_mul_abs, map_mul, map_star]
  change (CFC.abs (f A - f B)).trace.re / 2 = _
  rw [← map_sub, habs, show (f (CFC.abs (A - B))).trace = _ from trace_conjugate U _]
  rfl

omit [DecidableEq D] in
theorem traceDistance_comm (A B : Matrix D D ℂ) : traceDistance A B = traceDistance B A := by
  classical
  unfold traceDistance
  rw [← neg_sub B A, CFC.abs_neg]

end Papers.arxiv_2611_30220.SpectralContinuity
