/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.Subadditivity
import Papers.arxiv_2611_30220.PinchingGram
import Mathlib.Analysis.Matrix.Order

/-!
# The triangle inequality for quantum subentropy

Corollary 10 of arXiv:2611.30220v1 follows by applying Theorem 2 to the complementary
state in a purification. The matrix proof is adapted from the author's Lean companion.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Representations

open Matrix MeasureTheory DeterminantComparison
open scoped BigOperators ComplexOrder MatrixOrder

private theorem subentropy_transpose {D : Type*} [Fintype D] [DecidableEq D] (M : Matrix D D ℂ) :
    matrixSubentropy M.transpose = matrixSubentropy M := by
  unfold matrixSubentropy subentropyKernel
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have hd := Matrix.det_transpose (1 + (t⁻¹ : ℝ) • M)
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul] at hd
  exact congrArg (fun z : ℂ ↦ t / (1 + t) - z.re⁻¹) hd

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- Reshaping a purification factor gives the complementary state on the first and third
systems. Subadditivity there yields one directed bound and its equality criterion. -/
private theorem directed_of_factor (R : Matrix (A × B) C ℂ)
    (ht : (R.conjTranspose * R).trace = 1) :
    let J := R * R.conjTranspose
    let K := R.conjTranspose * R
    let a := partialTraceRight J
    let b := partialTraceLeft J
    matrixSubentropy b ≤ matrixSubentropy a + matrixSubentropy K ∧
      (matrixSubentropy b = matrixSubentropy a + matrixSubentropy K ↔ a.rank = 1 ∨ K.rank = 1) := by
  let V : Matrix B (A × C) ℂ := fun b i ↦ R (i.1, b) i.2
  let G := V.conjTranspose * V
  have hrow : V * V.conjTranspose = partialTraceLeft (R * R.conjTranspose) := by
    ext b d
    exact Fintype.sum_prod_type (fun k : A × C ↦ R (k.1, b) k.2 * star (R (k.1, d) k.2))
  have hC : partialTraceLeft G = R.conjTranspose * R := by
    ext c d
    exact (Fintype.sum_prod_type (fun i : A × B ↦ star (R i c) * R i d)).symm
  have hA : partialTraceRight G = (partialTraceRight (R * R.conjTranspose)).transpose := by
    ext x y
    change (∑ c : C, ∑ b : B, star (R (x, b) c) * R (y, b) c) =
      ∑ b : B, ∑ c : C, R (y, b) c * star (R (x, b) c)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    exact mul_comm _ _
  have htr : G.trace = 1 := by rw [← trace_partialTraceLeft G, hC, ht]
  have h := subadditivity_with_equality G (Matrix.posSemidef_conjTranspose_mul_self V) htr
  have hQ : matrixSubentropy G = matrixSubentropy (partialTraceLeft (R * R.conjTranspose)) :=
    (Pinching.matrixSubentropy_rectangular_gram V).trans (congrArg matrixSubentropy hrow)
  simpa only [hQ, hA, hC, subentropy_transpose, Matrix.rank_transpose] using h

/-- Corollary 10. Equality in the triangle inequality holds exactly when a marginal or the
joint density matrix has rank one. -/
theorem triangle_inequality_with_equality (M : Matrix (A × B) (A × B) ℂ) (hM : M.PosSemidef)
    (ht : M.trace = 1) :
    |matrixSubentropy (partialTraceRight M) - matrixSubentropy (partialTraceLeft M)| ≤
      matrixSubentropy M ∧
    (|matrixSubentropy (partialTraceRight M) - matrixSubentropy (partialTraceLeft M)| =
      matrixSubentropy M ↔ (partialTraceRight M).rank = 1 ∨ (partialTraceLeft M).rank = 1 ∨
        M.rank = 1) := by
  let R := CFC.sqrt M
  have hstar : R.conjTranspose = R := (CFC.sqrt_nonneg M).isSelfAdjoint.star_eq
  have hsq : R * R = M := CFC.sqrt_mul_sqrt_self _ hM.nonneg
  have htr : (R.conjTranspose * R).trace = 1 := by rw [hstar, hsq, ht]
  let S : Matrix (B × A) (A × B) ℂ := fun i j ↦ R (i.2, i.1) j
  have hs : S.conjTranspose * S = R.conjTranspose * R := by
    ext i j
    change (∑ k : B × A, star (R (k.2, k.1) i) * R (k.2, k.1) j) =
      ∑ k : A × B, star (R k i) * R k j
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hl : partialTraceLeft (S * S.conjTranspose) = partialTraceRight (R * R.conjTranspose) := rfl
  have hr : partialTraceRight (S * S.conjTranspose) = partialTraceLeft (R * R.conjTranspose) := rfl
  have h₁ := directed_of_factor R htr
  have h₂ := directed_of_factor S (by rw [hs]; exact htr)
  dsimp only at h₁ h₂
  rw [hl, hr, hs] at h₂
  rw [hstar, hsq] at h₁ h₂
  let a := matrixSubentropy (partialTraceRight M)
  let b := matrixSubentropy (partialTraceLeft M)
  let q := matrixSubentropy M
  have hba : b ≤ a + q := h₁.1
  have hab : a ≤ b + q := h₂.1
  change |a - b| ≤ q ∧ (|a - b| = q ↔ _)
  refine ⟨abs_le.mpr ⟨by linarith only [hba], by linarith only [hab]⟩, ?_⟩
  have hq : 0 ≤ q := by linarith only [hba, hab]
  have he : |a - b| = q ↔ a = b + q ∨ b = a + q := by
    rw [abs_eq hq]
    apply or_congr <;> constructor <;> intro h <;> linarith only [h]
  rw [he, h₂.2, h₁.2]
  tauto

end Papers.arxiv_2611_30220.Representations
