/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MatrixStrongConcavity
public import Papers.arxiv_2611_30220.MarginalEigenbases
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Strict concavity with a specified ancillary state

Taking the partial trace of the product recovers the label probabilities even when
the ancillary density matrix is singular. Lemma 11 therefore implies strict concavity
of the calibrated label functional in Proposition 25.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Ancilla

open Matrix Set Representations ClassicalCurve StrongConcavity DeterminantComparison
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The calibrated function of the label probabilities for a fixed ancillary matrix. -/
@[expose] def calibratedSubentropy {X C : Type*} [Fintype X] [DecidableEq X]
    [Fintype C] [DecidableEq C] (ν : Matrix C C ℂ) (p : X → ℝ) : ℝ :=
  matrixSubentropy ((diagonal fun x ↦ (p x : ℂ)) ⊗ₖ ν) - matrixSubentropy ν

omit [DecidableEq D] in
private theorem hsSquared_nonneg_eq_zero (T : Matrix D D ℂ) :
    0 ≤ hsSquared T ∧ (hsSquared T = 0 → T = 0) := by
  have h := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self T).trace_nonneg
  exact ⟨h.1, fun hz ↦ trace_conjTranspose_mul_self_eq_zero_iff.mp
    (Complex.ext hz h.2.symm)⟩

/-- Matrix subentropy is strictly concave on all density matrices, including the boundary. -/
theorem matrixSubentropy_strictConcave {D : Type*} [Fintype D] [DecidableEq D] :
    StrictConcaveOn ℝ {M : Matrix D D ℂ | M.PosSemidef ∧ M.trace = 1} matrixSubentropy := by
  constructor
  · intro M hM N hN a b ha hb hab
    refine ⟨(hM.1.smul ha).add (hN.1.smul hb), ?_⟩
    simp only [trace_add, trace_smul, hM.2, hN.2, ← add_smul, hab, one_smul]
  intro M hM N hN hne a b ha hb hab
  have hd : 2 ≤ Fintype.card D := by
    by_contra! hc
    have : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have entry (P : Matrix D D ℂ) (ht : P.trace = 1) (i : D) : P i i = 1 := by
      change ∑ j, P j j = 1 at ht
      rwa [Finset.sum_eq_single i (fun j _ hj ↦ (hj (Subsingleton.elim j i)).elim)
        (fun h ↦ (h (Finset.mem_univ i)).elim)] at ht
    apply hne
    ext i j
    rw [Subsingleton.elim j i, entry M hM.2, entry N hN.2]
  let T := a • M + b • N
  have hc := matrix_strong_concavity hd ![a, b]
    (by intro i; fin_cases i <;> simp [ha.le, hb.le])
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hab)
    ![M, N] (by intro i; fin_cases i <;> simp [hM.1, hN.1])
    (by intro i; fin_cases i <;> simp [hM.2, hN.2])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  change mu (Fintype.card D) / 2 * (a * hsSquared (M - T) + b * hsSquared (N - T)) ≤
    matrixSubentropy T - (a * matrixSubentropy M + b * matrixSubentropy N) at hc
  have hvar : 0 < a * hsSquared (M - T) + b * hsSquared (N - T) := by
    have h₁ := hsSquared_nonneg_eq_zero (M - T)
    have h₂ := hsSquared_nonneg_eq_zero (N - T)
    by_cases hMT : M = T
    · have hNT : N - T ≠ 0 := fun h ↦ hne (hMT.trans (sub_eq_zero.mp h).symm)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le h₁.1)
        (mul_pos hb (lt_of_le_of_ne h₂.1 (fun he ↦ hNT (h₂.2 he.symm))))
    · exact add_pos_of_pos_of_nonneg
        (mul_pos ha (lt_of_le_of_ne h₁.1 (fun he ↦ hMT (sub_eq_zero.mp (h₁.2 he.symm)))))
        (mul_nonneg hb.le h₂.1)
  have hcoef : 0 < mu (Fintype.card D) / 2 := by linarith [mu_ge_third hd]
  exact sub_pos.mp ((mul_pos hcoef hvar).trans_le hc)

/-- Strict concavity of the calibrated functional for every ancillary density, including singular
ones. Taking the partial trace of the product records the original label probabilities. -/
theorem calibratedSubentropy_strictConcave {X C : Type*} [Fintype X] [DecidableEq X]
    [Fintype C] [DecidableEq C] (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (ht : ν.trace = 1) :
    StrictConcaveOn ℝ (Set.range (simplexCoordinates X)) (calibratedSubentropy ν) := by
  let D (p : X → ℝ) := (diagonal fun x ↦ (p x : ℂ)) ⊗ₖ ν
  have hD {p : X → ℝ} (hp : p ∈ Set.range (simplexCoordinates X)) :
      (D p).PosSemidef ∧ (D p).trace = 1 := by
    have hd := diagonal_density hp
    exact ⟨hd.1.kronecker hν, (trace_kronecker _ _).trans
      (by rw [hd.2, ht, mul_one])⟩
  have hinj : Function.Injective D := by
    intro p q he
    have recover (r : X → ℝ) :
        partialTraceRight (D r) = diagonal fun x ↦ (r x : ℂ) := by
      ext i j
      change (∑ c, (diagonal (fun x ↦ (r x : ℂ))) i j * ν c c) = _
      rw [← Finset.mul_sum, show ∑ c, ν c c = 1 from ht, mul_one]
    have h := (recover p).symm.trans ((congrArg partialTraceRight he).trans (recover q))
    funext i
    simpa using congrArg (fun M : Matrix X X ℂ ↦ (M i i).re) h
  refine ⟨(simplexCoordinates X).convex_range, ?_⟩
  intro p hp q hq hpq a b ha hb hab
  have h := matrixSubentropy_strictConcave.2 (hD hp) (hD hq) (hinj.ne hpq) ha hb hab
  have hd : D (a • p + b • q) = a • D p + b • D q := by
    ext ⟨i,c⟩ ⟨j,d⟩
    by_cases hij : i = j
    · subst j
      simp [D, kroneckerMap_apply, Matrix.smul_apply, Complex.real_smul, add_mul, mul_assoc]
    · simp [D, kroneckerMap_apply, Matrix.smul_apply, hij]
  change a * (matrixSubentropy (D p) - _) + b * (matrixSubentropy (D q) - _) <
    matrixSubentropy (D (a • p + b • q)) - matrixSubentropy ν
  rw [hd]
  change a * matrixSubentropy (D p) + b * matrixSubentropy (D q) < _ at h
  linarith only [h, congrArg (fun t : ℝ ↦ t * matrixSubentropy ν) hab]

end Papers.arxiv_2611_30220.Ancilla
