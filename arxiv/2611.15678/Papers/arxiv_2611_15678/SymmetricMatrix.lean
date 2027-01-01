/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2611_15678.Notation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetric Matrices, Spatial Hessians, and Generalized Slab Hölder Composition

This module provides the Section 5 real symmetric matrix carrier `SymMat n` (`\cS(n)`) with
Frobenius inner product `A : B = tr(A B)`, symmetry and parabolic Hölder continuity of the
spatial Hessian `hessSymMat`, and the normed-space version `holderSpaceOfSlabLipNormed` of
parabolic Hölder composition on a slab.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace ContinuousLinearMap
open scoped NNReal Real InnerProductSpace BigOperators BoundedContinuousFunction

section SymmetricMatrices

/-- The submodule of symmetric `n × n` real matrices inside `EuclideanSpace ℝ (Fin n × Fin n)`.
The inherited Euclidean inner product is the Frobenius inner product `A : B = tr(A B)`. -/
def symMatSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n)) where
  carrier := {A | ∀ i j, A (i, j) = A (j, i)}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro a b ha hb i j
    simp only [PiLp.add_apply]
    rw [ha i j, hb i j]
  smul_mem' := by
    intro c a ha i j
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [ha i j]

/-- Real symmetric `n × n` matrices equipped with the Frobenius inner product and norm. -/
abbrev SymMat (n : ℕ) := ↥(symMatSubmodule n)

/-- Entry `(i, j)` of a symmetric matrix `A : SymMat n`. -/
def SymMat.entry {n : ℕ} (A : SymMat n) (i j : Fin n) : ℝ :=
  A.1 (i, j)

lemma SymMat.entry_symm {n : ℕ} (A : SymMat n) (i j : Fin n) :
    SymMat.entry A i j = SymMat.entry A j i :=
  A.2 i j

lemma SymMat.ext_entry {n : ℕ} {A B : SymMat n}
    (h : ∀ i j, SymMat.entry A i j = SymMat.entry B i j) : A = B :=
  Subtype.ext (PiLp.ext fun ⟨i, j⟩ ↦ h i j)

@[simp]
lemma SymMat.entry_zero {n : ℕ} (i j : Fin n) :
    SymMat.entry (0 : SymMat n) i j = 0 := by
  rw [SymMat.entry]; rfl

@[simp]
lemma SymMat.entry_add {n : ℕ} (A B : SymMat n) (i j : Fin n) :
    SymMat.entry (A + B) i j = SymMat.entry A i j + SymMat.entry B i j := by
  rw [SymMat.entry, SymMat.entry, SymMat.entry]; rfl

@[simp]
lemma SymMat.entry_sub {n : ℕ} (A B : SymMat n) (i j : Fin n) :
    SymMat.entry (A - B) i j = SymMat.entry A i j - SymMat.entry B i j := by
  rw [SymMat.entry, SymMat.entry, SymMat.entry]; rfl

@[simp]
lemma SymMat.entry_neg {n : ℕ} (A : SymMat n) (i j : Fin n) :
    SymMat.entry (-A) i j = -SymMat.entry A i j := by
  rw [SymMat.entry, SymMat.entry]; rfl

@[simp]
lemma SymMat.entry_smul {n : ℕ} (c : ℝ) (A : SymMat n) (i j : Fin n) :
    SymMat.entry (c • A) i j = c * SymMat.entry A i j := by
  rw [SymMat.entry, SymMat.entry]; rfl

/-- Interpret `A : SymMat n` as a Mathlib `Matrix (Fin n) (Fin n) ℝ`. -/
def SymMat.toMatrix {n : ℕ} (A : SymMat n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ SymMat.entry A i j

lemma SymMat.toMatrix_isSymm {n : ℕ} (A : SymMat n) : (SymMat.toMatrix A).IsSymm := by
  ext i j
  exact SymMat.entry_symm A j i

/-- Construct a `SymMat n` from an arbitrary symmetric `n × n` function. -/
def SymMat.ofFn {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) : SymMat n :=
  ⟨WithLp.toLp 2 (fun p : Fin n × Fin n ↦ f p.1 p.2), fun i j ↦ hf i j⟩

@[simp]
lemma SymMat.entry_ofFn {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i)
    (i j : Fin n) :
    SymMat.entry (SymMat.ofFn f hf) i j = f i j := by
  rw [SymMat.entry, SymMat.ofFn]

/-- Symmetrize an arbitrary `n × n` real matrix into `SymMat n`. -/
def SymMat.symmetrize {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : SymMat n :=
  SymMat.ofFn (fun i j ↦ (1 / 2 : ℝ) * (M i j + M j i)) (fun i j ↦ by ring)

@[simp]
lemma SymMat.entry_symmetrize {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    SymMat.entry (SymMat.symmetrize M) i j = (1 / 2 : ℝ) * (M i j + M j i) := by
  rw [SymMat.symmetrize, SymMat.entry_ofFn]

/-- Matrix trace of `A : SymMat n`. -/
def SymMat.tr {n : ℕ} (A : SymMat n) : ℝ :=
  ∑ i : Fin n, SymMat.entry A i i

lemma SymMat.tr_def {n : ℕ} (A : SymMat n) :
    SymMat.tr A = ∑ i : Fin n, SymMat.entry A i i := by
  rw [SymMat.tr]

lemma SymMat.tr_eq_matrix_trace {n : ℕ} (A : SymMat n) :
    SymMat.tr A = (SymMat.toMatrix A).trace := by
  rw [SymMat.tr, SymMat.toMatrix]; rfl

@[simp]
lemma SymMat.tr_zero {n : ℕ} : SymMat.tr (0 : SymMat n) = 0 := by
  simp [SymMat.tr]

@[simp]
lemma SymMat.tr_add {n : ℕ} (A B : SymMat n) :
    SymMat.tr (A + B) = SymMat.tr A + SymMat.tr B := by
  simp [SymMat.tr, Finset.sum_add_distrib]

@[simp]
lemma SymMat.tr_smul {n : ℕ} (c : ℝ) (A : SymMat n) :
    SymMat.tr (c • A) = c * SymMat.tr A := by
  simp [SymMat.tr, Finset.mul_sum]

/-- Frobenius inner product `A : B = ∑_{i,j} A_{ij} B_{ij}` on `SymMat n`. -/
def SymMat.frobInner {n : ℕ} (A B : SymMat n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, SymMat.entry A i j * SymMat.entry B i j

lemma SymMat.inner_eq_frobInner {n : ℕ} (A B : SymMat n) :
    ⟪A, B⟫_ℝ = SymMat.frobInner A B := by
  change ⟪A.1, B.1⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, SymMat.entry A i j * SymMat.entry B i j
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, SymMat.entry]
  exact mul_comm _ _

lemma SymMat.frobInner_comm {n : ℕ} (A B : SymMat n) :
    SymMat.frobInner A B = SymMat.frobInner B A := by
  simp only [SymMat.frobInner, mul_comm]

lemma SymMat.frobInner_eq_trace_mul {n : ℕ} (A B : SymMat n) :
    SymMat.frobInner A B = (SymMat.toMatrix A * SymMat.toMatrix B).trace := by
  simp only [SymMat.frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, SymMat.toMatrix,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SymMat.entry_symm B j i]

lemma SymMat.norm_sq_eq_frobInner {n : ℕ} (A : SymMat n) :
    ‖A‖ ^ 2 = SymMat.frobInner A A := by
  rw [← SymMat.inner_eq_frobInner, real_inner_self_eq_norm_sq]

lemma SymMat.abs_entry_le_norm {n : ℕ} (A : SymMat n) (i j : Fin n) :
    |SymMat.entry A i j| ≤ ‖A‖ := by
  have hsq : (SymMat.entry A i j) ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [SymMat.norm_sq_eq_frobInner, SymMat.frobInner]
    have hinner :
        (SymMat.entry A i j) ^ 2 ≤ ∑ k : Fin n, SymMat.entry A i k * SymMat.entry A i k := by
      simpa only [sq] using
        Finset.single_le_sum (f := fun k ↦ SymMat.entry A i k * SymMat.entry A i k)
          (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    refine hinner.trans ?_
    exact Finset.single_le_sum
      (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (SymMat.entry A r k))
      (Finset.mem_univ i)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg A))

/-- Rank-one symmetric matrix `ξ ⊗ ξ`. -/
def SymMat.rankOne {n : ℕ} (ξ : Euc n) : SymMat n :=
  SymMat.ofFn (fun i j ↦ ξ i * ξ j) (fun _ _ ↦ mul_comm _ _)

@[simp]
lemma SymMat.entry_rankOne {n : ℕ} (ξ : Euc n) (i j : Fin n) :
    SymMat.entry (SymMat.rankOne ξ) i j = ξ i * ξ j := by
  rw [SymMat.rankOne, SymMat.entry_ofFn]

@[simp]
lemma SymMat.tr_rankOne {n : ℕ} (ξ : Euc n) :
    SymMat.tr (SymMat.rankOne ξ) = ‖ξ‖ ^ 2 := by
  rw [SymMat.tr, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SymMat.entry_rankOne, Real.norm_eq_abs, ← sq, sq_abs, sq]

lemma SymMat.norm_rankOne {n : ℕ} (ξ : Euc n) :
    ‖SymMat.rankOne ξ‖ = ‖ξ‖ ^ 2 := by
  have hsq : ‖SymMat.rankOne ξ‖ ^ 2 = (‖ξ‖ ^ 2) ^ 2 := by
    rw [SymMat.norm_sq_eq_frobInner, SymMat.frobInner]
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) * (ξ i * ξ j)) =
          (∑ i : Fin n, ‖ξ i‖ ^ 2) * (∑ j : Fin n, ‖ξ j‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    calc
      ∑ i : Fin n, ∑ j : Fin n,
          SymMat.entry (SymMat.rankOne ξ) i j * SymMat.entry (SymMat.rankOne ξ) i j
          = ∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) * (ξ i * ξ j) := by
        simp [SymMat.entry_rankOne]
      _ = (∑ i : Fin n, ‖ξ i‖ ^ 2) * (∑ j : Fin n, ‖ξ j‖ ^ 2) := hsum
      _ = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
      _ = (‖ξ‖ ^ 2) ^ 2 := by ring
  nlinarith only [hsq, norm_nonneg (SymMat.rankOne ξ), sq_nonneg ‖ξ‖]

/-- Positive semidefiniteness of a symmetric matrix `A : SymMat n`. -/
def SymMat.isPosSemidef {n : ℕ} (A : SymMat n) : Prop :=
  ∀ ξ : Euc n, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, SymMat.entry A i j * ξ i * ξ j

lemma SymMat.isPosSemidef_iff {n : ℕ} (A : SymMat n) :
    SymMat.isPosSemidef A ↔
      ∀ ξ : Euc n, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, SymMat.entry A i j * ξ i * ξ j := by
  rw [SymMat.isPosSemidef]

lemma SymMat.rankOne_isPosSemidef {n : ℕ} (ξ : Euc n) :
    SymMat.isPosSemidef (SymMat.rankOne ξ) := by
  intro η
  have hsq :
      (∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) * η i * η j) =
        (∑ i : Fin n, ξ i * η i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  change 0 ≤ ∑ i : Fin n, ∑ j : Fin n, SymMat.entry (SymMat.rankOne ξ) i j * η i * η j
  simp only [SymMat.entry_rankOne]
  rw [hsq]
  exact sq_nonneg _

lemma SymMat.smul_isPosSemidef {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : SymMat n}
    (hA : SymMat.isPosSemidef A) : SymMat.isPosSemidef (c • A) := by
  intro ξ
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, SymMat.entry (c • A) i j * ξ i * ξ j) =
        c * ∑ i : Fin n, ∑ j : Fin n, SymMat.entry A i j * ξ i * ξ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [SymMat.entry_smul]
    ring
  rw [hsum]
  exact mul_nonneg hc (hA ξ)

lemma SymMat.frobInner_rankOne {n : ℕ} (A : SymMat n) (ξ : Euc n) :
    SymMat.frobInner A (SymMat.rankOne ξ) =
      ∑ i : Fin n, ∑ j : Fin n, SymMat.entry A i j * ξ i * ξ j := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [SymMat.entry_rankOne]
  ring

/-- Entry projection `A ↦ A_{ij}` as a continuous linear map `SymMat n →L[ℝ] ℝ`. -/
def symMatEntryL (n : ℕ) (i j : Fin n) : SymMat n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ SymMat.entry A i j
      map_add' := fun A B ↦ SymMat.entry_add A B i j
      map_smul' := fun c A ↦ SymMat.entry_smul c A i j }
    1 fun A ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact SymMat.abs_entry_le_norm A i j

@[simp]
lemma symMatEntryL_apply (n : ℕ) (i j : Fin n) (A : SymMat n) :
    symMatEntryL n i j A = SymMat.entry A i j := by
  rw [symMatEntryL]; rfl

/-- Symmetrized matrix extraction `(Euc n →L[ℝ] Euc n →L[ℝ] ℝ) →L[ℝ] SymMat n`. -/
def bilinToSymMatL (n : ℕ) : (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) →L[ℝ] SymMat n :=
  LinearMap.mkContinuous
    { toFun := fun A ↦
        SymMat.symmetrize (Matrix.of fun i j ↦
          A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      map_add' := fun A B ↦ SymMat.ext_entry fun i j ↦ by
        rw [SymMat.entry_add, SymMat.entry_symmetrize, SymMat.entry_symmetrize,
          SymMat.entry_symmetrize]
        simp only [Matrix.of_apply, _root_.add_apply]
        ring
      map_smul' := fun c A ↦ SymMat.ext_entry fun i j ↦ by
        rw [SymMat.entry_smul, SymMat.entry_symmetrize, SymMat.entry_symmetrize]
        simp only [Matrix.of_apply, _root_.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    (n : ℝ) fun A ↦ by
      have hsq :
          ‖SymMat.symmetrize (Matrix.of fun i j ↦
              A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖ ^ 2 ≤
            ((n : ℝ) * ‖A‖) ^ 2 := by
        rw [SymMat.norm_sq_eq_frobInner, SymMat.frobInner]
        have hterm : ∀ i j : Fin n,
            SymMat.entry (SymMat.symmetrize (Matrix.of fun r s ↦
              A (EuclideanSpace.single r 1) (EuclideanSpace.single s 1))) i j ^ 2 ≤
              ‖A‖ ^ 2 := by
          intro i j
          have habs :
              |SymMat.entry (SymMat.symmetrize (Matrix.of fun r s ↦
                A (EuclideanSpace.single r 1) (EuclideanSpace.single s 1))) i j| ≤ ‖A‖ := by
            rw [SymMat.entry_symmetrize, Matrix.of_apply, Matrix.of_apply]
            have hbound : ∀ r s : Fin n,
                |A (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)| ≤ ‖A‖ := by
              intro r s
              have hr : ‖EuclideanSpace.single r (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]
              have hs : ‖EuclideanSpace.single s (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]
              have h1 : ‖A (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)‖ ≤
                  ‖A (EuclideanSpace.single r 1)‖ * ‖EuclideanSpace.single s (1 : ℝ)‖ :=
                (A (EuclideanSpace.single r 1)).le_opNorm _
              have h2 : ‖A (EuclideanSpace.single r 1)‖ ≤
                  ‖A‖ * ‖EuclideanSpace.single r (1 : ℝ)‖ :=
                A.le_opNorm _
              rw [Real.norm_eq_abs] at h1
              calc
                |A (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)|
                    ≤ ‖A (EuclideanSpace.single r 1)‖ *
                        ‖EuclideanSpace.single s (1 : ℝ)‖ := h1
                _ ≤ (‖A‖ * ‖EuclideanSpace.single r (1 : ℝ)‖) *
                      ‖EuclideanSpace.single s (1 : ℝ)‖ := by gcongr
                _ ≤ ‖A‖ * 1 * 1 := by gcongr
                _ = ‖A‖ := by ring
            have htri :
                |(1 / 2 : ℝ) * (A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                    A (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))| ≤
                  (1 / 2 : ℝ) * (|A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| +
                    |A (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)|) := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
              gcongr
              exact abs_add_le _ _
            refine htri.trans ?_
            linarith only [hbound i j, hbound j i]
          exact sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
        calc
          ∑ i : Fin n, ∑ j : Fin n,
              SymMat.entry (SymMat.symmetrize (Matrix.of fun r s ↦
                A (EuclideanSpace.single r 1) (EuclideanSpace.single s 1))) i j *
                SymMat.entry (SymMat.symmetrize (Matrix.of fun r s ↦
                  A (EuclideanSpace.single r 1) (EuclideanSpace.single s 1))) i j
              = ∑ i : Fin n, ∑ j : Fin n,
                  SymMat.entry (SymMat.symmetrize (Matrix.of fun r s ↦
                    A (EuclideanSpace.single r 1) (EuclideanSpace.single s 1))) i j ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                ring
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖A‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
          _ = ((n : ℝ) * ‖A‖) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      exact le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg A))

lemma bilinToSymMatL_apply_symm {n : ℕ} (A : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
    (hA : ∀ i j, A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      A (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
    (i j : Fin n) :
    SymMat.entry (bilinToSymMatL n A) i j =
      A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  change SymMat.entry (SymMat.symmetrize (Matrix.of fun r s ↦
      A (EuclideanSpace.single r 1) (EuclideanSpace.single s 1))) i j = _
  rw [SymMat.entry_symmetrize, Matrix.of_apply, Matrix.of_apply, hA j i]
  ring

end SymmetricMatrices

section SpatialHessian

/-- Symmetry of the spatial second Fréchet derivative of `u : XT n hT α`. -/
lemma spatialSecondFDerivL_symm {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (u : XT n hT α)
    (p : Slab n T) (v w : Euc n) :
    spatialSecondFDerivL u p v w = spatialSecondFDerivL u p w v := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have h1 : ∀ y : Euc n,
      HasFDerivAt (fun z ↦ u (slabMk z t)) (spatialFDerivL u (slabMk y t)) y :=
    fun y ↦ u.hasSpatialFDerivAt t y
  have h2 :
      HasFDerivAt (fun y ↦ spatialFDerivL u (slabMk y t))
        (spatialSecondFDerivL u (slabMk x t)) x :=
    u.hasSpatialSecondFDerivAt t x
  exact second_derivative_symmetric_of_eventually (Filter.Eventually.of_forall h1) h2 v w

/-- Extract the symmetric spatial Hessian matrix `D²u(x, t) : SymMat n` of `u : XT n hT α`. -/
def hessSymMat {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) : SymMat n :=
  SymMat.ofFn
    (fun i j ↦ spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (fun _i _j ↦ spatialSecondFDerivL_symm u p _ _)

/-- Parabolic Hölder spatial Hessian field `D²u` valued in `SymMat n`. -/
def hessSymMatHolderL {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} :
    XT n hT α →L[ℝ] HolderSpace α (Slab n T) (SymMat n) :=
  (HolderSpace.compLeftL (α := α) (X := Slab n T) (bilinToSymMatL n)).comp
    (spatialSecondFDerivL :
      ParabolicC2HolderSpace α (Euc n) ℝ hT →L[ℝ]
        HolderSpace α (slab (E := Euc n) 0 T) (Euc n →L[ℝ] Euc n →L[ℝ] ℝ))

@[simp]
lemma hessSymMat_entry {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) (i j : Fin n) :
    SymMat.entry (hessSymMat u p) i j =
      spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [hessSymMat, SymMat.entry_ofFn]

@[simp]
lemma hessSymMatHolderL_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) :
    hessSymMatHolderL u p = hessSymMat u p := by
  refine SymMat.ext_entry fun i j ↦ ?_
  rw [hessSymMatHolderL, ContinuousLinearMap.comp_apply, HolderSpace.compLeftL_apply,
    hessSymMat_entry]
  exact bilinToSymMatL_apply_symm _ (fun r s ↦ spatialSecondFDerivL_symm u p _ _) i j

@[simp]
lemma hessSymMat_add {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u v : XT n hT α) (p : Slab n T) :
    hessSymMat (u + v) p = hessSymMat u p + hessSymMat v p := by
  simp only [← hessSymMatHolderL_apply, map_add, HolderSpace.add_apply]

@[simp]
lemma hessSymMat_sub {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u v : XT n hT α) (p : Slab n T) :
    hessSymMat (u - v) p = hessSymMat u p - hessSymMat v p := by
  simp only [← hessSymMatHolderL_apply, map_sub, HolderSpace.sub_apply]

@[simp]
lemma hessSymMat_neg {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) :
    hessSymMat (-u) p = -hessSymMat u p := by
  simp only [← hessSymMatHolderL_apply, map_neg, HolderSpace.neg_apply]

@[simp]
lemma hessSymMat_zero {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (p : Slab n T) :
    hessSymMat (0 : XT n hT α) p = 0 := by
  simp only [← hessSymMatHolderL_apply, map_zero, HolderSpace.zero_apply]

lemma continuous_hessSymMat {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (u : XT n hT α) :
    Continuous (fun p : Slab n T ↦ hessSymMat u p) := by
  have hc := (hessSymMatHolderL u).continuous
  refine hc.congr fun p ↦ ?_
  exact hessSymMatHolderL_apply u p

lemma norm_spatialSecondFDerivL_op_le {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) :
    ‖spatialSecondFDerivL u‖ ≤ ‖u‖ := by
  have hL :
      ‖(spatialSecondFDerivL :
        ParabolicC2HolderSpace α (Euc n) ℝ hT →L[ℝ]
          HolderSpace α (slab (E := Euc n) 0 T) (Euc n →L[ℝ] Euc n →L[ℝ] ℝ))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    exact norm_spatialSecondFDerivL_le v
  have h1 := ContinuousLinearMap.le_opNorm
    (spatialSecondFDerivL :
      ParabolicC2HolderSpace α (Euc n) ℝ hT →L[ℝ]
        HolderSpace α (slab (E := Euc n) 0 T) (Euc n →L[ℝ] Euc n →L[ℝ] ℝ)) u
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg u) hL)

lemma hessSymMat_norm_le {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) :
    ‖hessSymMat u p‖ ≤ (n : ℝ) * ‖u‖ := by
  rw [← hessSymMatHolderL_apply, hessSymMatHolderL, ContinuousLinearMap.comp_apply,
    HolderSpace.compLeftL_apply]
  refine ((bilinToSymMatL n).le_opNorm _).trans ?_
  have hp : ‖spatialSecondFDerivL u p‖ ≤ ‖u‖ :=
    (HolderSpace.norm_apply_le _ p).trans (norm_spatialSecondFDerivL_op_le u)
  have hbn : ‖bilinToSymMatL n‖ ≤ (n : ℝ) :=
    LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg n) _
  calc
    ‖bilinToSymMatL n‖ * ‖spatialSecondFDerivL u p‖
        ≤ (n : ℝ) * ‖u‖ := by gcongr
    _ = (n : ℝ) * ‖u‖ := rfl

lemma hessSymMat_sub_norm_le {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p q : Slab n T) :
    ‖hessSymMat u p - hessSymMat u q‖ ≤ (n : ℝ) * ‖u‖ * dist p q ^ (α : ℝ) := by
  rw [← hessSymMatHolderL_apply, ← hessSymMatHolderL_apply, hessSymMatHolderL,
    ContinuousLinearMap.comp_apply, HolderSpace.compLeftL_apply, HolderSpace.compLeftL_apply]
  rw [← map_sub]
  refine ((bilinToSymMatL n).le_opNorm _).trans ?_
  have hbn : ‖bilinToSymMatL n‖ ≤ (n : ℝ) :=
    LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg n) _
  have hdist : ‖spatialSecondFDerivL u p - spatialSecondFDerivL u q‖ ≤
      ‖u‖ * dist p q ^ (α : ℝ) := by
    rw [← dist_eq_norm]
    have hhw := (spatialSecondFDerivL u).holderWith.dist_le p q
    have hnn : (nnHolderNorm α (spatialSecondFDerivL u : Slab n T → _) : ℝ) ≤
        ‖spatialSecondFDerivL u‖ := by
      simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
        (spatialSecondFDerivL u).nnHolderNorm_le
    exact hhw.trans (mul_le_mul_of_nonneg_right (hnn.trans (norm_spatialSecondFDerivL_op_le u))
      (Real.rpow_nonneg dist_nonneg _))
  calc
    ‖bilinToSymMatL n‖ * ‖spatialSecondFDerivL u p - spatialSecondFDerivL u q‖
        ≤ (n : ℝ) * (‖u‖ * dist p q ^ (α : ℝ)) := by gcongr
    _ = (n : ℝ) * ‖u‖ * dist p q ^ (α : ℝ) := by ring

lemma frobInner_hessSymMat {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (A : SymMat n) (u : XT n hT α) (p : Slab n T) :
    SymMat.frobInner A (hessSymMat u p) =
      ∑ i : Fin n, ∑ j : Fin n, SymMat.entry A i j *
        spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp only [SymMat.frobInner, hessSymMat_entry]

end SpatialHessian

section GeneralizedSlabHolder

/-- Generalized parabolic Hölder composition on a slab: if `v : Slab n T → V` satisfies
`‖v p‖ ≤ R` and `‖v p - v q‖ ≤ C_v * dist p q ^ α` (`0 ≤ α ≤ 1`), and `Φ : Euc n → V → G`
is bounded by `M` and `L`-Lipschitz on `ℝⁿ × B̄(0, R)`, then `p ↦ Φ (slabSpace p) (v p)` lies in
`HolderSpace α (Slab n T) G` with norm bound `M + max (2 * M) (L * (1 + C_v))`. -/
def holderSpaceOfSlabLipNormed {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {V : Type} [NormedAddCommGroup V]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Slab n T → V) (Φ : Euc n → V → G)
    (R M L C_v : ℝ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (_hCv0 : 0 ≤ C_v)
    (hv_cont : Continuous v)
    (hv_bdd : ∀ p, ‖v p‖ ≤ R)
    (hv_hol : ∀ p q, ‖v p - v q‖ ≤ C_v * dist p q ^ (α : ℝ))
    (hΦ_bdd : ∀ x z, ‖z‖ ≤ R → ‖Φ x z‖ ≤ M)
    (hΦ_lip : ∀ x y z w, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖Φ x z - Φ y w‖ ≤ L * (‖x - y‖ + ‖z - w‖)) :
    HolderSpace α (Slab n T) G :=
  let K : ℝ≥0 := ⟨max (2 * M) (L * (1 + C_v)), le_max_of_le_left (by linarith)⟩
  have hhol : HolderWith K α (fun p : Slab n T ↦ Φ (slabSpace p) (v p)) := by
    refine holderWith_of_norm_le fun p q ↦ ?_
    by_cases hpq : dist p q ≤ 1
    · have hx : ‖slabSpace p - slabSpace q‖ ≤ dist p q ^ (α : ℝ) := by
        have hdx : ‖slabSpace p - slabSpace q‖ ≤ dist p q := by
          simpa [dist_eq_norm] using dist_slabSpace_le p q
        by_cases h0 : dist p q = 0
        · have hzero : ‖slabSpace p - slabSpace q‖ = 0 :=
            le_antisymm (hdx.trans_eq h0) (norm_nonneg _)
          rw [hzero]
          exact Real.rpow_nonneg dist_nonneg _
        · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc ‖slabSpace p - slabSpace q‖ ≤ dist p q := hdx
            _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ dist p q ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hpq hα1
      calc ‖Φ (slabSpace p) (v p) - Φ (slabSpace q) (v q)‖
          ≤ L * (‖slabSpace p - slabSpace q‖ + ‖v p - v q‖) :=
            hΦ_lip _ _ _ _ (hv_bdd p) (hv_bdd q)
        _ ≤ L * (dist p q ^ (α : ℝ) + C_v * dist p q ^ (α : ℝ)) := by
            gcongr; exact hv_hol p q
        _ = (L * (1 + C_v)) * dist p q ^ (α : ℝ) := by ring
        _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by
            gcongr; exact le_max_right _ _
    · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
      have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
      calc ‖Φ (slabSpace p) (v p) - Φ (slabSpace q) (v q)‖
          ≤ ‖Φ (slabSpace p) (v p)‖ + ‖Φ (slabSpace q) (v q)‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hΦ_bdd _ _ (hv_bdd p)) (hΦ_bdd _ _ (hv_bdd q))
        _ = (2 * M) * 1 := by ring
        _ ≤ (2 * M) * dist p q ^ (α : ℝ) := by gcongr
        _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by
            gcongr; exact le_max_left _ _
  have hcont : Continuous (fun p : Slab n T ↦ Φ (slabSpace p) (v p)) := by
    rw [Metric.continuous_iff]
    intro p ε hε
    let η : ℝ := ε / (2 * (L + 1))
    have hη : 0 < η := by positivity
    rcases Metric.continuous_iff.mp hv_cont p η hη with ⟨δv, hδv, hv_near⟩
    refine ⟨min η δv, lt_min hη hδv, fun q hq ↦ ?_⟩
    have h1 : dist q p < η := hq.trans_le (min_le_left _ _)
    have h2 : dist (v q) (v p) < η := hv_near q (hq.trans_le (min_le_right _ _))
    have hx : ‖slabSpace q - slabSpace p‖ < η :=
      (dist_slabSpace_le q p).trans_lt h1 |> fun h ↦ by simpa [dist_eq_norm] using h
    have hv' : ‖v q - v p‖ < η := by simpa [dist_eq_norm] using h2
    calc dist (Φ (slabSpace q) (v q)) (Φ (slabSpace p) (v p))
        = ‖Φ (slabSpace q) (v q) - Φ (slabSpace p) (v p)‖ := dist_eq_norm _ _
      _ ≤ L * (‖slabSpace q - slabSpace p‖ + ‖v q - v p‖) :=
          hΦ_lip _ _ _ _ (hv_bdd q) (hv_bdd p)
      _ ≤ L * (η + η) := by gcongr
      _ < (L + 1) * (2 * η) := by nlinarith [show 0 < η from hη]
      _ = ε := by dsimp [η]; field_simp
  let gBCF : Slab n T →ᵇ G :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ Φ (slabSpace p) (v p))
      hcont M fun p ↦ hΦ_bdd _ _ (hv_bdd p)
  have hg : MemHolder α (gBCF : Slab n T → G) := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact hhol.memHolder
  HolderSpace.ofBoundedContinuousFunction gBCF hg

@[simp]
lemma holderSpaceOfSlabLipNormed_apply {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {V : Type} [NormedAddCommGroup V]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Slab n T → V) (Φ : Euc n → V → G)
    (R M L C_v : ℝ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hCv0 : 0 ≤ C_v)
    (hv_cont : Continuous v) (hv_bdd : ∀ p, ‖v p‖ ≤ R)
    (hv_hol : ∀ p q, ‖v p - v q‖ ≤ C_v * dist p q ^ (α : ℝ))
    (hΦ_bdd : ∀ x z, ‖z‖ ≤ R → ‖Φ x z‖ ≤ M)
    (hΦ_lip : ∀ x y z w, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖Φ x z - Φ y w‖ ≤ L * (‖x - y‖ + ‖z - w‖))
    (p : Slab n T) :
    holderSpaceOfSlabLipNormed hα1 v Φ R M L C_v hM0 hL0 hCv0
        hv_cont hv_bdd hv_hol hΦ_bdd hΦ_lip p = Φ (slabSpace p) (v p) := by
  dsimp [holderSpaceOfSlabLipNormed]
  simp [HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

lemma norm_holderSpaceOfSlabLipNormed_le {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {V : Type} [NormedAddCommGroup V]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Slab n T → V) (Φ : Euc n → V → G)
    (R M L C_v : ℝ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hCv0 : 0 ≤ C_v)
    (hv_cont : Continuous v) (hv_bdd : ∀ p, ‖v p‖ ≤ R)
    (hv_hol : ∀ p q, ‖v p - v q‖ ≤ C_v * dist p q ^ (α : ℝ))
    (hΦ_bdd : ∀ x z, ‖z‖ ≤ R → ‖Φ x z‖ ≤ M)
    (hΦ_lip : ∀ x y z w, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖Φ x z - Φ y w‖ ≤ L * (‖x - y‖ + ‖z - w‖)) :
    ‖holderSpaceOfSlabLipNormed hα1 v Φ R M L C_v hM0 hL0 hCv0
        hv_cont hv_bdd hv_hol hΦ_bdd hΦ_lip‖ ≤ M + max (2 * M) (L * (1 + C_v)) := by
  set f := holderSpaceOfSlabLipNormed hα1 v Φ R M L C_v hM0 hL0 hCv0
    hv_cont hv_bdd hv_hol hΦ_bdd hΦ_lip
  let K : ℝ≥0 := ⟨max (2 * M) (L * (1 + C_v)), le_max_of_le_left (by linarith)⟩
  have hbd : ∀ p : Slab n T, ‖f p‖ ≤ M := fun p ↦ by
    simpa [f] using hΦ_bdd (slabSpace p) (v p) (hv_bdd p)
  have hhol : HolderWith K α f := by
    refine holderWith_of_norm_le fun p q ↦ ?_
    simp only [f, holderSpaceOfSlabLipNormed_apply]
    by_cases hpq : dist p q ≤ 1
    · have hx : ‖slabSpace p - slabSpace q‖ ≤ dist p q ^ (α : ℝ) := by
        have hdx : ‖slabSpace p - slabSpace q‖ ≤ dist p q := by
          simpa [dist_eq_norm] using dist_slabSpace_le p q
        by_cases h0 : dist p q = 0
        · have hzero : ‖slabSpace p - slabSpace q‖ = 0 :=
            le_antisymm (hdx.trans_eq h0) (norm_nonneg _)
          rw [hzero]
          exact Real.rpow_nonneg dist_nonneg _
        · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc ‖slabSpace p - slabSpace q‖ ≤ dist p q := hdx
            _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ dist p q ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hpq hα1
      calc ‖Φ (slabSpace p) (v p) - Φ (slabSpace q) (v q)‖
          ≤ L * (‖slabSpace p - slabSpace q‖ + ‖v p - v q‖) :=
            hΦ_lip _ _ _ _ (hv_bdd p) (hv_bdd q)
        _ ≤ L * (dist p q ^ (α : ℝ) + C_v * dist p q ^ (α : ℝ)) := by
            gcongr; exact hv_hol p q
        _ = (L * (1 + C_v)) * dist p q ^ (α : ℝ) := by ring
        _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by
            gcongr; exact le_max_right _ _
    · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
      have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
      calc ‖Φ (slabSpace p) (v p) - Φ (slabSpace q) (v q)‖
          ≤ ‖Φ (slabSpace p) (v p)‖ + ‖Φ (slabSpace q) (v q)‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hΦ_bdd _ _ (hv_bdd p)) (hΦ_bdd _ _ (hv_bdd q))
        _ = (2 * M) * 1 := by ring
        _ ≤ (2 * M) * dist p q ^ (α : ℝ) := by gcongr
        _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by
            gcongr; exact le_max_left _ _
  exact HolderSpace.norm_le_of_norm_le_of_holderWith hM0 hbd hhol

end GeneralizedSlabHolder

end Papers.arxiv_2611_15678
