/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.SubentropySpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Subentropy of Gram matrices and pinched pure states

Adapted from the author's Lean companion and the Omega Institute's Apache-2.0 sources at
revision `d3e1e931e66ad4a3f54c95ef96cf723edcd7e792`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Pinching

open Matrix MeasureTheory Set Representations
open scoped BigOperators

theorem kernel_rectangular_gram {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℂ) (t : ℝ) :
    subentropyKernel (V.conjTranspose * V) t =
      subentropyKernel (V * V.conjTranspose) t := by
  unfold subentropyKernel
  congr 3
  simpa only [Matrix.smul_mul, Matrix.mul_smul] using
    Matrix.det_one_add_mul_comm ((t⁻¹ : ℝ) • V.conjTranspose) V

/-- Subentropy is invariant under rectangular Gram conversion. -/
theorem matrixSubentropy_rectangular_gram {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℂ) :
    matrixSubentropy (V.conjTranspose * V) =
      matrixSubentropy (V * V.conjTranspose) := by
  unfold matrixSubentropy
  exact integral_congr_ae (Filter.Eventually.of_forall (kernel_rectangular_gram V))

/-- Isometric compression and embedding preserve subentropy. -/
theorem matrixSubentropy_isometric_embedding {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) (J : Matrix ι κ ℂ)
    (hJ : J.conjTranspose * J = 1) :
    matrixSubentropy (J * A * J.conjTranspose) = matrixSubentropy A := by
  unfold matrixSubentropy subentropyKernel
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have h := Matrix.det_one_add_mul_comm ((t⁻¹ : ℝ) • (J * A)) J.conjTranspose
  simp only [Matrix.smul_mul, Matrix.mul_smul] at h
  rw [← Matrix.mul_assoc J.conjTranspose J A, hJ, Matrix.one_mul] at h
  exact congrArg (fun z : ℂ ↦ t / (1 + t) - z.re⁻¹) h

/-- The scalar state of trace one has zero subentropy. -/
private theorem matrixSubentropy_one_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Unique ι] : matrixSubentropy (1 : Matrix ι ι ℂ) = 0 := by
  unfold matrixSubentropy
  have h : ∀ t ∈ Ioi (0 : ℝ), subentropyKernel (1 : Matrix ι ι ℂ) t = 0 := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    simp only [subentropyKernel, Matrix.det_unique, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.smul_apply, mul_one,
      Complex.add_re, Complex.one_re, Complex.real_smul,
      Complex.ofReal_re]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h]
  simp

/-- A normalized rank-one Gram matrix is a pure state and has zero subentropy. -/
theorem matrixSubentropy_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (hv : ∑ i, star (v i) * v i = 1) :
    matrixSubentropy (Matrix.vecMulVec v (star v)) = 0 := by
  let V : Matrix ι Unit ℂ := fun i _ ↦ v i
  have hleft : V.conjTranspose * V = 1 := by
    ext i j
    change (∑ k, star (v k) * v k) = (1 : Matrix Unit Unit ℂ) i j
    simpa using hv
  have hright : V * V.conjTranspose = Matrix.vecMulVec v (star v) := by
    ext i j
    change (∑ k : Unit, v i * star (v j)) = v i * star (v j)
    simp
  rw [← hright, ← matrixSubentropy_rectangular_gram V, hleft]
  exact matrixSubentropy_one_unique

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- Erase off-diagonal classical blocks without changing their entries. -/
@[expose] def blockPinch (A : Matrix (X × B) (X × B) ℂ) : Matrix (X × B) (X × B) ℂ :=
  fun i j ↦ if i.1 = j.1 then A i j else 0

/-- A normalized pure state's pinching gain equals the classical subentropy of its block masses. -/
theorem pure_block_pinching (v : (X × B) → ℂ) (hv : ∑ i, star (v i) * v i = 1) :
    matrixSubentropy (blockPinch (Matrix.vecMulVec v (star v))) -
      matrixSubentropy (Matrix.vecMulVec v (star v)) =
      classicalSubentropy (fun x ↦ ∑ b, Complex.normSq (v (x,b))) := by
  classical
  let W : Matrix (X × B) X ℂ := fun i x ↦ if i.1 = x then v i else 0
  have hleft : W.conjTranspose * W = Matrix.diagonal
      (fun x ↦ ((∑ b, Complex.normSq (v (x,b)) : ℝ) : ℂ)) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases hxy : x = y
    · subst y
      simp [W, Fintype.sum_prod_type,
        Complex.normSq_eq_conj_mul_self]
    · simp [W, Fintype.sum_prod_type, hxy, eq_comm]
  have hright : W * W.conjTranspose =
      blockPinch (Matrix.vecMulVec v (star v)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases hij : i.1 = j.1
    · simp [W, blockPinch, hij,
        Matrix.vecMulVec, Pi.star_apply]
    · simp [W, blockPinch, hij, eq_comm]
  rw [matrixSubentropy_pure v hv, sub_zero, ← hright, ← matrixSubentropy_rectangular_gram W, hleft]
  rfl

end Papers.arxiv_2611_30220.Pinching
