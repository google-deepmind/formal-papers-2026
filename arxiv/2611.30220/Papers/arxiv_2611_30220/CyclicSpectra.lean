/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CyclicSignals
public import Papers.arxiv_2611_30220.NonzeroSpectrum
public import Papers.arxiv_2611_30220.PinchingGram

/-! The spectra of the uniform three-signal ensemble and its conditional subentropy. -/
public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace Papers.arxiv_2611_30220.Cyclic
open Papers.arxiv_2611_30220.BinarySpectra Papers.arxiv_2611_30220.ClassicalCurve
open Representations Pinching Measurement

theorem average_matrix (lam : Three → ℝ) (hp : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) :
    (∑ k, signalBlocks₃ lam hp hs k) =
      diagonal (fun j ↦ (lam j : ℂ)) := by
  change (∑ k : Three, (1/3 : ℝ) • projector (signal lam k)) = _
  rw [← Finset.smul_sum]
  unfold signal
  rw [wave_projector_sum, ← diagonal_smul]
  congr 1
  funext j
  simp only [Pi.smul_apply, Complex.real_smul, ← Complex.ofReal_pow, Real.sq_sqrt (hp _)]
  push_cast
  ring

private def inclusion (lam : Three → ℝ) : Matrix (Three × Three) Three ℂ :=
  fun u k ↦ if u.1 = k then signal lam k u.2 else 0

private theorem inclusion_isometry (lam : Three → ℝ) (hp : ∀ j, 0 ≤ lam j)
    (hs : ∑ j, lam j = 1) : (inclusion lam).conjTranspose * inclusion lam = 1 := by
  ext i j
  by_cases hij : i=j
  · subst j
    simpa [inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      amplitude, dotProduct] using signal_normalized lam hp hs i
  · simp [inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hij,
    Ne.symm hij,
      apply_ite, ite_mul]

private theorem joint_matrix (lam : Three → ℝ) (hp : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) :
    jointState (signalBlocks₃ lam hp hs) =
      inclusion lam * diagonal (fun _ : Three ↦ (1 / 3 : ℂ)) * (inclusion lam).conjTranspose := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [jointState, signalBlocks₃, signalBlocks, signalState, prior]
  by_cases h : x=y
  · subst y
    change (if x=x then ((1/3 : ℝ) : ℂ) * (signal lam x i * star (signal lam x j)) else 0) = _
    simp only [↓reduceIte, one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, RCLike.star_def,
      Matrix.mul_apply, inclusion, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      conjTranspose_apply, apply_ite, star_zero, mul_zero, diagonal_apply_eq]
    ring
  · simp [h, Matrix.mul_apply, Matrix.conjTranspose_apply, inclusion, apply_ite, ite_mul]

/-- The joint state has exactly three nonzero eigenvalues, each equal to one third. -/
theorem joint_spectrum (lam : Three → ℝ) (hp : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) :
    nonzeroSpectrum (jointState (signalBlocks₃ lam hp hs)) =
      3 • ({1 / 3} : Multiset ℂ) := by
  rw [joint_matrix, nonzeroSpectrum_mul_comm, ← Matrix.mul_assoc, inclusion_isometry lam hp hs,
    Matrix.one_mul]
  unfold nonzeroSpectrum
  rw [Matrix.charpoly_diagonal]
  norm_num [ZMod.card, Polynomial.roots_pow, Polynomial.roots_X_sub_C, succ_nsmul,
    Multiset.filter_add, Multiset.filter_singleton]

/-- Equation (cyclic-conditional), including probability vectors with zero entries. -/
theorem cyclic_conditional_subentropy (lam : Three → ℝ) (hp : ∀ j, 0 ≤ lam j)
    (hs : ∑ j, lam j = 1) :
    conditionalQ (signalBlocks₃ lam hp hs) =
      Real.log 3 - (harmonic 3 : ℝ) + 1 - classicalSubentropy lam := by
  unfold conditionalQ
  rw [joint_matrix, average_matrix,
    matrixSubentropy_isometric_embedding _ _ (inclusion_isometry lam hp hs)]
  have hu := classical_subentropy_uniform (ι := Three) (by simp [ZMod.card])
  have hu' : matrixSubentropy (diagonal (fun _ : Three ↦ (1/3 : ℂ))) =
      Real.log 3 - (harmonic 3 : ℝ) + 1 := by
    simpa [classicalSubentropy, ZMod.card] using hu
  rw [hu']
  rfl

end Papers.arxiv_2611_30220.Cyclic
