/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.EqualPriorSubentropy
public import Papers.arxiv_2611_30220.QuadraticStatistic
public import Papers.arxiv_2611_30220.EnsembleContinuity

/-! The normalized signals and their weighted Gram matrix in the three-label perturbation. -/
public section
noncomputable section
open Matrix Set Polynomial
open scoped BigOperators MatrixOrder ComplexOrder
namespace Papers.arxiv_2611_30220.ThreeLabelSignals
open Measurement Pinching Representations CompactStability
open Papers.arxiv_2611_30220.BinarySpectra Papers.arxiv_2611_30220.Helstrom

/-- The three-label prior in the perturbation example. -/
@[expose] def prior : Fin 3 → ℝ := ![2/3,1/6,1/6]
theorem prior_nonneg (x : Fin 3) : 0 ≤ prior x := by fin_cases x <;> norm_num [prior]
theorem prior_sum : ∑ x, prior x = 1 := by norm_num [prior,Fin.sum_univ_succ]

/-- Signal coordinates, ordered as in the weighted Gram matrix. -/
@[expose] def signal (ε : ℝ) : Fin 3 → Fin 3 → ℂ :=
  ![![1,0,0],![0,1,0],![0,(6*ε : ℝ),(Real.sqrt (1-36*ε^2) : ℝ)]]

private theorem conj_six : (starRingEnd ℂ) (6 : ℂ) = 6 := map_natCast (starRingEnd ℂ) 6

theorem signal_normalized {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) (x : Fin 3) :
    amplitude (signal ε x) (signal ε x) = 1 := by
  have h : 0 ≤ 1-36*ε^2 := by nlinarith [mul_nonneg he.1 (sub_nonneg.mpr he.2)]
  have hs := congrArg Complex.ofReal (Real.sq_sqrt h)
  push_cast at hs
  fin_cases x <;> norm_num [signal,amplitude,dotProduct,Fin.sum_univ_succ,Complex.star_def,conj_six]
  linear_combination hs

/-- The normalized pure state for each signal vector. -/
@[expose] def state {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) (x : Fin 3) :
    {M : Matrix (Fin 3) (Fin 3) ℂ // M.PosSemidef ∧ M.trace = 1} :=
  ⟨projector (signal ε x), projector_density _ (signal_normalized he x)⟩

/-- The ensemble at perturbation parameter `ε`, including both endpoints. -/
@[expose] def ensemble {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) : Ensemble (Fin 3) (Fin 3) :=
  (⟨prior, mem_simplexWeights.mpr ⟨prior_nonneg, prior_sum⟩⟩, state he)

/-- The three prior-weighted signal matrices. -/
@[expose] def weightedBlocks {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) := blocks (ensemble he)

/-- The signal vectors arranged as the columns of a matrix. -/
@[expose] def signalColumns (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := fun i x ↦ signal ε x i

/-- The weighted Gram matrix of the three normalized vectors. -/
@[expose] def gram (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![2/3,0,0;0,1/6,(ε:ℂ);0,(ε:ℂ),1/6]

/-- The signal amplitudes form the stated three-by-three Gram matrix. -/
theorem amplitude_matrix {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) (x y : Fin 3) :
    amplitude (signal ε x) (signal ε y) = (!![1, 0, 0;0, 1, (6 * ε : ℝ);0, (6 * ε : ℝ), 1] :
      Matrix (Fin 3) (Fin 3) ℂ) x y := by
  by_cases h : x=y
  · subst y
    rw [signal_normalized he]
    fin_cases x <;> rfl
  · fin_cases x <;> fin_cases y <;>
      norm_num [signal,amplitude,dotProduct,Fin.sum_univ_succ,Complex.star_def,conj_six] at *

private theorem column_inner {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    (signalColumns ε).conjTranspose * signalColumns ε =
      !![1, 0, 0;0, 1, (6 * (ε : ℂ));0, (6 * (ε : ℂ)), 1] := by
  ext i j
  change amplitude (signal ε i) (signal ε j) = _
  simpa using amplitude_matrix he i j

/-- The Gram matrix of the columns weighted by the square roots of their priors. -/
theorem weighted_gram {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    let V := signalColumns ε * diagonal (fun x ↦ (Real.sqrt (prior x) : ℂ))
    V.conjTranspose * V = gram ε := by
  dsimp only
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (signalColumns ε).conjTranspose,
    column_inner he]
  have hd : ∀ r : ℝ, star (Real.sqrt r : ℂ) = (Real.sqrt r : ℂ) := fun _ ↦ Complex.conj_ofReal _
  have h2 := congrArg Complex.ofReal (Real.sq_sqrt (show 0 ≤ (2/3 : ℝ) by norm_num))
  have h1 := congrArg Complex.ofReal (Real.sq_sqrt (show 0 ≤ (1/6 : ℝ) by norm_num))
  push_cast at h1 h2
  norm_num at h1 h2
  ext x y
  rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  simp only [Pi.star_apply,hd]
  fin_cases x <;> fin_cases y <;>
    norm_num [prior,gram] <;> first | linear_combination h2 | linear_combination h1 |
      linear_combination 6*(ε:ℂ)*h1

private theorem average_matrix {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    (∑ k, weightedBlocks he k) =
      signalColumns ε * diagonal (fun x ↦ (prior x : ℂ)) * (signalColumns ε).conjTranspose := by
  ext i j
  change (∑ x, prior x • projector (signal ε x)) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,projector,vecMulVec_apply,
    Pi.star_apply,Matrix.mul_diagonal,Matrix.conjTranspose_apply,signalColumns]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem mixture_nonzeroSpectrum_gram {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    nonzeroSpectrum ((∑ k, weightedBlocks he k)) =
      nonzeroSpectrum (gram ε) := by
  rw [average_matrix he,nonzeroSpectrum_mul_comm,← Matrix.mul_assoc,column_inner he]
  congr 1
  ext x y
  rw [mul_diagonal]
  fin_cases x <;> fin_cases y <;> norm_num [prior,gram] <;> ring

private def inclusion (ε : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  fun u k ↦ if u.1=k then signal ε k u.2 else 0

private theorem inclusion_isometry {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    (inclusion ε).conjTranspose * inclusion ε = 1 := by
  ext i j
  by_cases hij : i=j
  · subst j
    simpa [inclusion,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,amplitude,
      dotProduct] using signal_normalized he i
  · simp [inclusion,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,hij,Ne.symm hij,
      apply_ite,ite_mul]

private theorem record_matrix {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    jointState (weightedBlocks he) =
      inclusion ε * diagonal (fun x ↦ (prior x : ℂ)) * (inclusion ε).conjTranspose := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [weightedBlocks, blocks, ensemble, signalBlocks, state, jointState]
  by_cases h : x=y
  · subst y
    change (if x=x then (prior x:ℂ)*(signal ε x i*star (signal ε x j)) else 0) = _
    simp only [↓reduceIte, RCLike.star_def, Matrix.mul_apply, inclusion, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, conjTranspose_apply, apply_ite, star_zero, mul_zero,
      diagonal_apply_eq]
    ring
  · simp [h,Matrix.mul_apply,Matrix.conjTranspose_apply,inclusion,apply_ite,ite_mul]

theorem record_nonzeroSpectrum_diagonal {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    nonzeroSpectrum (jointState (weightedBlocks he)) =
      nonzeroSpectrum (diagonal (fun x ↦ (prior x : ℂ))) := by
  rw [record_matrix he,nonzeroSpectrum_mul_comm,← Matrix.mul_assoc,
    inclusion_isometry he,Matrix.one_mul]

end Papers.arxiv_2611_30220.ThreeLabelSignals
