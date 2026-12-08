/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ThreeLabelSignals
import all Papers.arxiv_2611_30220.ThreeLabelSignals
import all Papers.arxiv_2611_30220.BinaryPureStatistic

import all Papers.arxiv_2611_30220.EnsembleContinuity

/-! The two spectra, conditional subentropy, and quadratic statistic in Section 6.2. -/
public section
noncomputable section
open Matrix Set Polynomial
open scoped BigOperators ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.ThreeLabelSignals
open Measurement Pinching Representations CompactStability
open Papers.arxiv_2611_30220.BinarySpectra Papers.arxiv_2611_30220.Helstrom
open Papers.arxiv_2611_30220.ClassicalCurve

private def spectrum (ε : ℝ) : Fin 3 → ℝ := ![2/3,1/6+ε,1/6-ε]

private theorem gram_charpoly (ε : ℝ) :
    (gram ε).charpoly = (diagonal (fun x ↦ (spectrum ε x : ℂ))).charpoly := by
  rw [Matrix.charpoly_diagonal,Fin.prod_univ_succ]
  unfold Matrix.charpoly
  rw [Matrix.det_fin_three]
  norm_num [Matrix.charmatrix_apply,gram,spectrum,Fin.prod_univ_succ,Matrix.diagonal]
  ring

private theorem diagonal_nonzeroSpectrum (p : Fin 3 → ℝ) :
    nonzeroSpectrum (diagonal (fun x ↦ (p x : ℂ))) =
      ({(p 0 : ℂ), (p 1 : ℂ), (p 2 : ℂ)} : Multiset ℂ).filter (· ≠ 0) := by
  unfold nonzeroSpectrum
  rw [Matrix.charpoly_diagonal]
  suffices h : Multiset.filter (· ≠ (0 : ℂ)) ((p 1 : ℂ) ::ₘ (p 0 : ℂ) ::ₘ {(p 2 : ℂ)}) =
      Multiset.filter (· ≠ (0 : ℂ)) ((p 0 : ℂ) ::ₘ (p 1 : ℂ) ::ₘ {(p 2 : ℂ)}) by
    simpa [Fin.prod_univ_succ, Polynomial.roots_mul, Polynomial.X_sub_C_ne_zero] using h
  rw [Multiset.cons_swap]

private theorem mixture_nonzeroSpectrum_diagonal {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    nonzeroSpectrum ((∑ k, weightedBlocks he k)) =
      nonzeroSpectrum (diagonal (fun x ↦ (spectrum ε x : ℂ))) := by
  rw [mixture_nonzeroSpectrum_gram he]
  exact congrArg (fun f : ℂ[X] ↦ f.roots.filter (· ≠ 0)) (gram_charpoly ε)

/-- The record spectrum and the mixture spectrum, with multiplicities. The closed
parameter interval includes the case when the smaller mixture eigenvalue vanishes. -/
theorem ensemble_spectra {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    nonzeroSpectrum (jointState (weightedBlocks he)) =
      ({2 / 3, 1 / 6, 1 / 6} : Multiset ℂ) ∧
    nonzeroSpectrum ((∑ k, weightedBlocks he k)) =
      ({2 / 3, 1 / 6 + (ε : ℂ), 1 / 6 - (ε : ℂ)} : Multiset ℂ).filter (· ≠ 0) := by
  rw [record_nonzeroSpectrum_diagonal he,mixture_nonzeroSpectrum_diagonal he,
    diagonal_nonzeroSpectrum,diagonal_nonzeroSpectrum]
  norm_num [prior,spectrum,Multiset.filter_cons]

/-- Conditional subentropy is exactly the difference of the classical subentropies of
the two displayed probability vectors. -/
theorem conditional_subentropy {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    conditionalQ (weightedBlocks he) =
      classicalSubentropy ![2 / 3, 1 / 6, 1 / 6] - classicalSubentropy ![2 / 3, 1 / 6 +
        ε, 1 / 6 - ε] := by
  have herm (p : Fin 3 → ℝ) : (diagonal (fun x ↦ (p x : ℂ))).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    ext x
    simp
  have hj : (jointState (weightedBlocks he)).PosSemidef := (record_density (ensemble he)).1
  obtain ⟨ha, _⟩ := blocks_density prior ⟨prior_nonneg, prior_sum⟩
    (fun x ↦ (state he x).1) (fun x ↦ (state he x).2)
  have hm : (∑ x, weightedBlocks he x).PosSemidef :=
    (Finset.sum_nonneg fun i _ ↦ (ha i).nonneg).posSemidef
  unfold conditionalQ
  rw [subentropy_eq_of_nonzeroSpectrum hj.isHermitian (herm prior)
    (record_nonzeroSpectrum_diagonal he),
    subentropy_eq_of_nonzeroSpectrum hm.isHermitian (herm (spectrum ε))
    (mixture_nonzeroSpectrum_diagonal he)]
  rfl

/-- Half the difference of the two purities is exactly ε². -/
theorem quadratic_statistic {ε : ℝ} (he : ε ∈ Icc 0 (1 / 6 : ℝ)) :
    Quadratic.statistic (weightedBlocks he) = ε ^ 2 := by
  rw [Quadratic.statistic_eq_unordered]
  have term (x y : Fin 3) : Quadratic.overlap (weightedBlocks he) x y =
      prior x*prior y*‖amplitude (signal ε x) (signal ε y)‖^2 :=
    scaled_overlap _ _ _ _
  simp only [term,amplitude_matrix he]
  norm_num [Fin.sum_univ_succ,prior,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring_nf
  exact sq_abs ε

end Papers.arxiv_2611_30220.ThreeLabelSignals
