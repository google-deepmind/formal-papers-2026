/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.OrderedEigenvalues
public import Papers.arxiv_2611_30220.MaximalCoupling
public import Papers.arxiv_2611_30220.MixedQubitDistance

/-!
# Trace distance bounds the total variation of ordered spectra

Adding the positive part of the difference gives a common upper bound for two
Hermitian matrices. Summing the coordinatewise inequalities yields the trace-norm bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.SpectralContinuity

open Matrix Continuity MixedQubit
open scoped BigOperators ComplexOrder MatrixOrder

variable {D : Type*} [Fintype D] [DecidableEq D]

private theorem sum_ordered {A : Matrix D D ℂ} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues₀ i = A.trace.re := by
  let e : Fin (Fintype.card D) ≃ D := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hs := congrArg Complex.re hA.trace_eq_sum_eigenvalues
  simp only [Complex.re_sum] at hs
  exact (e.symm.sum_comp hA.eigenvalues₀).symm.trans hs.symm

/-- Trace-norm perturbation inequality for decreasingly ordered eigenvalues
of arbitrary Hermitian matrices, including matrices with repeated eigenvalues. -/
theorem ordered_spectral_l1_le {A B : Matrix D D ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i|) ≤ (CFC.abs (A - B)).trace.re := by
  let P := (A - B)⁺
  let N := (A - B)⁻
  have hH : IsSelfAdjoint (A - B) := hA.sub hB
  have hP := (CFC.posPart_nonneg (A - B)).posSemidef
  have hN := (CFC.negPart_nonneg (A - B)).posSemidef
  have hd : A - B = P - N := (CFC.posPart_sub_negPart _ hH).symm
  let C := B + P
  have hC : C.IsHermitian := hB.add hP.isHermitian
  have ca : C - A = N := by
    change B + P - A = N
    rw [sub_eq_iff_eq_add.mp hd]
    abel
  have cb : C - B = P := by dsimp [C]; abel
  have ha := ordered_eigenvalues_mono hA hC (by rwa [ca])
  have hb := ordered_eigenvalues_mono hB hC (by rwa [cb])
  have point i : |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤
      (hC.eigenvalues₀ i - hA.eigenvalues₀ i) + (hC.eigenvalues₀ i - hB.eigenvalues₀ i) :=
    abs_le.mpr ⟨by linarith [hb i], by linarith [ha i]⟩
  calc
    _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ point i)
    _ = N.trace.re + P.trace.re := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ordered]
      rw [← ca, ← cb, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re]
    _ = _ := by
      rw [← CFC.posPart_add_negPart _ hH, Matrix.trace_add, Complex.add_re]
      exact add_comm _ _

/-- The total variation of ordered spectra is at most the trace distance. -/
theorem ordered_spectrum_totalVariation_le {A B : Matrix D D ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    totalVariation hA.eigenvalues₀ hB.eigenvalues₀ ≤ traceDistance A B :=
  div_le_div_of_nonneg_right (ordered_spectral_l1_le hA hB) (by norm_num)

end Papers.arxiv_2611_30220.SpectralContinuity
