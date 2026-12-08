/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CyclicSignals

import all Papers.arxiv_2611_30220.MixedQubitDistance

/-! Attainment and the matching dual bound for the Fourier measurement of Appendix E. -/
public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.Cyclic
open Measurement Pinching
open Papers.arxiv_2611_30220.Helstrom
open MixedQubit

/-- The weighted Cauchy--Schwarz bound used for arbitrary measurements, including zero weights. -/
theorem wave_cauchy_schwarz (w : Three → ℝ) (hw : ∀ j, 0 ≤ w j) (k : Three) (v : Three → ℂ) :
    ‖amplitude (wave w k) v‖ ^ 2 ≤ (∑ j, w j) * ∑ j, w j * ‖v j‖ ^ 2 := by
  have hterm (j : Three) : ‖star (wave w k j) * v j‖ = w j * ‖v j‖ := by
    simp [wave, phase_normalized, Real.norm_eq_abs, abs_of_nonneg (hw _)]
  have hnorm : ‖amplitude (wave w k) v‖ ≤ ∑ j, w j * ‖v j‖ := by
    simpa only [amplitude, dotProduct, Pi.star_apply, hterm] using
      (norm_sum_le Finset.univ (fun j ↦ star (wave w k j) * v j))
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ ↦ hw i)
    (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
  intro i _
  exact le_of_eq (by ring)

/-- The diagonal dual certificate for the cyclic measurement. -/
@[expose] def dual (w : Three → ℝ) := diagonal (fun j ↦ (((∑ i, w i) * w j : ℝ) : ℂ))

private theorem projector_form (u v : Three → ℂ) :
    star v ⬝ᵥ (projector u *ᵥ v) = ((‖amplitude u v‖ ^ 2 : ℝ) : ℂ) := by
  have hact : projector u *ᵥ v = amplitude u v • u := by
    funext i
    simp only [projector, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, amplitude,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hstar : star v ⬝ᵥ u = star (amplitude u v) := by
    simp [amplitude, dotProduct, star_sum, mul_comm]
  rw [hact, dotProduct_smul, smul_eq_mul, hstar, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

private theorem dual_form (w : Three → ℝ) (v : Three → ℂ) :
    star v ⬝ᵥ (dual w *ᵥ v) = (((∑ j, w j) * ∑ j, w j * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dual, dotProduct, mulVec_diagonal, Pi.star_apply, Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro j _
  have h : v j * star (v j) = ((‖v j‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← h]
  ring

theorem dual_dominates (w : Three → ℝ) (hw : ∀ j, 0 ≤ w j) (k : Three) :
    (dual w - projector (wave w k)).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  have hdual : (dual w).PosSemidef := PosSemidef.diagonal
    (fun j ↦ Complex.zero_le_real.mpr (mul_nonneg (Finset.sum_nonneg (fun i _ ↦ hw i)) (hw j)))
  refine ⟨hdual.isHermitian.sub (posSemidef_vecMulVec_self_star _).isHermitian, ?_⟩
  intro v
  rw [sub_mulVec, dotProduct_sub, dual_form, projector_form, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (wave_cauchy_schwarz w hw k v))

private theorem fourier_amplitude (w : Three → ℝ) (k : Three) :
    amplitude (fourierVector k) (wave w k) = (((Real.sqrt 3)⁻¹ * ∑ j, w j : ℝ) : ℂ) := by
  simp only [amplitude, dotProduct, fourierVector, wave, Pi.star_apply, star_mul',
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change star (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * star (phase j k) * ((w j : ℂ) * phase j k) = _
  rw [show star (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) from
    Complex.conj_ofReal _]
  linear_combination (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (w j : ℂ) * phase_self j k

theorem fourier_success (lam : Three → ℝ) (hp : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) :
    success (signalBlocks₃ lam hp hs) fourierEffect =
      (∑ j, Real.sqrt (lam j)) ^ 2 / 3 := by
  let w := fun j ↦ Real.sqrt (lam j)
  have score (M : Three → Matrix Three Three ℂ) :
      success (signalBlocks₃ lam hp hs) M =
        ∑ k : Three, (1/3 : ℝ) * (M k * projector (wave w k)).trace.re := by
    simp [success, signalBlocks₃, signalBlocks, prior, signalState, signal, w,
      Matrix.trace_smul, Complex.real_smul]
  rw [score]
  have hterm (k : Three) : (projector (fourierVector k) * projector (wave w k)).trace.re =
      (∑ j, w j)^2 / 3 := by
    rw [projector_overlap, fourier_amplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  change (∑ k : Three, (1/3 : ℝ) * (projector (fourierVector k) * projector (wave w k)).trace.re) =
    (∑ j, w j)^2 / 3
  simp_rw [hterm]
  simp [ZMod.card]

theorem cyclic_guessing_probability (lam : Three → ℝ) (hp : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) :
    guessingProbability (signalBlocks₃ lam hp hs) = (∑ j, Real.sqrt (lam j)) ^ 2 / 3 := by
  let w := fun j ↦ Real.sqrt (lam j)
  let s := ∑ j, w j
  let A := signalBlocks₃ lam hp hs
  obtain ⟨M, hM, hopt⟩ := exists_optimal (0 : Three) A
  apply le_antisymm _ ((fourier_success lam hp hs).symm.le.trans
    (success_le_guessing A _ fourier_povm))
  rw [← hopt]
  have upper : success A M ≤ s^2 / 3 := by
    have hbound (k : Three) : ((M k * projector (wave w k)).trace).re ≤
      ((M k * dual w).trace).re := by
      have h := MixedQubit.trace_pair_nonneg (hM.1 k)
        (dual_dominates w (fun i ↦ Real.sqrt_nonneg _) k)
      change 0 ≤ (M k * (dual w - projector (wave w k))).trace.re at h
      rwa [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at h
    have htotal : ∑ k, ((M k * dual w).trace).re = s^2 := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hM.2, Matrix.one_mul,
        dual, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum]
      ring
    simp only [A, success, signalBlocks₃, signalBlocks, prior, signalState, signal, Matrix.mul_smul,
      Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [← Finset.mul_sum]
    have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hbound k
    rw [htotal] at h
    linarith
  exact upper

end Papers.arxiv_2611_30220.Cyclic
