/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.CombFactorL2

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform positive lower bounds and perturbations

All matrix norms in this file are Hilbert--Schmidt norms. A Hermitian
perturbation of norm at most δ decreases any lower bound by at most δ.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

variable {I R : Type} [Fintype I] [Fintype R]

theorem frob_trace (W : Matrix R I ℂ) : trace (W * Wᴴ) = (↑(‖W‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact (Matrix.frobenius_norm_sq_eq_trace W).symm

theorem frob_hsSq (W : Matrix I I ℂ) : ‖W‖^2 = hsSq W := by
  apply Complex.ofReal_injective
  rw [← frob_trace, hsSq_trace]

theorem frob_quadratic (W : Matrix R I ℂ) (D : Matrix I I ℂ) :
    |(trace (W * D * Wᴴ)).re| ≤ ‖D‖ * ‖W‖^2 := by
  apply (Complex.abs_re_le_norm _).trans
  apply (Matrix.norm_trace_mul_le_frobenius_norm _ _).trans
  rw [Matrix.frobenius_norm_conjTranspose]
  apply (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul W D) (norm_nonneg W)).trans
  exact le_of_eq (by ring)

omit [Fintype I] in
theorem hermitian_smul {D : Matrix I I ℂ} (hd : D.IsHermitian) (δ : ℝ) :
    (δ • D).IsHermitian := hd.smul (by simp [IsSelfAdjoint])

variable [DecidableEq I] {δ c : ℝ} {D J K : Matrix I I ℂ}

theorem shifted_positive (hd : D.IsHermitian) (hn : ‖D‖ ≤ δ) :
    (D + δ • (1 : Matrix I I ℂ)).PosSemidef := by
  have hh := hd.add (hermitian_smul (Matrix.isHermitian_one : (1 : Matrix I I ℂ).IsHermitian) δ)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, fun v => ?_⟩
  let W := replicateRow Unit (star v)
  have hs : 0 ≤ trace (W * (D + δ • (1 : Matrix I I ℂ)) * Wᴴ) := by
    apply Complex.nonneg_iff.mpr
    constructor
    · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul,
        trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul,
        frob_trace, Complex.ofReal_re]
      have h := (frob_quadratic W D).trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
      linarith only [(abs_le.mp h).1]
    · have h := trace_conjTranspose (W * (D + δ • (1 : Matrix I I ℂ)) * Wᴴ)
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hh.eq, ← Matrix.mul_assoc, Complex.star_def] at h
      have h' := congrArg Complex.im h
      rw [Complex.conj_im] at h'
      linarith
  rw [Matrix.mul_assoc, trace, Fintype.sum_unique, diag_apply] at hs
  have he : Wᴴ = replicateCol Unit v := by
    rw [show W = replicateRow Unit (star v) from rfl, conjTranspose_replicateRow, star_star]
  rw [he] at hs
  exact hs

/-- The matrix exceeds a scalar multiple of the identity in Loewner order. -/
def Dominates (J : Matrix I I ℂ) (c : ℝ) : Prop :=
  (J - c • (1 : Matrix I I ℂ)).PosSemidef

omit [Fintype I] in
theorem Dominates.hermitian (h : Dominates J c) : J.IsHermitian := by
  have he := h.isHermitian.add (hermitian_smul
    (Matrix.isHermitian_one : (1 : Matrix I I ℂ).IsHermitian) c)
  rwa [sub_add_cancel] at he

omit [Fintype I] in
theorem Dominates.positive (h : Dominates J c) (hc : 0 < c) : J.PosDef := by
  have he := (Matrix.PosDef.one.smul hc).add_posSemidef h
  rwa [add_sub_cancel] at he

theorem Dominates.perturb (h : Dominates J c) (hd : D.IsHermitian) (hn : ‖D‖ ≤ δ) :
    Dominates (J + D) (c - δ) := by
  have hi := h.add (shifted_positive hd hn)
  unfold Dominates
  rw [sub_smul]
  convert hi using 1
  abel

omit [Fintype I] in
theorem Dominates.mix (h : Dominates J c) (h' : Dominates K c)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Dominates (J + a • (K - J)) c := by
  have hi := (h.smul (sub_nonneg.mpr ha')).add (h'.smul ha)
  unfold Dominates
  convert hi using 1
  simp only [smul_sub, sub_smul, one_smul]
  abel

theorem Dominates.quadratic (h : Dominates J c) (W : Matrix R I ℂ) :
    c * ‖W‖^2 ≤ (trace (W * J * Wᴴ)).re := by
  have hi := (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same W).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
    trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, frob_trace,
    Complex.ofReal_re] at hi
  exact sub_nonneg.mp hi

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
