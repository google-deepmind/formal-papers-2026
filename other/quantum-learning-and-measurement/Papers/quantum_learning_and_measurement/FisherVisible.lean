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

public import Papers.quantum_learning_and_measurement.FisherAlign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Observable imaginary slope from a private overlap
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology


variable {e n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] [Fintype e]
variable {F G X D : Mat n} {U W : Matrix n k ℂ} {s d : ℝ} {V : Submodule ℝ (Mat n)}

omit [DecidableEq n] in
omit [DecidableEq k] in
theorem hs_im {A B : Matrix e k ℂ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (ha : (Aᴴ * A).trace.re ≤ s ^ 2) (hb : (Bᴴ * B).trace.re ≤ d ^ 2) :
    |(Aᴴ * B).trace.im| ≤ s*d := by
  classical
  have h := block_cauchy PosSemidef.one (join_gram A B)
  rw [Matrix.one_mul,rp_one_left,rp_one_left] at h
  have hh := h.trans (mul_le_mul ha hb
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self B).trace_nonneg).1 (sq_nonneg _))
  rw [← mul_pow] at hh
  exact (Complex.abs_im_le_norm _).trans (le_of_sq_le_sq hh (by positivity))

omit [DecidableEq k] in
theorem hs_dist {A B : Matrix e k ℂ}
    (ha : (Aᴴ * A).trace = 1) (hb : (Bᴴ * B).trace = 1) (he : (Aᴴ * B).trace.re = 1 - d ^ 2 / 2) :
    ((A-B)ᴴ*(A-B)).trace.re = d^2 := by
  have h : (Bᴴ*A).trace.re = (Aᴴ*B).trace.re := by
    rw [←conjTranspose_conjTranspose A, ←conjTranspose_mul, trace_conjTranspose,Complex.star_def,
      Complex.conj_re,conjTranspose_conjTranspose]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re,ha,hb,h,he]
  simp only [Complex.one_re]
  ring

/-- `tag` is given by `(Wᴴ * F * U).trace.im`. -/
def tag (U W : Matrix n k ℂ) (F : Mat n) : ℝ := (Wᴴ * F * U).trace.im

omit [DecidableEq k] [DecidableEq n] in
theorem tag_eq (A : Matrix e n ℂ) (U W : Matrix n k ℂ) :
    tag U W (Aᴴ*A) = ((A*W)ᴴ*(A*U)).trace.im := by
  simp only [tag,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq k] [DecidableEq n] in
theorem tangent_im (A B : Matrix e n ℂ) (U W : Matrix n k ℂ) :
    ((W*Uᴴ+U*Wᴴ)*(Aᴴ*B)).trace.im =
       ((A*W)ᴴ*(B*U)).trace.im - ((B*W)ᴴ*(A*U)).trace.im := by
  rw [Matrix.add_mul,trace_add,Complex.add_im,← history_pairing,← history_pairing]
  have h : ((A*U)ᴴ*(B*W)).trace.im = -((B*W)ᴴ*(A*U)).trace.im := by
    rw [← Complex.conj_im,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul (B*W)ᴴ (A*U),
      conjTranspose_conjTranspose]
  rw [h]
  ring

theorem visible_slope (hf : tester V F) (hg : tester V G)
    (hx : proc V X) (he : X = U * Uᴴ) (hdiff : D = W * Uᴴ + U * Wᴴ)
    (hs : 0 ≤ s) (hd : 0 ≤ d)
    (ha : ∀ Y, tester V Y → rp Y (W * Wᴴ) ≤ s ^ 2)
    (hclose : privateClose (Uᴴ * F * U) (Uᴴ * G * U) (d ^ 2)) :
    ∃ Z, cross V Z ∧ rp X Z = 1-d^2/2 ∧
        tag U W F - tag U W G ≤ (D*Z).trace.im + 2*s*d := by
  subst X D
  obtain ⟨A,B,hA,hB,hpair⟩ := match_pair hf.1 hg.1 hclose
  subst F G
  have hdist := hs_dist (arm_mass hf hx) (arm_mass hg hx) hpair
  have hdist' : ((B*U-A*U)ᴴ*(B*U-A*U)).trace.re = d^2 := by
    rwa [← neg_sub,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have hw (C : Matrix (CommonOut n k) n ℂ) (hc : tester V (Cᴴ*C)) :
      ((C*W)ᴴ*(C*W)).trace.re ≤ s^2 := by
    rw [history_pairing]
    exact (rp_comm _ _).le.trans (ha _ hc)
  have h1 := (abs_le.mp (hs_im hs hd (hw A hf) hdist.le)).2
  have h2 := (abs_le.mp (hs_im hs hd (hw B hg) hdist'.le)).1
  simp only [Matrix.mul_sub,trace_sub,Complex.sub_im] at h1 h2
  refine ⟨Aᴴ*B,⟨_,_,hf,hg,join_gram A B⟩,?_,?_⟩
  · rwa [rp,←history_pairing]
  rw [tag_eq,tag_eq,tangent_im]
  linarith only [h1,h2]

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
