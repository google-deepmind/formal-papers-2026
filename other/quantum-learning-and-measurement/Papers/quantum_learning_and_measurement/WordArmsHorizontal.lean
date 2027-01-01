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

public import Papers.quantum_learning_and_measurement.WordArmsPhase
public import Papers.quantum_learning_and_measurement.FisherRecession
public import Papers.quantum_learning_and_measurement.FisherSpectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Horizontal reduction and square completion

The Sylvester equation for the horizontal gauge is a singular
symmetric-logarithmic-derivative equation on the private space.
After solving it, testing the joint threshold at h/r gives the dual
inequality for every Hermitian h with a common defect.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
  {S : Submodule ℝ (Mat n)} {H D : Mat n} {V W : Matrix n k ℂ} {h : Mat k}
  {w r s K : ℝ}

/-- `joint` is given by `r^2 * ampSq H W + 2*r*tag V W D`. -/
def joint (V W : Matrix n k ℂ) (r : ℝ) (H D : Mat n) :=
  r^2 * ampSq H W + 2*r*tag V W D

omit [DecidableEq k] [DecidableEq n] [Fintype k] in
private theorem adjoint_pair (hH : H.IsHermitian) (V W : Matrix n k ℂ) :
    (Wᴴ*H*V)ᴴ = Vᴴ*H*W := by
  rw [conjTranspose_mul, conjTranspose_mul, hH.eq, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq k] [DecidableEq n] in
/-- A horizontal representative exists even for a singular tester. -/
theorem horizontal_gauge (hp : H.PosSemidef) (V W : Matrix n k ℂ) :
    ∃ h : Mat k, h.IsHermitian ∧ ((twist V W h)ᴴ * H * V).IsHermitian := by
  classical
  obtain ⟨C,hC⟩ := CombFactor.constant_square hp
  obtain ⟨h,hh,he⟩ := half_sld (Vᴴ*C) ((-Complex.I) • (Wᴴ*C))
  have ha (X Y : Matrix n k ℂ) : Xᴴ*C*(Yᴴ*C)ᴴ = Xᴴ*H*Y := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← hC]
    simp only [Matrix.mul_assoc]
  rw [conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, ha, ha, ha] at he
  have hi := congrArg (fun Z : Mat k => Complex.I • Z) he
  simp only [smul_add, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    neg_one_smul] at hi
  refine ⟨h,hh,?_⟩
  rw [Matrix.IsHermitian, adjoint_pair hp.isHermitian]
  simp only [twist, conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    conjTranspose_mul, hh.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc] at hi ⊢
  rw [neg_smul]
  rw [show Vᴴ*(H*W) = Wᴴ*(H*V) -
    (Complex.I • (h*(Vᴴ*(H*V))) + Complex.I • (Vᴴ*(H*(V*h)))) by
      rw [eq_sub_iff_add_eq]
      rw [← hi]
      abel]
  abel

omit [DecidableEq k] [DecidableEq n] in
theorem horizontal_energy (hp : H.PosSemidef) (hh : (Wᴴ * H * V).IsHermitian)
    (hg : h.IsHermitian) :
    ampSq H (twist V W h) = ampSq H W + rp (privateState V H) (h*h) := by
  have he : Vᴴ*H*W = Wᴴ*H*V := (adjoint_pair hp.isHermitian V W).symm.trans hh.eq
  have he' : (Wᴴ*H*(V*h)).trace = ((V*h)ᴴ*H*W).trace := by
    rw [conjTranspose_mul, hg.eq, Matrix.mul_assoc h, Matrix.mul_assoc h,
      he, trace_mul_comm h, ← Matrix.mul_assoc (Wᴴ*H)]
  rw [← private_energy V H hg, ampSq_re, ampSq_re, ampSq_re]
  simp only [twist, conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_neg, neg_mul, Complex.I_mul_I, neg_neg, one_smul, trace_add, trace_smul, he',
    smul_eq_mul, Complex.add_re, Complex.neg_re]
  ring

omit [DecidableEq k] [DecidableEq n] [Fintype n] in
theorem twist_twice (V W : Matrix n k ℂ) (g h : Mat k) :
    twist V (twist V W g) h = twist V W (g+h) := by
  rw [twist, twist, twist, Matrix.mul_add, smul_add, add_assoc]

omit [DecidableEq k] [DecidableEq n] in
theorem horizontal_min (hp : H.PosSemidef) (hg : h.IsHermitian)
    (hh : ((twist V W h)ᴴ * H * V).IsHermitian) :
    ampSq H (twist V W h) ≤ ampSq H W := by
  have he := horizontal_energy hp hh hg.neg
  rw [twist_twice, add_neg_cancel, show twist V W 0 = W by simp [twist],
    ← private_energy V H hg.neg] at he
  exact le_trans (le_add_of_nonneg_right (ampSq_pos hp _)) he.ge

omit [DecidableEq k] [DecidableEq n] in
theorem square_completion (hp : H.PosSemidef) (hh : (Wᴴ * H * V).IsHermitian)
    (hr : 0 < r) (hg : h.IsHermitian) (D : Mat n) :
    joint V (twist V W (r⁻¹ • h)) r H D = joint V W r H D -
      (2*rp (privateState V D) h - rp (privateState V H) (h*h)) := by
  have ha := hg.smul (IsSelfAdjoint.all (r⁻¹))
  rw [joint, joint, horizontal_energy hp hh ha, twist_tag V W ha, Matrix.smul_mul,
    Matrix.mul_smul, rp_smul, rp_smul, rp_smul]
  field_simp
  ring

omit [DecidableEq k] [DecidableEq n] in
theorem defect_of_threshold (hp : H.PosSemidef) (hh : (Wᴴ * H * V).IsHermitian)
    (hr : 0 < r) (hk : ∀ h : Mat k, h.IsHermitian → K ≤ joint V (twist V W h) r H D) :
    ∃ d : ℝ, 0 ≤ d ∧ K = joint V W r H D - d^2 ∧ DualBound V H D d := by
  have h0 := hk 0 Matrix.isHermitian_zero
  rw [show twist V W 0 = W by simp [twist]] at h0
  let d := Real.sqrt (joint V W r H D - K)
  have he : d^2 = joint V W r H D - K := Real.sq_sqrt (sub_nonneg.mpr h0)
  refine ⟨d, Real.sqrt_nonneg _, by rw [he, sub_sub_cancel], ?_⟩
  intro h hg
  have ht := hk _ (hg.smul (IsSelfAdjoint.all (r⁻¹)))
  rw [square_completion hp hh hr hg D] at ht
  linarith only [he, ht]

omit [DecidableEq k] in
/-- A single signed witness for all gauges gives a single defect for all
alignment parameters. -/
theorem recover_threshold (hx : proc S (V * Vᴴ)) (h : Signed S H D w)
    (hr : 0 < r) (hs : 0 ≤ s) (hw : ampSq H W ≤ s ^ 2)
    (hk : ∀ h : Mat k, h.IsHermitian → K ≤ joint V (twist V W h) r H D) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ l, 0 < l → l < 1 →
      Recovered S (V*Vᴴ) (W*Vᴴ+V*Wᴴ) r s K d l := by
  classical
  obtain ⟨g,hg,hh⟩ := horizontal_gauge h.total.1 V W
  have ht (a : Mat k) (ha : a.IsHermitian) :
      K ≤ joint V (twist V (twist V W g) a) r H D := by
    rw [twist_twice]
    exact hk _ (hg.add ha)
  obtain ⟨d,hd,he,hb⟩ := defect_of_threshold h.total.1 hh hr ht
  refine ⟨d,hd,fun l hl hl' => ?_⟩
  have h' := recover hx h hh hr.le hs hd ((horizontal_min h.total.1 hg hh).trans hw)
    he hb hl hl'
  rwa [twist_tangent V W hg] at h'

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
