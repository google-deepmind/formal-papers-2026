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

public import Papers.quantum_learning_and_measurement.WordArmsPair

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalization and feasibility of the measured phase

The signed mixture determines H, D and the common trace of D on every
deterministic input. The two unnormalized arms are comparable in the
positive order. Scaling their amplitudes separately gives a feasible
cross block with the exact common normalization.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms
open WordContour

variable {n : Type} [Fintype n] [DecidableEq n] {S : Submodule ℝ (Mat n)}
  {H D F G A B : Mat n} {l w p q : ℝ}

/-- Fields of `Signed` for normalization and feasibility of the measured phase: `total`, `plus`,
`minus`, `weight`, `trace`. -/
structure Signed (S : Submodule ℝ (Mat n)) (H D : Mat n) (w : ℝ) : Prop where
  /-- `Signed.total` has type `tester S H`. -/
  total : tester S H
  /-- `Signed.plus` has type `(H+D).PosSemidef`. -/
  plus : (H+D).PosSemidef
  /-- `Signed.minus` has type `(H-D).PosSemidef`. -/
  minus : (H-D).PosSemidef
  /-- `Signed.weight` has type `w^2 ≤ 1`. -/
  weight : w^2 ≤ 1
  /-- `Signed.trace` has type `∀ X, proc S X → (X*D).trace = (w : ℂ)`. -/
  trace : ∀ X, proc S X → (X*D).trace = (w : ℂ)

theorem signed_mix (hf : tester S F) (hg : tester S G)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p + q = 1) :
    Signed S (p • F + q • G) (p • F - q • G) (p-q) := by
  refine ⟨hf.mix hg hp hq he, ?_, ?_, ?_, ?_⟩
  · rw [show p • F + q • G + (p • F - q • G) = (2*p) • F by module]
    exact hf.1.smul (by positivity)
  · rw [show p • F + q • G - (p • F - q • G) = (2*q) • G by module]
    exact hg.1.smul (by positivity)
  · simpa only [one_pow] using (sq_le_sq' (by linarith : -(1 : ℝ) ≤ p-q) (by linarith))
  · intro X hx
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, trace_sub, trace_smul,
      trace_smul, hf.2 _ hx, hg.2 _ hx]
    simp

theorem Signed.hermitian (h : Signed S H D w) : D.IsHermitian := by
  have he := h.plus.isHermitian.eq
  rw [conjTranspose_add, h.total.1.isHermitian.eq] at he
  exact add_left_cancel he

theorem Signed.arm_psd (h : Signed S H D w) (hl : -1 < l) (hl' : l < 1) :
    (arm H D l).PosSemidef := by
  have he : arm H D l = ((1+l)/4) • (H+D) + ((1-l)/4) • (H-D) := by
    unfold arm
    module
  rw [he]
  exact (h.plus.smul (by linarith)).add (h.minus.smul (by linarith))

theorem Signed.comparable (h : Signed S H D w) (hl : 0 < l) :
    (arm H D l - ((1+l)⁻¹*(1-l)) • arm H D (-l)).PosSemidef := by
  have he : (1+l) • arm H D l - (1-l) • arm H D (-l) = l • (H+D) := by
    unfold arm
    module
  have hd := (h.plus.smul hl.le).smul (show 0 ≤ (1+l)⁻¹ by positivity)
  rwa [← he, smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, smul_smul] at hd

/-- `factor` is given by `Real.sqrt (2/(1+l*w))`. -/
def factor (l w : ℝ) := Real.sqrt (2/(1+l*w))

theorem factor_sq (h : 0 < 1 + l * w) : factor l w ^ 2 = 2/(1+l*w) :=
  Real.sq_sqrt (by positivity)

theorem factor_product (hl : 0 < l) (hl' : l < 1) (hw : w ^ 2 ≤ 1) :
    factor l w * factor (-l) w = 2 / overlap l w := by
  have hp := plus_pos hl hl' hw
  have hm : 0 < 1+(-l)*w := by
    rw [neg_mul, ← mul_neg]
    exact plus_pos hl hl' (by simpa only [neg_sq] using hw)
  have hu := overlap_pos hl hl' hw
  have h0 : 0 ≤ factor l w * factor (-l) w := by unfold factor; positivity
  apply (sq_eq_sq₀ h0 (by positivity)).mp
  rw [mul_pow, factor_sq hp, factor_sq hm, div_pow, overlap_sq hl hl' hw,
    show 1-l^2*w^2 = (1+l*w)*(1+(-l)*w) by ring, div_mul_div_comm, sq]

theorem Signed.tester_arm (h : Signed S H D w) (hl : 0 < 1 + l * w)
    (ha : Aᴴ * A = arm H D l) :
    tester S ((factor l w • A)ᴴ * (factor l w • A)) := by
  apply (tester_iff (posSemidef_conjTranspose_mul_self _)).mpr
  intro X hx
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, factor_sq hl, ha, arm, rp_smul, rp_smul, rp_add, rp_smul,
    h.total.rp_eq hx, rp, h.trace X hx, Complex.ofReal_re]
  field_simp

/-- `measured` is given by `(2/overlap l w) • (Aᴴ*B)`. -/
def measured (A B : Mat n) (l w : ℝ) := (2/overlap l w) • (Aᴴ*B)

theorem Signed.feasible (h : Signed S H D w) (hl : 0 < l) (hl' : l < 1)
    (ha : Aᴴ * A = arm H D l) (hb : Bᴴ * B = arm H D (-l)) :
    cross S (measured A B l w) := by
  have hp := plus_pos hl hl' h.weight
  have hm : 0 < 1+(-l)*w := by
    rw [neg_mul, ← mul_neg]
    exact plus_pos hl hl' (by simpa only [neg_sq] using h.weight)
  have he : measured A B l w = (factor l w • A)ᴴ * (factor (-l) w • B) := by
    rw [measured, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, factor_product hl hl' h.weight]
  rw [he]
  exact ⟨_, _, h.tester_arm hp ha, h.tester_arm hm hb, join_gram _ _⟩

variable {k : Type} [Fintype k] [DecidableEq k] {V : Matrix n k ℂ}

/-- Simultaneous factorization, private basis and feasible normalized cross block. -/
theorem Signed.realize (h : Signed S H D w) (hl : 0 < l) (hl' : l < 1) (V : Matrix n k ℂ) :
    ∃ (A B : Mat n) (U : unitaryGroup k ℂ),
      Aᴴ*A = arm H D l ∧ Bᴴ*B = arm H D (-l) ∧
      B*(V*U.val) = A*(V*U.val)*scale (fun i => gain l (mean (V*U.val) H D i)) ∧
      cross S (measured A B l w) := by
  have hp := h.arm_psd (by linarith : -1 < l) hl'
  have hm := h.arm_psd (by linarith : -1 < -l) (by linarith)
  obtain ⟨A,B,U,t,ha,hb,ht,he⟩ := proportional_factors hp hm
    (mul_pos (inv_pos.mpr (by positivity)) (sub_pos.mpr hl')) (h.comparable hl) V
  exact ⟨A,B,U,ha,hb,exact_scale h.plus h.minus hl hl' ha hb ht he,h.feasible hl hl' ha hb⟩

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
