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

public import Papers.quantum_learning_and_measurement.ResetBridgeShares

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit archive advantage for the six orders of the same inventory
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


lemma firstX_val : firstX.val = pulse.ks 23 := k_value (by decide)

theorem rho_val :
    rho.val = (high.t.x.val - pulse.ks 23*Tree.product pulse [4,5]*markerK.val) /
      (high.t.x.val-low.t.x.val) := by
  have h : 0 < (high.t.x-low.t.x).val := by
    rw [Q.sub_val]
    exact sub_pos.mpr mixing.2.1
  rw [rho,Q.mul_val,Q.inv_val h,Q.sub_val,Q.sub_val,Q.mul_val,beforeMarker,Q.mul_val,
    firstX_val,factor_val (by simp)]
  ring

lemma sizes : 0 ≤ large.val ∧ large.val + small.val = 1 := by
  rw [large,Q.sub_val,Q.one]
  norm_num [small,Q.val]

/-- `leftBranch` is given by `Gram.common sizes.1 (le_refl _)`. -/
def leftBranch := Gram.common sizes.1 (le_refl _)
/-- `rightBranch` is given by `Gram.common live_estimates.1 live_estimates.2.1`. -/
def rightBranch := Gram.common live_estimates.1 live_estimates.2.1

lemma parent_split : parent.opening.Split leftBranch rightBranch := by
  refine ⟨sizes.2.symm,sizes.2.symm,?_⟩
  change (Three.window pulse).opening.c = large.val + leftOver.val
  rw [Three.opening,leftOver,Q.sub_val,k_value (by decide),Angle.ks_one]
  ring

lemma continued_link : (rightBranch.calls pulse 4).c ≤ live.val := by
  obtain ⟨_,_,hw,hv,he,_⟩ := live_estimates
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (Nat.cast_nonneg 4) pulse.nonneg) ((pulse_short (by decide : 4 ≤ 86)).le.trans
      (show Real.pi/2 ≤ Real.pi by linarith [Real.pi_pos]))
  have hg : root.val ≤ Real.sqrt (small.val*small.val-leftOver.val^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [hw])
  rw [Gram.calls_formula _ _ _ (pulse_short (by decide : 4 ≤ 86)).le]
  exact max_le hv ((sub_le_sub_left (mul_le_mul_of_nonneg_right hg hs) _).trans he)

lemma schur_equal {x p : ℝ} (hg : G.Represents 1 0 x) (ha : H.a = p) (hb : H.b = p) :
    (G.schur H).Represents p 0 (x*H.c) := by
  refine ⟨?_,?_,?_⟩
  · simp only [Gram.mass,Gram.schur,ha,hb,← add_mul]
    exact congrArg (fun u => u*p) hg.1 |>.trans (one_mul _)
  · simp only [Gram.bias,Gram.schur,ha,hb,← sub_mul]
    exact congrArg (fun u => u*p) hg.2.1 |>.trans (zero_mul _)
  · rw [← hg.2.2,Gram.link,Gram.link,Gram.schur,mul_assoc]

theorem second_score (h : G.Represents 1 0 firstX.val) :
    total.val ≤ second.value true false G := by
  have hs := schur_equal (H := leftBranch) (p := large.val) h rfl rfl
  have ht := schur_equal (H := rightBranch.calls pulse 4) (p := small.val) h
    (Gram.calls_left _ _ _) (Gram.calls_right _ _ _)
  have hx : 0 ≤ firstX.val := h.2.2 ▸ G.link_nonneg
  have hl := stop_score _ hs.2.1 (by
    rw [hs.1,hs.2.2,mul_comm firstX.val]
    exact le_rfl)
  have hr := go_score ht.1 ht.2.1
    (ht.2.2.trans_le (mul_le_mul_of_nonneg_left continued_link hx))
  rw [hs.1] at hl
  rw [total,Q.add_val,Q.mul_val,Q.mul_val]
  exact (add_le_add hl hr).trans (parent.lower onStop onGo true G parent_split)

theorem archive : 8729029378/10000000000 < exam.value true false Tree.prior := by
  have hg := prior_coordinates.fresh pulse 23
  rw [mul_one,← firstX_val] at hg
  exact total_floor.trans_le ((second_score hg).trans
    (Tree.delay_carry pulse 23 second false Tree.prior))

theorem separation : 34/10000000 <
    exam.value true false Tree.prior - exam.value false false Tree.prior := by
  linarith only [archive,classical]

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
