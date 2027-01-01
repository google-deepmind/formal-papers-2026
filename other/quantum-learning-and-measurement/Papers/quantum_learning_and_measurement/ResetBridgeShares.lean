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

public import Papers.quantum_learning_and_measurement.ResetBridgeBlend

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The archive weights and scores on the two sides of the second block
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


/-- `firstX` is given by `(spin 23).cos`. -/
def firstX := (spin 23).cos
/-- `beforeMarker` is given by `firstX*factor [4,5]`. -/
def beforeMarker := firstX*factor [4,5]
/-- `rho` is given by `(high.t.x-beforeMarker*markerK)*(high.t.x-low.t.x).invPos`. -/
def rho := (high.t.x-beforeMarker*markerK)*(high.t.x-low.t.x).invPos
/-- `mixed` is given by `rho*low.score+(1-rho)*high.score`. -/
def mixed := rho*low.score+(1-rho)*high.score
/-- `small` has type `Q` in the archive weights and scores on the two sides of the second block.
-/
def small : Q := ⟨1,4,by decide⟩
/-- `large` is given by `1-small`. -/
def large := 1-small
/-- `leftOver` is given by `(spin 1).cos-large`. -/
def leftOver := (spin 1).cos-large
/-- `root` is given by `fine 4801766592990125`. -/
def root := fine 4801766592990125
/-- `live` is given by `fine 249585044854403213`. -/
def live := fine 249585044854403213
/-- `total` is given by `large*mixed+small*middle.score`. -/
def total := large*mixed+small*middle.score

lemma mixing :
    0 < low.t.x.val ∧ low.t.x.val < high.t.x.val ∧ high.t.x.val < markerK.val ∧
    0 < rho.val ∧ rho.val < 1 := by
  have h : ((0:Q).lt low.t.x && low.t.x.lt high.t.x && high.t.x.lt markerK &&
      (0:Q).lt rho && rho.lt 1) = true := by decide +kernel
  rwa [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Q.lt_iff,Q.lt_iff,Q.lt_iff,Q.lt_iff,Q.lt_iff,Q.zero,Q.one,and_assoc,and_assoc,
    and_assoc] at h

lemma mean_target :
    beforeMarker.val*markerK.val = rho.val*low.t.x.val+(1-rho.val)*high.t.x.val := by
  have h : (beforeMarker*markerK).eq (rho*low.t.x+(1-rho)*high.t.x) = true := by
    decide +kernel
  simpa only [Q.eq_iff,Q.mul_val,Q.add_val,Q.sub_val,Q.one] using h

theorem choice_score : Achieves (marker pulse rowL.tree rowH.tree) beforeMarker.val mixed.val := by
  obtain ⟨hl,hh,hk,hr,hr'⟩ := mixing
  rw [mixed,Q.add_val,Q.mul_val,Q.mul_val,Q.sub_val,Q.one]
  exact marker_mix low_score high_score ⟨hr.le,hr'.le⟩ ⟨hl.le,(hh.trans hk).le⟩
    ⟨(hl.trans hh).le,hk.le⟩ markerK_val ((hl.trans hh).trans hk) mean_target.le

theorem stop_score : Achieves onStop firstX.val mixed.val := by
  intro G hd hx
  refine choice_score.series [4,5] hd ?_
  rw [beforeMarker,Q.mul_val,factor_val (by simp)]
  linarith only [mul_le_mul_of_nonneg_left hx (Tree.product_range pulse [4,5]).1]

lemma live_estimates : 0 ≤ leftOver.val ∧ leftOver.val ≤ small.val ∧
    root.val^2 + leftOver.val^2 ≤ small.val^2 ∧ 0 ≤ live.val ∧
    leftOver.val*Real.cos ((4:ℕ)*pulse.θ) - root.val*Real.sin ((4:ℕ)*pulse.θ) ≤ live.val ∧
    goFactor.val*(firstX.val*live.val) ≤ small.val*middle.t.x.val := by
  have h : ((0:Q).le leftOver && leftOver.le small && (root.sq+leftOver.sq).le small.sq &&
      (0:Q).le live && (leftOver*(spin 4).cos-root*(spin 4).sin).le live &&
      (goFactor*(firstX*live)).le (small*middle.t.x)) = true := by decide +kernel
  simpa only [Bool.and_eq_true,Q.le_iff,Q.zero,Q.add_val,Q.sq_val,Q.mul_val,Q.sub_val,
    (spin_values 4).1,(spin_values 4).2,and_assoc] using h

theorem go_score (hm : G.mass = small.val) (hd : G.bias = 0)
    (hx : G.link ≤ firstX.val * live.val) :
    small.val*middle.score.val ≤ onGo.value true false G := by
  rw [← hm]
  refine middle_score.series [1,4,1,2] hd ?_
  refine (mul_le_mul_of_nonneg_left hx (Tree.product_range pulse [1,4,1,2]).1).trans ?_
  have h := live_estimates.2.2.2.2.2
  rwa [goFactor,factor_val (by simp),← hm] at h

lemma total_floor : 8729029378/10000000000 < total.val := by
  have h : (⟨8729029378,10000000000,by decide⟩ : Q).lt total = true := by decide +kernel
  rw [Q.lt_iff] at h
  convert h using 1
  norm_num [Q.val]

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
