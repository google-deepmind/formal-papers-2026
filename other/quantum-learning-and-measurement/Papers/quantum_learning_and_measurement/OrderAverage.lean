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

public import Papers.quantum_learning_and_measurement.OrderTransform

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetrization by positive operations on each effect separately
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `mirror` is given by `(1/2 : ℂ) • (F + reflect F)`. -/
def mirror (F : CM) := (1/2 : ℂ) • (F + reflect F)
/-- `jointAvg` is given by `orbit (mirror F)`. -/
def jointAvg (F : CM) := orbit (mirror F)
/-- `lastAvg` is given by `(1/2 : ℂ) • (mirror F + exchange (mirror F))`. -/
def lastAvg (F : CM) := (1/2 : ℂ) • (mirror F + exchange (mirror F))

variable {F : CM}

theorem mirror_psd (h : F.PosSemidef) : (mirror F).PosSemidef :=
  (h.add (h.transpose.submatrix flipBits)).smul (by
    rw [Complex.nonneg_iff]
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply])

theorem orbit_psd (h : F.PosSemidef) : (orbit F).PosSemidef :=
  ((h.add (h.submatrix turn)).add ((h.submatrix turn).submatrix turn)).smul (by
    rw [Complex.nonneg_iff]
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply])

theorem joint_psd (h : F.PosSemidef) : (jointAvg F).PosSemidef := orbit_psd (mirror_psd h)

theorem last_psd (h : F.PosSemidef) : (lastAvg F).PosSemidef :=
  ((mirror_psd h).add ((mirror_psd h).submatrix firstTwo)).smul (by
    rw [Complex.nonneg_iff]
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply])

theorem eval_mirror (F : CM) (x y z : ℂ) :
    eval3 (mirror F) x y z = eval3 F x y z := by
  have h := eval_flip F x y z
  unfold eval3 at *
  rw [mirror,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,h, smul_eq_mul]
  ring

theorem eval_joint (F : CM) (x y z : ℂ) :
    eval3 (jointAvg F) x y z =
    (eval3 F x y z + eval3 F y z x + eval3 F z x y)/3 := by
  have h (M N : CM) : eval3 (M+N) x y z = eval3 M x y z + eval3 N x y z := by
    rw [eval3,eval3,eval3,Matrix.add_mul,trace_add]
  have g (M : CM) : eval3 ((1/3 : ℂ) • M) x y z = (1/3)*eval3 M x y z := by
    rw [eval3,eval3,Matrix.smul_mul,trace_smul,smul_eq_mul]
  simp only [jointAvg, orbit, g,h,eval_turn,eval_mirror]
  ring

theorem eval_last (F : CM) (x y z : ℂ) :
    eval3 (lastAvg F) x y z = (eval3 F x y z + eval3 F y x z)/2 := by
  have h (M N : CM) : eval3 ((1/2:ℂ) • (M+N)) x y z =
      (1/2)*(eval3 M x y z + eval3 N x y z) := by
    rw [eval3,eval3,eval3,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,smul_eq_mul]
  rw [lastAvg,h,eval_swap,eval_mirror,eval_mirror]
  ring

theorem normal_joint (h : Normal F) : Normal (jointAvg F) := by
  rw [normal_iff] at h ⊢
  intro x y z hx hy hz
  rw [eval_joint,h _ _ _ hx hy hz,h _ _ _ hy hz hx,h _ _ _ hz hx hy]
  norm_num

theorem normal_last (h : Normal F) : Normal (lastAvg F) := by
  rw [normal_iff] at h ⊢
  intro x y z hx hy hz
  rw [eval_last,h _ _ _ hx hy hz,h _ _ _ hy hx hz]
  norm_num

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
