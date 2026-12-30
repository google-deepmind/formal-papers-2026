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

public import Papers.quantum_learning_and_measurement.GuardedPhaseQubit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounds for a local coherence multiplier

The multiplier of a feasible pair of arms is affine on the disk of
qubit dephasing channels. The disk as a whole and the two extremal
labels through the operating point give complementary bounds on every
quadrature. No inverse of a qubit state is required.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

/-- `diskAmp` is given by `!![1,0; z,↑(√(1-‖z‖^2))]`. -/
def diskAmp (z : ℂ) : Mat Q := !![1,0; z,↑(√(1-‖z‖^2))]

variable {z w : ℂ} {v : ℝ} {Z : Mat Wire}

theorem disk_gram (hz : ‖z‖ ≤ 1) : diskAmp z * (diskAmp z)ᴴ = correlation z := by
  have hq := Real.sq_sqrt (show 0 ≤ 1-‖z‖^2 by nlinarith only [hz,norm_nonneg z])
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [diskAmp,correlation,Matrix.mul_apply,Fin.sum_univ_two] <;>
    linarith only [hq,hn]

theorem disk_proc (hz : ‖z‖ ≤ 1) : proc channelSpace (scaled (correlation z)) := by
  apply scaled_proc (scaled_pos (disk_gram hz))
  intro i
  fin_cases i <;> rfl

/-- `multiplier` is given by `(channel v * Z).trace`. -/
def multiplier (v : ℝ) (Z : Mat Wire) := (channel v * Z).trace

/-- `unitSlope` is given by `(phaseDerivative 1 * Z).trace`. -/
def unitSlope (Z : Mat Wire) := (phaseDerivative 1 * Z).trace

theorem multiplier_le (hv : Valid v) (hZ : cross channelSpace Z) :
    ‖multiplier v Z‖ ≤ 1 := hZ.disk (channel_proc hv)

theorem derivative_eq (v d : ℝ) (Z : Mat Wire) :
    ((d • phaseDerivative v)*Z).trace = ((d*v : ℝ) : ℂ) * unitSlope Z := by
  rw [phaseDerivative,← direction_scale v,scaled_smul,smul_smul,Matrix.smul_mul,
    trace_smul,Complex.real_smul]
  rfl

theorem disk_affine (v t s : ℝ) :
    scaled (correlation ((t*v : ℝ) + Complex.I*s)) =
      (1-t) • channel 0 + t • channel v + s • phaseDerivative 1 := by
  unfold channel phaseDerivative
  rw [← scaled_smul,← scaled_smul,← scaled_smul,← scaled_add,← scaled_add]
  congr 1
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [correlation,direction]

theorem disk_image (hZ : cross channelSpace Z) (v t s : ℝ) (h : (t * v) ^ 2 + s ^ 2 ≤ 1) :
    ‖((1-t : ℝ) : ℂ) * multiplier 0 Z + (t : ℂ) * multiplier v Z + (s : ℂ) * unitSlope Z‖ ≤ 1 := by
  have hu : ‖((t*v : ℝ) : ℂ) + Complex.I*s‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa [sq] using h
  have hh := hZ.disk (disk_proc hu)
  rw [disk_affine,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    trace_add,trace_add,trace_smul,trace_smul,trace_smul,
    Complex.real_smul,Complex.real_smul,Complex.real_smul] at hh
  exact hh

theorem circle_image (hv : Valid v) (hZ : cross channelSpace Z)
    {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) :
    ‖(t : ℂ) * multiplier v Z + (s : ℂ) * unitSlope Z‖ ≤ 1 := by
  have htv : (t*v)^2 + s^2 ≤ 1 := by
    rw [mul_pow]
    nlinarith only [h,mul_le_mul_of_nonneg_left
      (show v^2 ≤ 1 by nlinarith only [hv.1,hv.2]) (sq_nonneg t)]
  let f := fun a b : ℝ =>
    ((1-a : ℝ) : ℂ) * multiplier 0 Z + (a : ℂ) * multiplier v Z + (b : ℂ) * unitSlope Z
  have h1 : ‖f t s‖ ≤ 1 := disk_image hZ v t s htv
  have h2 : ‖f (-t) (-s)‖ ≤ 1 := disk_image hZ v (-t) (-s) (by simpa using htv)
  have hp : 0 ≤ (1+t)/2 := by nlinarith only [h,sq_nonneg s]
  have hm : 0 ≤ (1-t)/2 := by nlinarith only [h,sq_nonneg s]
  have he : (t : ℂ) * multiplier v Z + (s : ℂ) * unitSlope Z =
      (((1+t)/2 : ℝ) : ℂ) * f t s - (((1-t)/2 : ℝ) : ℂ) * f (-t) (-s) := by
    unfold f
    push_cast
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg hp,Complex.norm_of_nonneg hm]
  linarith only [mul_le_mul_of_nonneg_left h1 hp,mul_le_mul_of_nonneg_left h2 hm]

theorem real_dual {a b : ℝ} (h : ∀ t s : ℝ, t^2+s^2 = 1 → t*a+s*b ≤ 1) :
    a^2+b^2 ≤ 1 := by
  let L := a^2+b^2
  by_cases hp : 0 < L
  · have hq := Real.sqrt_pos.mpr hp
    have he : (a/√L)^2 + (b/√L)^2 = 1 := by
      rw [div_pow,div_pow,← add_div,Real.sq_sqrt hp.le]
      exact div_self hp.ne'
    have hh := h _ _ he
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← sq,← sq,div_le_iff₀ hq,one_mul] at hh
    exact le_of_mul_le_mul_left (by
      rw [mul_one,← sq]
      exact (pow_le_pow_left₀ hp.le hh 2).trans_eq (Real.sq_sqrt hp.le)) hp
  exact (le_of_not_gt hp).trans zero_le_one

/-- For a unit quadrature the square of the phase slope, before
multiplication by the visibility, is bounded by the binary variance. -/
theorem local_circle (hv : Valid v) (hZ : cross channelSpace Z) (hw : ‖w‖ = 1) :
    (w * multiplier v Z).re^2 + (w * unitSlope Z).re^2 ≤ 1 := by
  apply real_dual
  intro t s h
  have hh := (Complex.re_le_norm (w * ((t : ℂ)*multiplier v Z + (s : ℂ)*unitSlope Z)))
  rw [norm_mul,hw,one_mul] at hh
  have he : w * ((t : ℂ)*multiplier v Z + (s : ℂ)*unitSlope Z) =
      (t : ℂ)*(w * multiplier v Z) + (s : ℂ)*(w * unitSlope Z) := by ring
  rw [he,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hh
  exact hh.trans (circle_image hv hZ h)

theorem disk_labels (hv : Valid v) (hZ : cross channelSpace Z) (hw : ‖w‖ = 1) :
    ‖w * multiplier v Z + (↑(√(1-v^2)) : ℂ)*(w * unitSlope Z)‖ ≤ 1 ∧
    ‖w * multiplier v Z - (↑(√(1-v^2)) : ℂ)*(w * unitSlope Z)‖ ≤ 1 := by
  have hq := Real.sq_sqrt (show 0 ≤ 1-v^2 by nlinarith only [hv.1,hv.2])
  have ha (q : ℝ) (h : q^2 = 1-v^2) :
      ‖w * multiplier v Z + (q : ℂ)*(w * unitSlope Z)‖ ≤ 1 := by
    rw [mul_left_comm (q : ℂ), ← mul_add, norm_mul, hw, one_mul]
    simpa using disk_image hZ v 1 q (by rw [one_mul,h]; linarith)
  have hneg := ha (-√(1-v^2)) (by rw [neg_sq,hq])
  rw [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] at hneg
  exact ⟨ha _ hq,hneg⟩

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
