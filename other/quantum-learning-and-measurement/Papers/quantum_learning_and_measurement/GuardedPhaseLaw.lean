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

public import Papers.quantum_learning_and_measurement.GuardedPhaseProtected

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ordinary derivatives of the observable laws

Along the channel curve the lower coherence multiplier is exactly
v exp(i d t). The matrix tangent and the protected response are the
ordinary derivatives at t = 0 with every tester held fixed.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

/-- `phaseAt` is given by `scaled (correlation (((Real.cos (d*t)*v : ℝ) : ℂ) + Complex.I*(Real.sin
(d*t)*v : ℝ)))`. -/
def phaseAt (v d t : ℝ) :=
  scaled (correlation (((Real.cos (d*t)*v : ℝ) : ℂ) + Complex.I*(Real.sin (d*t)*v : ℝ)))

theorem phaseAt_exp (v d t : ℝ) :
    phaseAt v d t =
      scaled (correlation ((v : ℂ)*Complex.exp (((d*t : ℝ) : ℂ)*Complex.I))) := by
  rw [phaseAt,Complex.exp_ofReal_mul_I]
  congr 2
  push_cast
  ring

theorem phaseAt_valid {v : ℝ} (hv : Valid v) (d t : ℝ) :
    proc channelSpace (phaseAt v d t) := by
  rw [phaseAt_exp]
  apply disk_proc
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_of_nonneg hv.1.le,mul_one]
  exact hv.2.le

theorem phaseAt_zero (v d : ℝ) : phaseAt v d 0 = channel v := by
  simp [phaseAt,channel]

theorem phaseAt_derivative (v d : ℝ) :
    HasDerivAt (phaseAt v d) (d • phaseDerivative v) 0 := by
  have ht := (hasDerivAt_id' (0 : ℝ)).const_mul d
  have hc : HasDerivAt (fun t => Real.cos (d*t)) 0 0 := by simpa using ht.cos
  have hs : HasDerivAt (fun t => Real.sin (d*t)) d 0 := by simpa using ht.sin
  have he : phaseAt v d = fun t => (1-Real.cos (d*t)) • channel 0 +
      Real.cos (d*t) • channel v + (Real.sin (d*t)*v) • phaseDerivative 1 :=
    funext fun t => disk_affine v (Real.cos (d*t)) (Real.sin (d*t)*v)
  have hd := (((hc.const_sub 1).smul_const (channel 0)).fun_add
    (hc.smul_const (channel v))).fun_add ((hs.mul_const v).smul_const (phaseDerivative 1))
  rw [he]
  have hD : phaseDerivative v = v • phaseDerivative 1 := by
    rw [phaseDerivative,← direction_scale v,scaled_smul]
    rfl
  simpa only [neg_zero,zero_smul,zero_add,hD,smul_smul] using hd

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v d : ι → ℝ}

/-- `trajectory` is given by `phaseAt (v i) (d i) t`. -/
def trajectory (v d : ι → ℝ) (t : ℝ) (i : ι) := phaseAt (v i) (d i) t

omit [Fintype ι] [DecidableEq ι] in
theorem trajectory_zero (v d : ι → ℝ) : trajectory v d 0 = nominal v :=
  funext fun i => phaseAt_zero (v i) (d i)

theorem joint_law (hv : ∀ i, Valid (v i)) (d : ι → ℝ) :
    sSup {j | ∃ (m : ℕ) (E : Fin m → Mat (ι → Wire)), (∀ y, (E y).PosSemidef) ∧
      Stream.normalized (phaseSpaces ι) (∑ y, E y) ∧
        j = Stream.lawInformation E (trajectory v d) 0} = unrestricted v d := by
  have h := Stream.law_jAll (phaseSpaces ι) (f := trajectory v d) (D := velocities v d) (t := 0)
    (fun i => (phaseAt_valid (hv i) _ _).1) (fun i => phaseAt_derivative _ _)
  rw [trajectory_zero] at h
  exact h

/-- `finalLaw` is given by `rp F (state (∏ i, (trajectory v d t i * Z i).trace))`. -/
def finalLaw (v d : ι → ℝ) (Z : ι → Mat Wire) (F : Mat Q) (t : ℝ) :=
  rp F (state (∏ i, (trajectory v d t i * Z i).trace))

variable {Z : ι → Mat Wire} {F : Mat Q}

omit [DecidableEq ι] in
theorem finalLaw_zero (v d : ι → ℝ) (Z : ι → Mat Wire) (F : Mat Q) :
    finalLaw v d Z F 0 = rp F (state (coherence v Z)) := by
  rw [finalLaw,trajectory_zero]
  rfl

theorem finalLaw_derivative (v d : ι → ℝ) (Z : ι → Mat Wire) (h : F.IsHermitian) :
    HasDerivAt (finalLaw v d Z F) (rp F (differential (slope v d Z))) 0 := by
  have ht := Stream.tensor_derivative (f := trajectory v d) (D := velocities v d) (t := 0)
    (fun i => phaseAt_derivative _ _)
  rw [trajectory_zero] at ht
  let R := (F 0 1) • Stream.tensor Z
  have hh := (hasDerivAt_rp ht R).const_add (offset F)
  have hr (A : Mat (ι → Wire)) : rp R A = (F 0 1 * (A * Stream.tensor Z).trace).re := by
    rw [rp_comm,rp,show R = _ from rfl,Matrix.mul_smul,trace_smul,smul_eq_mul]
  have he : finalLaw v d Z F = fun t => offset F + rp R (Stream.tensor (trajectory v d t)) := by
    funext t
    rw [finalLaw,state_affine h,hr,Stream.tensor_pair]
  rw [he,state_velocity h,slope_trace,← hr]
  exact hh

theorem protected_law {Ω : Type} [Fintype Ω] {E : Ω → Mat Q}
    (hv : ∀ i, Valid (v i)) (hZ : ∀ i, cross channelSpace (Z i))
    (hE : ∀ y, (E y).PosSemidef) (d : ι → ℝ) :
    (∑ y, if 0 < finalLaw v d Z (E y) 0 then
      deriv (finalLaw v d Z (E y)) 0 ^ 2 / finalLaw v d Z (E y) 0 else 0) =
      protectedInfo v d Z E := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(finalLaw_derivative v d Z (hE y).isHermitian).deriv,finalLaw_zero]
  have hp := rp_nonneg (hE y) (state_psd (coherence_le hv hZ))
  rcases hp.eq_or_lt with hz|hp
  · rw [← hz,ite_eq_right (lt_irrefl _),div_zero]
  · rw [ite_eq_left hp]

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
