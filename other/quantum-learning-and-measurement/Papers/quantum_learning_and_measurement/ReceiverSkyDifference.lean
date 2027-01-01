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

public import Papers.quantum_learning_and_measurement.ReceiverSkyRotation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scaling the difference of two solar tides to another solar tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `phasePoint` is given by `⟨Real.cos (2*p),Real.sin (2*p)⟩`. -/
def phasePoint (p : ℝ) : ℂ := ⟨Real.cos (2*p),Real.sin (2*p)⟩
/-- `gap` is given by `phasePoint p - phasePoint q`. -/
def gap (p q : ℝ) := phasePoint p - phasePoint q

lemma phase_unit (p : ℝ) : ‖phasePoint p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow]
  change Real.cos (2*p)*Real.cos (2*p) + Real.sin (2*p)*Real.sin (2*p) = 1
  rw [← sq,← sq,Real.cos_sq_add_sin_sq]

lemma gap_small (p q : ℝ) : ‖gap p q‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [phase_unit,phase_unit]
  norm_num

lemma cartesian (z : ℂ) : z.re = ‖z‖*Real.cos z.arg ∧ z.im = ‖z‖*Real.sin z.arg := by
  have h := (Complex.norm_mul_exp_arg_mul_I z).symm
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at h
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add] at a b
  exact ⟨a,b⟩

lemma relative_components (p q : ℝ) :
    Real.cos (2*p) - Real.cos (2*q) = ‖gap p q‖*Real.cos (gap p q).arg ∧
    Real.sin (2*p) - Real.sin (2*q) = ‖gap p q‖*Real.sin (gap p q).arg :=
  cartesian (gap p q)

/-- `gapPhase` is given by `(gap p q).arg/2`. -/
def gapPhase (p q : ℝ) := (gap p q).arg/2

theorem gap_harmonic (p q a c : ℝ) :
    Orbit.harmonic c (p+a) - Orbit.harmonic c (q+a) =
      ‖gap p q‖ • Orbit.harmonic c (gapPhase p q+a) := by
  obtain ⟨hc,hs⟩ := relative_components p q
  have hg : 2*gapPhase p q = (gap p q).arg := by unfold gapPhase; ring
  apply Complex.ext <;>
    simp only [Complex.sub_re,Complex.sub_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
      Orbit.harmonic,Complex.ofReal_re,Complex.ofReal_im,mul_add,hg,Real.cos_add,Real.sin_add,
      zero_mul,sub_zero,add_zero]
  · linear_combination (1+c^2)*Real.cos (2*a)*hc - (1+c^2)*Real.sin (2*a)*hs
  linear_combination 2*c*Real.cos (2*a)*hs + 2*c*Real.sin (2*a)*hc

theorem gap_wave (e p q t : ℝ) :
    (solar e p).incident t - (solar e q).incident t =
      ‖gap p q‖ • (solar e (gapPhase p q)).incident t := by
  rw [Orbit.retarded,Orbit.retarded,Orbit.retarded]
  let a := rate*(e+t-flight)
  change (amplitude:ℂ)*Orbit.harmonic aspect (p+a)-(amplitude:ℂ)*Orbit.harmonic aspect (q+a) =
    ‖gap p q‖ • ((amplitude:ℂ)*Orbit.harmonic aspect (gapPhase p q+a))
  rw [← mul_sub,gap_harmonic,mul_smul_comm]

theorem gap_positive {e p q : ℝ} (h : record (middle e p) ≠ record (middle e q)) :
    0 < ‖gap p q‖ := by
  by_contra! hn
  have hd := gap_wave e p q 0
  rw [le_antisymm hn (norm_nonneg _),zero_smul] at hd
  exact h (wave_equal (sub_eq_zero.mp hd))

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
