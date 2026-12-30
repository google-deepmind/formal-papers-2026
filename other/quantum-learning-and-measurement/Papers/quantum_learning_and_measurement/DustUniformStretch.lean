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

public import Papers.quantum_learning_and_measurement.DustUniformTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two independent solutions for a tide constant on the interval
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

theorem eigen {z : ℂ} {f g : ℝ → ℝ} {c : ℝ}
    (hz : ∀ t ∈ Icc 0 p.T, pull (p.E t) z = c • z)
    (hf : ∀ t : ℝ, HasDerivAt f (g t) t) (hg : ∀ t : ℝ, HasDerivAt g (f t*c) t)
    (hx : f 0 = 1) (hv : g 0 = 0) :
    p.endpoint z = f p.T • z := by
  have h : Trajectory vacuum p.E p.T (fun t => f t • z) (fun t => g t • z) := by
    refine ⟨fun t _ => (hf t).smul_const z,fun t ht => ?_⟩
    have he : pull (p.E t) (f t • z) = f t • pull (p.E t) z := by
      simp only [pull,Complex.real_smul,map_mul,Complex.conj_ofReal]
      ring
    simp only [vacuum,zero_add,he,hz t ht,smul_smul]
    exact (hg t).smul_const z
  exact (p.agrees h (by simp [hx]) (by simp [hv]) p.last_time).symm

theorem growing {z : ℂ} {k : ℝ}
    (hz : ∀ t ∈ Icc 0 p.T, pull (p.E t) z = (k ^ 2) • z) :
    p.endpoint z = Real.cosh (k*p.T) • z := by
  refine p.eigen (f := fun t => Real.cosh (k*t)) (g := fun t => Real.sinh (k*t)*k)
    hz ?_ ?_ (by simp) (by simp)
  · intro t
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul k).cosh
  · intro t
    convert (((hasDerivAt_id' t).const_mul k).sinh.mul_const k) using 1
    ring

theorem shrinking {z : ℂ} {k : ℝ}
    (hz : ∀ t ∈ Icc 0 p.T, pull (p.E t) z = (-(k ^ 2)) • z) :
    p.endpoint z = Real.cos (k*p.T) • z := by
  refine p.eigen (f := fun t => Real.cos (k*t)) (g := fun t => -Real.sin (k*t)*k)
    hz ?_ ?_ (by simp) (by simp)
  · intro t
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul k).cos
  · intro t
    convert (((hasDerivAt_id' t).const_mul k).sin.neg.mul_const k) using 1
    ring

end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
