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

public import Papers.quantum_learning_and_measurement.DustWave
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact integration of every linearly weighted quadratic panel
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory

theorem cubic_area (a b c d : ℝ) :
    (∫ t : ℝ in 0..1, a*t^0+b*t^1+c*t^2+d*t^3) = a+b/2+c/3+d/4 := by
  have h (k : ℕ) (x : ℝ) : IntervalIntegrable (fun t => x*t^k) volume (0:ℝ) 1 :=
    (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (((h 0 a).add (h 1 b)).add (h 2 c)) (h 3 d),
      intervalIntegral.integral_add ((h 0 a).add (h 1 b)) (h 2 c),
      intervalIntegral.integral_add (h 0 a) (h 1 b)]
  simp only [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem basis_area (n : ℝ) :
    (∫ t in (0:ℝ)..1, (n-t)*((1-t)*(1-2*t))) = (2*n)/12 ∧
    (∫ t in (0:ℝ)..1, (n-t)*(4*t*(1-t))) = 4*(2*n-1)/12 ∧
    (∫ t in (0:ℝ)..1, (n-t)*(t*(2*t-1))) = (2*n-2)/12 := by
  have he (f : ℝ → ℝ) (a b c d : ℝ)
      (h : ∀ t, f t = a*t^0+b*t^1+c*t^2+d*t^3) :
      (∫ t in (0:ℝ)..1, f t) = a+b/2+c/3+d/4 := by
    rw [funext h]; exact cubic_area _ _ _ _
  refine ⟨?_,?_,?_⟩
  · refine (he _ n (-3*n-1) (2*n+3) (-2) (fun t => ?_)).trans ?_ <;> ring
  · refine (he _ 0 (4*n) (-4*n-4) 4 (fun t => ?_)).trans ?_ <;> ring
  · refine (he _ 0 (-n) (2*n+1) (-2) (fun t => ?_)).trans ?_ <;> ring

theorem weighted_panel (n : ℝ) (p : Panel) :
    (∫ t in (0:ℝ)..1, (n-t) • arc p t) =
      ((2*n)/12) • pair p.a + (4*(2*n-1)/12) • pair p.b + ((2*n-2)/12) • pair p.c := by
  have h1 : Continuous (fun t : ℝ => ((n-t)*((1-t)*(1-2*t))) • pair p.a) := by fun_prop
  have h2 : Continuous (fun t : ℝ => ((n-t)*(4*t*(1-t))) • pair p.b) := by fun_prop
  have h3 : Continuous (fun t : ℝ => ((n-t)*(t*(2*t-1))) • pair p.c) := by fun_prop
  simp only [arc,smul_add,smul_smul]
  rw [intervalIntegral.integral_add ((h1.intervalIntegrable _ _).add (h2.intervalIntegrable _ _))
    (h3.intervalIntegrable _ _),intervalIntegral.integral_add (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_smul_const,(basis_area n).1,(basis_area n).2.1,
    (basis_area n).2.2]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
