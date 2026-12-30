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

public import Papers.quantum_learning_and_measurement.LearnBridgeBiasMean

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The ratio bias from two centered reports, with no independence assumption
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Wick.Inverse
variable {a b c z y E O U V : ℂ}
open ProductTest
variable {X : Type} [Fintype X] {L : Law X} {f g : X → ℂ}
    {u v : ℝ}

theorem Small.bias (h : Small a c) (hf : L.mix f = even a c) (hg : L.mix g = odd a c)
    (hv : L.avg (fun x => ‖g x - odd a c‖ ^ 2) ≤ v)
    (hu : L.avg (fun x => ‖f x - even a c‖ ^ 2) ≤ u) :
    ‖L.mix (fun x => estimate (f x) (g x)) - c‖ ≤
      512 * (v + √(v*u) + ‖odd a c‖ * u) := by
  let D := fun x => differential (even a c) (odd a c) (g x - odd a c) (f x - even a c)
  let W := fun x => estimate (f x) (g x) - c - D x
  have he : L.mix W = L.mix (fun x => estimate (f x) (g x)) - c := by
    unfold W D
    simp only [mix_sub,mix_const,mix_differential,hf,hg,sub_self]
    simp [differential]
  rw [← he]
  refine (L.mix_bound W).trans ((L.mono (fun x => h.remainder (f x) (g x))).trans ?_)
  rw [Law.left,Law.add,Law.add,Law.left]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv ?_)
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (by norm_num)
  exact Real.le_sqrt_of_sq_le ((avg_product L _ _).trans
    (mul_le_mul hv hu (L.nonneg fun _ => sq_nonneg _)
      ((L.nonneg fun _ => sq_nonneg _).trans hv)))

theorem linear_bias {C D p q m w : ℝ}
    (hc : 1 ≤ C) (hd : 1 ≤ D) (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 0 < m)
    (h₁ : p ≤ D * q) (h₂ : w * q ≤ D * p) :
    512*(C*p/m + √(C*p/m*(C*q/m)) + w*(C*q/m)) ≤
      (2048*C*D^2)*√(p*q)/m := by
  have hc' : 0 < C := by linarith
  have hd' : 0 < D := by linarith
  have he : √(C*p/m*(C*q/m)) = C*√(p*q)/m := by
    rw [show C*p/m*(C*q/m) = (C/m)^2*(p*q) by ring,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  have hp' : p ≤ D*√(p*q) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ p*q)]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hp,
      mul_le_mul_of_nonneg_right (show D ≤ D^2 by nlinarith) (mul_nonneg hp hq)]
  rw [he]
  have h₃ : w*q ≤ D^2*√(p*q) :=
    h₂.trans ((mul_le_mul_of_nonneg_left hp' hd'.le).trans_eq (by ring))
  have h₄ := mul_le_mul_of_nonneg_right (show D ≤ D^2 by nlinarith) (Real.sqrt_nonneg (p*q))
  have h₅ := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (p*q))
  field_simp
  nlinarith only [h₃,h₄,h₅,hp',Real.sqrt_nonneg (p*q)]


end Wick.Inverse
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
