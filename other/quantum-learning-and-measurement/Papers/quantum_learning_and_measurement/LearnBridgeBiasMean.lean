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

public import Papers.quantum_learning_and_measurement.LearnBridgeBiasGuard
public import Papers.quantum_learning_and_measurement.LearnBridgeFiniteLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Centering the linear differential under finite experimental laws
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

theorem avg_product (L : Law X) (f g : X → ℝ) :
    L.avg (fun x => f x * g x) ^ 2 ≤ L.avg (fun x => f x ^ 2) * L.avg (fun x => g x ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => √(L.p x) * f x)
    (fun x => √(L.p x) * g x)
  have he (x : X) : √(L.p x) * f x * (√(L.p x) * g x) = L.p x * (f x * g x) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (L.pos x)]
  simpa only [Law.avg,he,mul_pow,fun x => Real.sq_sqrt (L.pos x)] using h

theorem mix_const (L : Law X) (a : ℂ) : L.mix (fun _ => a) = a := by
  rw [Law.mix,← sum_smul,L.total,one_smul]

theorem mix_sub (L : Law X) (f g : X → ℂ) :
    L.mix (fun x => f x - g x) = L.mix f - L.mix g := by simp only [Law.mix,smul_sub,
        sum_sub_distrib]

theorem mix_add (L : Law X) (f g : X → ℂ) :
    L.mix (fun x => f x + g x) = L.mix f + L.mix g := by simp only [Law.mix,smul_add,
        sum_add_distrib]

theorem mix_left (L : Law X) (a : ℂ) (f : X → ℂ) :
    L.mix (fun x => a * f x) = a * L.mix f := by simp only [Law.mix,mul_sum,mul_smul_comm]

theorem mix_right (L : Law X) (a : ℂ) (f : X → ℂ) :
    L.mix (fun x => f x * a) = L.mix f * a := by simp only [Law.mix,sum_mul,smul_mul_assoc]

theorem mix_div (L : Law X) (a : ℂ) (f : X → ℂ) :
    L.mix (fun x => f x / a) = L.mix f / a := by simp only [div_eq_mul_inv,mix_right]

theorem mix_ofReal (L : Law X) (f : X → ℝ) :
    L.mix (fun x => (f x : ℂ)) = (L.avg f : ℂ) := by
  simp only [Law.mix,Law.avg,Complex.ofReal_sum,Complex.ofReal_mul,Complex.real_smul]

theorem mix_differential (L : Law X) (E O : ℂ) (f g : X → ℂ) :
    L.mix (fun x => differential E O (f x) (g x)) = differential E O (L.mix f) (L.mix g) := by
  simp only [differential,mix_left,mix_sub,mix_div]


end Wick.Inverse
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
