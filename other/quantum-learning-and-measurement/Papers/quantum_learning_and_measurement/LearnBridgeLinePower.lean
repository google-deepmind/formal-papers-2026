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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineBias

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact one-trial power budget for an unknown line
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

namespace Setting
variable (D : Setting H G) (g : Seed)

variable [FiniteDimensional ℂ H] {A : ℝ}

theorem total_power (hu : Located u) (hx : 0 ≤ x) :
    ∑ i, D.powerMove (u i) x ≤ 2 * x^2 * G^2 + (32/9) * x^4 * G^4 := by
  unfold powerMove
  rw [← integral_finsetSum _ fun i _ => D.move_sq_integrable _ _]
  let f := fun g => (x^2*G^2) * ‖phase g‖^2
  let v := fun g => (4*x^4*G^4/9) * ‖phase g‖^4
  have hf : Integrable f seeds := phase_two_int.const_mul _
  have hv : Integrable v seeds := phase_four_int.const_mul _
  refine le_trans (b := ∫ g, f g + v g ∂seeds) ?_ ?_
  · refine integral_mono_of_nonneg (Eventually.of_forall (fun _ =>
      sum_nonneg fun _ _ => sq_nonneg _)) (hf.add hv) (Eventually.of_forall fun g => ?_)
    exact (D.energy g hu hx).trans_eq (by unfold f v; ring)
  rw [integral_add hf hv]
  unfold f v
  rw [integral_const_mul,integral_const_mul,phase_two,phase_four]
  exact le_of_eq (by ring)

theorem gaussian_bessel (hu : Located u) (ha : 0 ≤ a) :
    ∑ i, D.powerMove (u i) (√a) ≤ 2*a*G^2 + (32/9)*a^2*G^4 := by
  have h := D.total_power hu (Real.sqrt_nonneg a)
  rwa [show (√a)^4 = ((√a)^2)^2 by ring,Real.sq_sqrt ha] at h

theorem gaussian_bias (hu : Located u) (ha : 0 ≤ a) :
    ∑ i, ‖D.meanMove (u i) (√a)‖^2 ≤ (8/9)*a^2*G^4 := by
  have h := D.total_bias hu (Real.sqrt_nonneg a)
  rwa [show (√a)^4 = ((√a)^2)^2 by ring,Real.sq_sqrt ha] at h

omit [FiniteDimensional ℂ H] in
theorem scaled_slope (hu : Located u) (ha : 0 ≤ A) :
    ∑ i, D.slope g (u i) A ^2 ≤
      G^2 * ‖phase g‖^2 + (4*A^2*G^4)*‖phase g‖^4 + (A^4*G^6)*‖phase g‖^6 := by
  let R := ‖phase g‖ * G
  refine (D.slopes g hu ha).trans ?_
  have h₁ : (2*A + A^2*R)^2 ≤ 8*A^2 + 2*A^4*R^2 := by
    nlinarith only [sq_nonneg (2*A - A^2*R)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 4/9*R^4)
  change R^2 + 4/9*R^4*(2*A + A^2*R)^2 ≤ _
  refine (add_le_add (le_refl _) h₂).trans ?_
  unfold R
  nlinarith only [show 0 ≤ A^2*G^4*‖phase g‖^4 by positivity,
    show 0 ≤ A^4*G^6*‖phase g‖^6 by positivity]


end Setting
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
