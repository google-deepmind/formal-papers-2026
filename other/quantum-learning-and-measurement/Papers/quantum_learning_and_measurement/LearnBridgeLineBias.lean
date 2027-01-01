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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeedMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The linear term has mean zero and the mean displacement is second order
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

theorem out_integrable (n : ℤ) (x : ℝ) :
    Integrable (fun g => D.out g n x 1) seeds :=
  Integrable.of_bound (D.out_measurable n x).aestronglyMeasurable 1
    (Eventually.of_forall fun g => (D.out_unit g n x zero_le_one).le)

theorem move_integrable (n : ℤ) (x : ℝ) :
    Integrable (fun g => D.displacement g n x 1) seeds :=
  (D.out_integrable n x).sub (integrable_const _)

theorem move_sq_integrable (n : ℤ) (x : ℝ) :
    Integrable (fun g => ‖D.displacement g n x 1‖^2) seeds := by
  refine Integrable.of_bound ((continuous_pow 2).comp_stronglyMeasurable (D.move_measurable n
      x).norm).aestronglyMeasurable
    (2^2) (Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),displacement]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  rw [D.out_unit g n x zero_le_one,D.unit,one_add_one_eq_two]

theorem centered_linear (n : ℤ) :
    Integrable (fun g => D.lin g n 1) seeds ∧ (∫ g, D.lin g n 1 ∂seeds) = 0 := by
  have h : Integrable (fun g => conj (phase g)) seeds := by
    refine phase_int.norm.mono' (Complex.continuous_conj.comp
      phase_cont).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    rw [Complex.norm_conj]
  have h₁ := (phase_int.div_const 2).smul_const (D.block n 1)
  have h₂ := (h.div_const 2).smul_const (D.block (-n) 1)
  simp_rw [fun g => D.lin_eq g (le_refl 1) n]
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,integral_smul_const,integral_smul_const,integral_div,integral_div,
    integral_conj,phase_zero]
  simp

theorem residual_integrable (n : ℤ) (x : ℝ) :
    Integrable (fun g => D.residual g n x) seeds :=
  (D.move_integrable n x).sub ((D.centered_linear n).1.smul x)

/-- `meanMove` is given by `∫ g, D.displacement g n x 1 ∂seeds`. -/
def meanMove (n : ℤ) (x : ℝ) := ∫ g, D.displacement g n x 1 ∂seeds
/-- `powerMove` is given by `∫ g, ‖D.displacement g n x 1‖^2 ∂seeds`. -/
def powerMove (n : ℤ) (x : ℝ) := ∫ g, ‖D.displacement g n x 1‖^2 ∂seeds

theorem power_pos (n : ℤ) (x : ℝ) : 0 ≤ D.powerMove n x :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem mean_residual (n : ℤ) (x : ℝ) :
    D.meanMove n x = ∫ g, D.residual g n x ∂seeds := by
  unfold meanMove residual
  rw [integral_sub (g := fun g => x • D.lin g n 1) (D.move_integrable n x)
    ((D.centered_linear n).1.smul x),integral_smul,(D.centered_linear n).2,smul_zero,sub_zero]

theorem total_bias [FiniteDimensional ℂ H] (hu : Located u) (hx : 0 ≤ x) :
    ∑ i, ‖D.meanMove (u i) x‖^2 ≤ (8/9)*x^4*G^4 := by
  let c := √(2/9*x^4*G^4)
  let f := fun i g => ‖D.residual g (u i) x‖
  have hf (i : I) : Integrable (f i) seeds := (D.residual_integrable (u i) x).norm
  have hc : c^2 = 2/9*x^4*G^4 := Real.sq_sqrt (by positivity)
  have he (g : Seed) : √(∑ i, (f i g)^2) ≤ c * ‖phase g‖^2 := by
    rw [Real.sqrt_le_iff,mul_pow,hc]
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _),
      (D.residual_bound g hu hx).trans_eq (by ring)⟩
  refine le_trans ?_ ((joint_integral hf (phase_two_int.const_mul c)
    (Eventually.of_forall he)).trans_eq ?_)
  · refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [D.mean_residual]
    exact norm_integral_le_integral_norm _
  rw [integral_const_mul,phase_two,mul_pow,hc]
  ring


end Setting
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
