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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Deterministic bounds on the direct sum over line frequencies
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

/-- `out` is given by `sol (D.drive g n) x t D.input`. -/
def out (n : ℤ) (x t : ℝ) := sol (D.drive g n) x t D.input

/-- `displacement` is given by `D.out g n x t - D.input`. -/
def displacement (n : ℤ) (x t : ℝ) := D.out g n x t - D.input

/-- `residual` is given by `D.displacement g n x 1 - x • D.lin g n 1`. -/
def residual (n : ℤ) (x : ℝ) := D.displacement g n x 1 - x • D.lin g n 1

/-- `exposure` is given by `∫ t in time, ‖D.lin g n t‖`. -/
def exposure (n : ℤ) := ∫ t in time, ‖D.lin g n t‖

theorem out_unit (n : ℤ) (x : ℝ) (ht : 0 ≤ t) : ‖D.out g n x t‖ = 1 :=
  ((D.driven g n).pulsed x).isometry ((D.skew g n).pulse x) ht D.input |>.trans D.unit

theorem out_zero (n : ℤ) (ht : 0 ≤ t) : D.out g n 0 t = D.input := by
  rw [out,(D.driven g n).sol_zero ht]
  rfl

theorem exposure_mass (hu : Located u) :
    ∑ i, D.exposure g (u i)^2 ≤ 2 * (‖phase g‖ * G)^2 / 9 :=
  joint_sqrt (f := fun i t => ‖D.lin g (u i) t‖)
    (fun i => term_continuous (D.driven g (u i)).lead_continuous.continuousOn _)
    (fun _ ht => D.linear_bessel g hu (Set.Ico_subset_Icc_self ht))

theorem lin_integral_le (n : ℤ) (ht : t ≤ 1) :
    ∫ s in Set.Ico 0 t, ‖D.lin g n s‖ ≤ D.exposure g n := by
  exact setIntegral_mono_set
    ((term_continuous (D.driven g n).lead_continuous.continuousOn _).integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self)
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ h => Set.Ico_subset_Ico_right ht h)

variable [FiniteDimensional ℂ H]

theorem residual_bound (hu : Located u) (hx : 0 ≤ x) :
    ∑ i, ‖D.residual g (u i) x‖^2 ≤ 2 * x^4 * (‖phase g‖ * G)^4/9 := by
  let R := ‖phase g‖ * G
  refine le_trans (b := ∑ i, (x^2 * R * D.exposure g (u i))^2)
    (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((D.driven g (u i)).remainder (D.skew g (u i)) hx zero_le_one D.input) 2)) ?_
  simp only [mul_pow,← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (D.exposure_mass g hu) (sq_nonneg (x^2 * R))
  rw [mul_pow (x^2) R] at hh
  exact hh.trans_eq (by unfold R; ring)

theorem energy (hu : Located u) (hx : 0 ≤ x) :
    ∑ i, ‖D.displacement g (u i) x 1‖^2 ≤
      x^2 * (‖phase g‖ * G)^2 + 4*x^4*(‖phase g‖ * G)^4/9 := by
  have h₁ (i : I) : ‖D.displacement g (u i) x 1‖ ≤
      x * ‖D.lin g (u i) 1‖ + ‖D.residual g (u i) x‖ := by
    refine (norm_le_norm_sub_add _ (x • D.lin g (u i) 1)).trans_eq ?_
    rw [add_comm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx]
    rfl
  refine (normSum_two (fun i => norm_nonneg _) h₁).trans ?_
  simp only [mul_pow,← mul_sum]
  have h₂ := mul_le_mul_of_nonneg_left
    (D.linear_bessel g hu (Set.right_mem_Icc.mpr zero_le_one)) (sq_nonneg x)
  rw [mul_one] at h₂
  have h₃ := D.residual_bound g hu hx
  simp only [mul_pow] at h₂ h₃
  linarith only [h₂,h₃]


end Setting
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
