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

public import Papers.quantum_learning_and_measurement.LearnBridgeLinePower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Weighted mean-square bounds for a separate pair of powers at every line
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

/-- `growth` is given by `2*G^2 + 32*A^2*G^4 + 48*A^4*G^6`. -/
def growth (A G : ℝ) := 2*G^2 + 32*A^2*G^4 + 48*A^4*G^6

/-- `budget` is given by `G^2 * ‖phase g‖^2 + (4*A^2*G^4)*‖phase g‖^4 + (A^4*G^6)*‖phase g‖^6`. -/
def budget (A G : ℝ) (g : Seed) :=
  G^2 * ‖phase g‖^2 + (4*A^2*G^4)*‖phase g‖^4 + (A^4*G^6)*‖phase g‖^6

theorem budget_int (A G : ℝ) : Integrable (budget A G) seeds :=
  ((phase_two_int.const_mul _).add (phase_four_int.const_mul _)).add (phase_six_int.const_mul _)

theorem budget_mean (A G : ℝ) : (∫ g, budget A G g ∂seeds) = growth A G := by
  unfold budget growth
  rw [integral_add (f := fun g => G^2 * ‖phase g‖^2 + (4*A^2*G^4)*‖phase g‖^4)
      ((phase_two_int.const_mul _).add (phase_four_int.const_mul _)) (phase_six_int.const_mul _),
    integral_add (phase_two_int.const_mul _) (phase_four_int.const_mul _)]
  simp_rw [integral_const_mul,phase_two,phase_four,phase_six]
  ring

theorem amplitudes (ha : 0 ≤ a) (hb : a ≤ b) :
    a * (√b - √a)^2 ≤ (b-a)^2 / 4 := by
  have h := Real.sqrt_le_sqrt hb
  have hx := Real.sqrt_nonneg a
  have he : b-a = (√b - √a)*(√b + √a) := by
    nlinarith [Real.sq_sqrt ha,Real.sq_sqrt (ha.trans hb)]
  rw [he,mul_pow,mul_comm ((√b-√a)^2),mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt ha]) (sq_nonneg _)

namespace Setting
variable (D : Setting H G)
variable {A : ℝ} [FiniteDimensional ℂ H]

/-- `discrepancy` is given by `∫ g, ‖D.out g n (√b) 1 - D.out g n (√a) 1‖^2 ∂seeds`. -/
def discrepancy (n : ℤ) (a b : ℝ) := ∫ g, ‖D.out g n (√b) 1 - D.out g n (√a) 1‖^2 ∂seeds

omit [FiniteDimensional ℂ H] in
theorem gap_int (n : ℤ) (x y : ℝ) :
    Integrable (fun g => ‖D.out g n y 1 - D.out g n x 1‖^2) seeds := by
  refine Integrable.of_bound ((continuous_pow 2).comp_stronglyMeasurable
    ((D.out_measurable n y).sub (D.out_measurable n x)).norm).aestronglyMeasurable (2^2)
      (Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  rw [D.out_unit g n y zero_le_one,D.out_unit g n x zero_le_one,one_add_one_eq_two]

theorem weighted (hu : Located u) (a b : I → ℝ) (δ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hm : ∀ i, b i ≤ M) (hd : ∀ i, b i - a i ≤ δ) :
    ∑ i, a i * D.discrepancy (u i) (a i) (b i) ≤ δ^2/4 * growth (√M) G := by
  unfold discrepancy
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (D.gap_int _ _ _).const_mul _),
    ← budget_mean,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun _ =>
    sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)))
    ((budget_int _ _).const_mul _) (Eventually.of_forall fun g => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (D.scaled_slope g hu (Real.sqrt_nonneg M)) (by positivity : 0 ≤ δ^2/4))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (D.difference g (u i) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hb i))
      (Real.sqrt_le_sqrt (hm i))) _) (ha i)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((amplitudes (ha i) (hb i)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (hb i)) (hd i) 2)
      (by norm_num))) (sq_nonneg _)


end Setting
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
