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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineTrial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Changing an arbitrary effect probability under a weak line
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
open ProductTest
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {Ω : Type} [Fintype Ω] (D : Setting H G)

variable (A : Readout H F Ω)

variable [CompleteSpace F]

theorem effect_decomposition (n : ℤ) (a : ℝ) (y : Ω) :
    (records D A (n,a)).p y - (reference D A).p y =
      2 * (inner ℂ (A.test y D.input) (A.test y (D.meanMove n (√a)))).re +
      ∫ g, ‖A.test y (D.displacement g n (√a) 1)‖^2 ∂seeds := by
  let v := A.test y D.input
  let z := fun g => D.displacement g n (√a) 1
  let w := fun g => A.test y (z g)
  let L := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  have hz : Integrable z seeds := D.move_integrable _ _
  have hw : Integrable w seeds := (A.test y).integrable_comp hz
  have hi : Integrable (fun g => ‖w g‖^2) seeds := by
    refine (D.move_sq_integrable n (√a)).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hw.norm.aestronglyMeasurable)
        (Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.small y (z g)) _
  have he (g) : ‖A.test y (D.out g n (√a) 1)‖^2 =
      ‖v‖^2 + 2 * L (w g) + ‖w g‖^2 := by
    have e : A.test y (D.out g n (√a) 1) = v + w g := by
      unfold w z v Setting.displacement
      rw [map_sub,add_sub_cancel]
    rw [e,norm_add_sq (𝕜 := ℂ)]
    rfl
  rw [reference_prob]
  change (∫ g, ‖A.test y (D.out g n (√a) 1)‖^2 ∂seeds) - ‖v‖^2 =
    2 * L (A.test y (∫ g, z g ∂seeds)) + ∫ g, ‖w g‖^2 ∂seeds
  simp_rw [he]
  have hu := (L.integrable_comp hw).const_mul (2:ℝ)
  have hd : Integrable (fun g => ‖v‖^2 + 2 * L (w g)) seeds :=
    (integrable_const _).add hu
  rw [integral_add hd hi,integral_add (integrable_const _) hu,integral_const_mul,
    L.integral_comp_comm hw,← (A.test y).integral_comp_comm hz,integral_const,
    probReal_univ,one_smul]
  unfold w
  ring

theorem effect_gap (n : ℤ) (a : ℝ) (y : Ω) :
    |(records D A (n,a)).p y - (reference D A).p y| ≤
      2 * √((reference D A).p y) * ‖D.meanMove n (√a)‖ + D.powerMove n (√a) := by
  rw [effect_decomposition,reference_prob,Real.sqrt_sq (norm_nonneg _)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos zero_lt_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (A.small y _) (norm_nonneg _)))) zero_le_two
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (D.move_sq_integrable n (√a)) (Eventually.of_forall fun g =>
      pow_le_pow_left₀ (norm_nonneg _) (A.small y _) 2)


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
