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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjSmooth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pointwise and total projection bounds for the observed matrix features
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

open scoped Classical in
theorem project_norm (s : ℝ) (F : Index ℓ → Feature ι) (i : Index ℓ) :
    ‖project s F i‖ ≤ amplification s / size ℓ * ∑ a, ‖F a‖ := by
  rw [project,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (bound s i a) (norm_nonneg _)

open scoped Classical in
theorem project_total (s : ℝ) (F : Index ℓ → Feature ι) :
    ∑ i, ‖project s F i‖ ≤ (4 * amplification s) * ∑ a, ‖F a‖ := by
  refine (sum_le_sum fun i _ => project_norm s F i).trans ?_
  have ha := amp_nn s
  have hb := size_pos ℓ
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card ℓ) (by positivity)).trans_eq ?_
  field_simp

open scoped Classical in
/-- `field` is given by `target P a.val`. -/
def field (P : Spectrum ι M) (ℓ : ℕ) (a : Index ℓ) := target P a.val

open scoped Classical in
theorem trace (hp : Moment P s) (hs : 0 < s) (ℓ : ℕ) :
    ∑ a : Index ℓ, P.both a.val ≤ 32 * M / dyad ℓ (Bands.order s) :=
  (subsum _ _ P.both_nonneg).trans (hp.group hs ℓ)

open scoped Classical in
theorem field_norm (hp : Moment P s) (hs : 0 < s) (ℓ : ℕ) :
    ∑ a : Index ℓ, ‖field P ℓ a‖ ≤ 32 * M / dyad ℓ (Bands.order s) :=
  (sum_le_sum fun a _ => target_bound P a.val).trans (trace hp hs ℓ)

open scoped Classical in
/-- `height` is given by `if 1 < s then 1 / size ℓ ^ 2 else 0`. -/
def height (s : ℝ) (ℓ : ℕ) := if 1 < s then 1 / size ℓ ^ 2 else 0

open scoped Classical in
theorem height_nn (s : ℝ) (ℓ : ℕ) : 0 ≤ height s ℓ := by
  unfold height
  split <;> positivity

open scoped Classical in
/-- `smoothCost` is given by `Original.dimension ι * (amplification s * (32*M))`. -/
def smoothCost (ι : Type) [Fintype ι] (M s : ℝ) :=
  Original.dimension ι * (amplification s * (32*M))

open scoped Classical in
theorem projected_field (hp : Moment P s) (a : Index ℓ) :
    Original.size (project s (field P ℓ) a) ≤ smoothCost ι M s * height s ℓ := by
  have ha := amp_nn s
  have hb := size_pos ℓ
  have hd : 0 ≤ Original.dimension ι := Real.sqrt_nonneg _
  have hm := P.nonneg
  refine (Original.size_upper _).trans ?_
  by_cases h : Active s ℓ
  · have ht := field_norm hp (zero_lt_one.trans h.1) ℓ
    rw [Bands.order,min_eq_right h.1.le,dyad_one] at ht
    refine (mul_le_mul_of_nonneg_left ((project_norm s _ _).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))) hd).trans_eq ?_
    rw [smoothCost,height,ite_eq_left h.1]
    field_simp
  rw [project_zero h,norm_zero,mul_zero,smoothCost]
  have := height_nn s ℓ
  positivity


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
