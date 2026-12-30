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

public import Papers.quantum_learning_and_measurement.CombFactorTaylor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform disk approximation controls scores on the infinite line

After the double zero is restored, the pointwise envelope is dominated
by a constant multiple of the integrable squared Cayley chord.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open Metric MeasureTheory Polynomial Real
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I]

theorem chord_le_four (hk : 0 < κ) (x : ℝ) : chord κ x ≤ 4 := by
  rw [chord_eq hk]
  apply mul_le_of_le_one_right (by norm_num)
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

/-- `majorantFactor` is given by `(Fintype.card I : ℝ)^3 * (2 + Fintype.card I * (4 * C)) * C`. -/
def majorantFactor (I : Type) [Fintype I] (C : ℝ) : ℝ :=
  (Fintype.card I : ℝ)^3 * (2 + Fintype.card I * (4 * C)) * C

theorem envelope_pullback (hk : 0 < κ) (M : ℂ → Matrix I I ℂ) {C : ℝ}
    (hc : ∀ z ∈ disk, ‖M z‖ ≤ C) (x : ℝ) :
    envelope (pullback κ M x) ≤ majorantFactor I C * chord κ x := by
  let d := (Fintype.card I : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let u := ‖pullback κ M x‖
  have hu : 0 ≤ u := norm_nonneg _
  have he : u ≤ C * chord κ x := by
    unfold u
    rw [pullback, norm_smul, norm_pow, mul_comm C, chord]
    exact mul_le_mul_of_nonneg_left (hc _ (cayley_disk hk x)) (sq_nonneg _)
  have hn := (norm_nonneg _).trans (hc _ one_disk)
  have hb : u ≤ 4 * C := he.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (chord_le_four hk x) hn)
  calc
    _ = d^3 * (2 + d * u) * u := by unfold envelope u d; ring
    _ ≤ d^3 * (2 + d * (4*C)) * (C * chord κ x) := by gcongr
    _ = _ := by unfold majorantFactor d; ring

theorem dualPoint_continuous (F J : Matrix I I ℂ) : Continuous (dualPoint F J) :=
  (continuous_const.matrix_mul (((continuous_id.matrix_mul continuous_const).add
    (continuous_const.matrix_mul continuous_id.matrix_conjTranspose)).sub
      ((continuous_id.matrix_mul continuous_const).matrix_mul
        continuous_id.matrix_conjTranspose))).matrix_trace.re

variable {M : ℂ → Matrix I I ℂ} {J : ℂ → Matrix I I ℂ} {D : ℕ → ℂ → Matrix I I ℂ}

theorem disk_approximation_scores (hk : 0 < κ) (F : Matrix I I ℂ)
    (hj : ContinuousOn J boundary) (hm : AnalyticMatrix M)
    (hd : ∀ n, RationalMatrix (D n)) (ht : TendstoUniformlyOn D M atTop disk) :
    Tendsto (fun n => score κ F J (pullback κ (D n))) atTop
      (𝓝 (score κ F J (pullback κ M))) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hm.continuousOn
  obtain ⟨A,hA⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hj
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 1 (mem_boundary.mpr (by simp)))
  let bound := fun x => majorantFactor I (B+1) * chord κ x * ‖F‖ * A
  have hb : Integrable bound := (((chord_integrable hk).const_mul _).mul_const _).mul_const _
  unfold score
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence bound _ _ hb
  · filter_upwards with x
    have hp := (ht.tendsto_at (cayley_disk hk x)).const_smul ((cayley κ x-1)^2)
    exact (dualPoint_continuous _ _).continuousAt.tendsto.comp hp
  · exact Eventually.of_forall (fun n =>
      (dualPoint_integrable hk ((hd n).admissible hk) F hj).aestronglyMeasurable)
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one] with n hn
    have hc : ∀ z ∈ disk, ‖D n z‖ ≤ B+1 := fun z hz => by
      rw [add_comm]
      exact (norm_le_norm_sub_add (D n z) (M z)).trans
        (add_le_add (by simpa only [dist_eq_norm'] using (hn z hz).le) (hB z hz))
    filter_upwards with x
    apply (dualPoint_bound _ _ _).trans
    exact (mul_le_mul_of_nonneg_left (hA _ (mem_boundary.mpr (cayley_norm hk x)))
      (mul_nonneg (envelope_nonneg _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (envelope_pullback hk _ hc x) (norm_nonneg _)) ha)

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
