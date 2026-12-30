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

public import Papers.quantum_learning_and_measurement.PaperAuditNineCosts
public import Papers.quantum_learning_and_measurement.WordSelectionWeighted

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The margin for a finite number of schedule choices
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordArms WordContour
    WordSelection WordFamily Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {ι Ω : Type} [Fintype Ω] {slots : Ω → Finset ι} {α r : ℝ}
  {k : ι → ℝ} {p : Ω → ℝ}

theorem bounded_products (ha : α ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (w : ℂ)
    (hk : ∀ i, 0 ≤ k i) (hc : ∀ a, α * ∑ i ∈ slots a, k i ≤ 1.706)
    (hp : ∀ a, 0 ≤ p a) (hn : ∑ a, p a = 1) :
    ∑ a, p a * ∏ i ∈ slots a, (1 + angular r ((↑(α*r) : ℂ)*w) * k i) ≤
      Real.exp (max (‖w‖^2) |w.im| * (1.706)) := by
  have ht := scaled_angle ha hr w
  have hu := (sq_nonneg ‖w‖).trans (le_max_left _ |w.im|)
  have hh (a : Ω) : ∑ i ∈ slots a, α * k i ≤ 1.706 := by
    rw [← Finset.mul_sum]
    exact hc a
  refine le_trans ?_ (weighted_products hu (fun i => mul_nonneg ha.1 (hk i)) hh hp hn)
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
      (mul_nonneg (angular_nonneg _ _) (hk i))) fun i _ => ?_) (hp a)
  rw [← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (hk i))


lemma scheduling_slack : Real.exp (1.706*(444/1075)) < 1 + (8.982/4)*(27/40)^2 := by
  refine lt_of_le_of_lt (Real.exp_bound' (n := 9) (by norm_num) (by norm_num) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem bounded_information {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : ℂ → E} {J M : ℝ} (hM : 0 < M) (ha : ∀ z, AnalyticAt ℂ A z)
    (h₀ : ‖A 0‖ ^ 2 = 1) (hj : J ≤ 4 * ‖deriv A 0‖ ^ 2)
    (hb : ∀ w : ℂ, ‖A ((↑(α*radius M) : ℂ)*w)‖^2 ≤
      Real.exp (max (‖w‖^2) |w.im| * 1.706)) :
    α^2*J ≤ 8.982*M^2 := by
  have hh := (contour_bound ha h₀ hj hb).trans_lt scheduling_slack
  unfold radius at hh
  field_simp at hh
  linarith only [hh]

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
