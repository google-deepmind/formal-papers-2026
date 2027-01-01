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

public import Papers.quantum_learning_and_measurement.LearnBridgeBernoulliFourth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Combining finitely many fourth moments under the same law
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k m : ℕ}

theorem add_four (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  rw [show (x+y)^4 = ((x+y)^2)^2 by ring]
  refine (pow_le_pow_left₀ (sq_nonneg _)
    (show (x+y)^2 ≤ 2*(x^2+y^2) by nlinarith [sq_nonneg (x-y)]) 2).trans ?_
  nlinarith [sq_nonneg (x^2-y^2)]

theorem sum_two (f : I → ℝ) :
    (∑ i, f i)^2 ≤ Fintype.card I * ∑ i, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1:ℝ)) f

theorem sum_four (f : I → ℝ) :
    (∑ i, f i)^4 ≤ (Fintype.card I : ℝ)^3 * ∑ i, f i ^ 4 := by
  rw [show (∑ i, f i)^4 = ((∑ i, f i)^2)^2 by ring]
  refine (pow_le_pow_left₀ (sq_nonneg _) (sum_two f) 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (sum_two (fun i => f i ^ 2))
    (sq_nonneg (Fintype.card I : ℝ))).trans_eq (by simp only [← pow_mul]; ring)

theorem average_four (L : Law X) {g : X → ℝ} {F : I → X → ℝ} {c : ℝ}
    (h : ∀ x, |g x| ≤ ∑ i, |F i x|)
    (hf : ∀ i, L.avg (fun x => |F i x| ^ 4) ≤ c) :
    L.avg (fun x => |g x|^4) ≤ (Fintype.card I : ℝ)^4 * c := by
  refine (L.mono fun x => (pow_le_pow_left₀ (abs_nonneg _) (h x) 4).trans
    (sum_four _)).trans ?_
  rw [Law.left,Law.sum_avg]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => hf i)
    (by positivity : 0 ≤ (Fintype.card I : ℝ)^3)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem norm_average_four (L : Law X) {g : X → ℂ} {F : I → X → ℂ} {c : ℝ}
    (h : ∀ x, ‖g x‖ ≤ ∑ i, ‖F i x‖)
    (hf : ∀ i, L.avg (fun x => ‖F i x‖ ^ 4) ≤ c) :
    L.avg (fun x => ‖g x‖^4) ≤ (Fintype.card I : ℝ)^4 * c := by
  refine (L.mono fun x => (pow_le_pow_left₀ (norm_nonneg _) (h x) 4).trans
    (sum_four _)).trans ?_
  rw [Law.left,Law.sum_avg]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => hf i)
    (by positivity : 0 ≤ (Fintype.card I : ℝ)^3)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring


end Samples
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
