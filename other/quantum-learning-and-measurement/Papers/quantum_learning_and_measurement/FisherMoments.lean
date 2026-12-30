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

public import Papers.quantum_learning_and_measurement.FisherOneBase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Score moments of product records

The scalar identity also keeps the cross term for a derivative changing
the total mass. A zero-probability outcome causes no division issue when
its derivative is zero.
-/

open Matrix

noncomputable section
namespace Phase.Metrology

variable {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]

/-- `recordWeight` is given by `∏ i, p (y i)`. -/
def recordWeight (p : Ω → ℝ) {M : ℕ} (y : Fin M → Ω) : ℝ := ∏ i, p (y i)
/-- `recordScore` is given by `∑ i, s (y i)`. -/
def recordScore (s : Ω → ℝ) {M : ℕ} (y : Fin M → Ω) : ℝ := ∑ i, s (y i)

private lemma moment_zero (p : Ω → ℝ) (P : Λ → ℝ) :
    (∑ a, ∑ y, p a * P y) = (∑ a, p a) * ∑ y, P y := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

private lemma moment_one (p s : Ω → ℝ) (P S : Λ → ℝ) :
    (∑ a, ∑ y, p a * P y * (s a + S y)) =
      (∑ a, p a * s a) * (∑ y, P y) + (∑ a, p a) * ∑ y, P y * S y := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma moment_two (p s : Ω → ℝ) (P S : Λ → ℝ) :
    (∑ a, ∑ y, p a * P y * (s a + S y) ^ 2) =
      (∑ a, p a * s a ^ 2) * (∑ y, P y) +
      2 * (∑ a, p a * s a) * (∑ y, P y * S y) +
      (∑ a, p a) * ∑ y, P y * S y ^ 2 := by
  rw [Finset.mul_sum _ (fun i => p i * s i) 2]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [Fintype Ω] in
private lemma recordWeight_cons (p : Ω → ℝ) {M : ℕ} (a : Ω) (y : Fin M → Ω) :
    recordWeight p (Fin.cons (α := fun _ => Ω) a y) = p a * recordWeight p y := by
  rw [recordWeight, Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ,recordWeight]

omit [Fintype Ω] in
private lemma recordScore_cons (s : Ω → ℝ) {M : ℕ} (a : Ω) (y : Fin M → Ω) :
    recordScore s (Fin.cons (α := fun _ => Ω) a y) = s a + recordScore s y := by
  rw [recordScore, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ,recordScore]

theorem product_moments (p s : Ω → ℝ) (hp : ∑ a, p a = 1) (M : ℕ) :
    (∑ y : Fin M → Ω, recordWeight p y) = 1 ∧
    (∑ y : Fin M → Ω, recordWeight p y * recordScore s y) =
      M * (∑ a, p a * s a) ∧
    (∑ y : Fin M → Ω, recordWeight p y * recordScore s y ^ 2) =
      M * (∑ a, p a * s a ^ 2) + (M : ℝ) * (M - 1 : ℝ) * (∑ a, p a * s a) ^ 2 := by
  induction M with
  | zero => simp [recordWeight,recordScore]
  | succ M ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih
    let e := Fin.consEquiv (n := M) (fun _ => Ω)
    refine ⟨?_,?_,?_⟩
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [e, Fin.consEquiv_apply, recordWeight_cons]
      rw [moment_zero, hp, h₀, mul_one]
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [e, Fin.consEquiv_apply, recordWeight_cons, recordScore_cons]
      rw [moment_one, hp, h₀, h₁, Nat.cast_add, Nat.cast_one]
      ring
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [e, Fin.consEquiv_apply, recordWeight_cons, recordScore_cons]
      rw [moment_two, hp, h₀, h₁, h₂, Nat.cast_add, Nat.cast_one]
      ring

lemma score_term (p s : ℝ) : (p*s) ^ 2 / p = p*s ^ 2 := by
  by_cases h : p = 0
  · simp [h]
  · field_simp

/-- For any record with derivative equal to weight times score, the
information is the weighted squared score. -/
theorem record_information (p s : Ω → ℝ) (hp : ∑ a, p a = 1) (M : ℕ) :
    (∑ y : Fin M → Ω, (recordWeight p y * recordScore s y) ^ 2 / recordWeight p y) =
      M * (∑ a, p a * s a ^ 2) + (M : ℝ) * (M - 1 : ℝ) * (∑ a, p a * s a) ^ 2 := by
  simp only [score_term]
  exact (product_moments p s hp M).2.2


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
