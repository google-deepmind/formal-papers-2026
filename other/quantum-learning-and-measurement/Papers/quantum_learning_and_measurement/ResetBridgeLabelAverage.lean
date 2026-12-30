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

public import Papers.quantum_learning_and_measurement.ResetBridgeLabelCondition

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Averaging the shifted one-slot inequality over the other draws
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Labels

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {Ω : Type v} [Fintype Ω] {Λ : Type w} [Fintype Λ] {M : ℕ}

variable {H : Ω → Mat (Fin (M + 1) → n)} (s : Source Λ V)


omit [Fintype n] in
theorem Source.weight_nonneg (y : Fin M → Λ) : 0 ≤ recordWeight s.p y :=
  Finset.prod_nonneg fun i _ => (s.positive (y i)).le

omit [Fintype n] in
theorem Source.probability (i : Fin (M + 1)) (A : Mat n)
    (g : Mat (Fin (M + 1) → n) →ₗ[ℝ] ℝ) :
    (∑ y : Fin M → Λ,
      recordWeight s.p y * g (splice i A (independent M s.Z y))) =
      g (slot i s.X A) := by
  rw [← splice_slot,← s.product]
  simp only [splice_sum,splice_smul_right,map_sum,map_smul,smul_eq_mul]

omit [Fintype n] in
theorem Source.response (i : Fin (M + 1))
    (g : Mat (Fin (M + 1) → n) →ₗ[ℝ] ℝ) :
    (∑ y : Fin M → Λ,
      recordWeight s.p y * recordScore s.score y * g (splice i s.X (independent M s.Z y))) =
      g (tangent (M+1) s.X s.D) - g (slot i s.X s.D) := by
  rw [← map_sub,← splice_derivative,← s.product_tangent]
  simp only [splice_sum,splice_smul_right,map_sum,map_smul,smul_eq_mul]

theorem Source.pointwise (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized V (∑ y, H y)) (i : Fin (M + 1))
    (a b : ℝ) (h : Ω → ℝ) (y : Fin M → Λ) :
    2*a * (recordWeight s.p y * report H h (splice i s.D (independent M s.Z y))) +
    2*b * (recordWeight s.p y * recordScore s.score y *
      report H h (splice i s.X (independent M s.Z y))) ≤
    a^2*s.J * recordWeight s.p y +
    recordWeight s.p y * report H (fun j => h j ^ 2) (splice i s.X (independent M s.Z y)) +
    b^2 * (recordWeight s.p y * recordScore s.score y ^ 2) := by
  have he := mul_le_mul_of_nonneg_left
    (s.given hh ht i a (b * recordScore s.score y) h y) (s.weight_nonneg y)
  linarith only [he]

theorem Source.averaged (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized V (∑ y, H y)) (i : Fin (M + 1))
    (a b : ℝ) (h : Ω → ℝ) :
    2*a * report H h (slot i s.X s.D) +
    2*b * (report H h (tangent (M+1) s.X s.D) - report H h (slot i s.X s.D)) ≤
    a^2*s.J + report H (fun j => h j ^ 2) (copies (M+1) s.X) + b^2 * (M * s.K) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun y _ => s.pointwise hh ht i a b h y
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,s.probability,s.response,
    (s.moments M).1,(s.moments M).2,mul_one,slot_self] at he
  exact he

end QuantumLearning.Reset.Labels

end

end Papers.quantum_learning_and_measurement
