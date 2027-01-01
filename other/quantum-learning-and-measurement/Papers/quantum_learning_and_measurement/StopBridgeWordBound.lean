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

public import Papers.quantum_learning_and_measurement.StopBridgeWordMean

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

namespace Short

variable {S : Type} [Fintype S]

variable {C : Y → S → ℂ} {E : X → Y → S → ℕ}

/-- `meanSquare` is given by `circleAverage (fun z => ‖f z‖^2) 0 1`. -/
def meanSquare (f : ℂ → ℂ) := circleAverage (fun z => ‖f z‖^2) 0 1

theorem mean_pair (hf : Length n f) :
    circleAverage (fun z => ‖f z‖^2 + ‖f (conj z)‖^2) 0 1 = 2 * meanSquare f := by
  rw [circleAverage_fun_add hf.energy hf.reflect,hf.invariant,two_mul]
  rfl

theorem mean_quotient {U : Y → S → ℕ}
    (ha : ∑ y, ‖∑ i, C y i‖ ^ 2 = 1)
    (hu : ∀ z, ‖z‖ = 1 → ∑ y, ‖response (C y) (U y) z‖ ^ 2 = 1)
    (he : ∀ y s, U y s ≤ n) :
    ∑ y, meanSquare (quotient (C y) (U y)) = ∑ y, moment (C y) (U y) := by
  have hl (y : Y) := length (C y) (U y) (he y)
  have hh := pair_average ha hu
  rw [circleAverage_fun_sum (fun y _ => (hl y).energy.fun_add (hl y).reflect)] at hh
  simp only [fun y => mean_pair (hl y),← Finset.mul_sum] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh

theorem moment_sum (c : S → ℂ) (e : X → S → ℕ) (he : ∀ s, ∑ x, e x s = n) :
    ∑ x, moment c (e x) = ‖∑ i, c i‖^2 * n := by
  unfold moment
  rw [sum_comm]
  simp only [← Finset.mul_sum,← Nat.cast_sum,he,← Finset.sum_mul,
    ← Complex.re_sum,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

omit [Fintype Y] [Fintype S] in
theorem row_le (E : X → Y → S → ℕ) (he : ∀ y s, ∑ x, E x y s = n)
    (x : X) (y : Y) (s : S) : E x y s ≤ n := by
  rw [← he y s]
  exact single_le_sum (f:=fun i => E i y s) (fun _ _ => Nat.zero_le _) (mem_univ x)

theorem integrated
    (ha : ∑ y, ‖∑ i, C y i‖ ^ 2 = 1)
    (hu : ∀ x z, ‖z‖ = 1 → ∑ y, ‖response (C y) (E x y) z‖ ^ 2 = 1)
    (he : ∀ y s, ∑ x, E x y s = n) :
    ∑ x, ∑ y, meanSquare (quotient (C y) (E x y)) = n := by
  simp only [fun x => mean_quotient ha (hu x) (row_le E he x)]
  rw [sum_comm]
  have h (y : Y) := moment_sum (C y) (fun x => E x y) (he y)
  simp only [h,← Finset.sum_mul,ha,one_mul]

theorem pointwise
    (ha : ∑ y, ‖∑ i, C y i‖ ^ 2 = 1)
    (hu : ∀ x z, ‖z‖ = 1 → ∑ y, ‖response (C y) (E x y) z‖ ^ 2 = 1)
    (he : ∀ y s, ∑ x, E x y s = n) (hz : ‖z‖ = 1) :
    ∑ x, ∑ y, ‖quotient (C y) (E x y) z‖^2 ≤ (n:ℝ)^2 := by
  have hh := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
    (length (C y) (E x y) (row_le E he x y)).bound hz
  simp only [← Finset.mul_sum] at hh
  rw [sq]
  exact hh.trans_eq (congrArg (fun r : ℝ => n*r) (integrated ha hu he))

theorem distance
    (ha : ∑ y, ‖∑ i, C y i‖ ^ 2 = 1)
    (hu : ∀ x z, ‖z‖ = 1 → ∑ y, ‖response (C y) (E x y) z‖ ^ 2 = 1)
    (he : ∀ y s, ∑ x, E x y s = n) (hz : ‖z‖ = 1) :
    ∑ x, ∑ y, ‖response (C y) (E x y) z - ∑ i, C y i‖^2 ≤ (n:ℝ)^2 * ‖z-1‖^2 := by
  simp only [factor,norm_mul,mul_pow,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (pointwise ha hu he hz) (sq_nonneg _)


end Short
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
