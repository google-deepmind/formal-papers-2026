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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjRefresh

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A deterministic remainder inequality at every even power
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

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

open scoped Classical in
theorem cross (x y : ℝ) (hk : k ≤ 2 * j) :
    y^(k+2) * x^(2*j-k) ≤ x^(2*j) * y^2 + y^(2*j+2) := by
  have hx := even_two_mul j
  have hy := hx.add ((show Even (2:ℕ) from ⟨1,rfl⟩))
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_pow,abs_pow,← hx.pow_abs x,← hy.pow_abs y,← sq_abs y,pow_add]
  rcases le_total |y| |x| with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h k)
        (by positivity : 0 ≤ |y|^2)) (by positivity : 0 ≤ |x|^(2*j-k))).trans_eq ?_
    rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hk]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h (2*j-k))
    (by positivity : 0 ≤ |y|^k * |y|^2)).trans_eq ?_
  rw [← pow_add,← pow_add,show k+2+(2*j-k)=2*j+2 by omega]

open scoped Classical in
theorem taylor (x y : ℝ) (j : ℕ) :
    (x+y)^(2*j+2) ≤ x^(2*j+2) + ((2*j+2 : ℕ):ℝ) * x^(2*j+1) * y +
      2^(2*j+2) * (x^(2*j) * y^2 + y^(2*j+2)) := by
  have hz : 0 ≤ x^(2*j) * y^2 + y^(2*j+2) :=
    add_nonneg (mul_nonneg ((even_two_mul j).pow_nonneg _) (sq_nonneg _))
      (((even_two_mul j).add (show Even (2:ℕ) from ⟨1,rfl⟩)).pow_nonneg _)
  have he : (∑ k ∈ range (2*j+2+1), ((2*j+2).choose k:ℝ)) = 2^(2*j+2) := by
    exact_mod_cast Nat.sum_range_choose (2*j+2)
  rw [sum_range_succ',sum_range_succ'] at he
  have hu : ∑ k ∈ range (2*j+1), ((2*j+2).choose (k+1+1):ℝ) ≤ 2^(2*j+2) := by
    refine le_trans ?_ he.le
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hh := mul_le_mul_of_nonneg_right hu hz
  rw [sum_mul] at hh
  rw [add_comm x,add_pow,sum_range_succ',sum_range_succ']
  simp only [Nat.zero_add,Nat.sub_zero,show 2*j+2-1=2*j+1 by omega,Nat.add_sub_add_right,
      Nat.choose_zero_right,
    Nat.choose_one_right,Nat.cast_one,pow_zero,pow_one,one_mul,mul_one]
  rw [add_assoc,add_comm]
  refine add_le_add ?_ ((sum_le_sum ?_).trans hh)
  · exact le_of_eq (by ring)
  intro k hk
  have hk' := mem_range.mp hk
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (cross x y (by omega)) (by positivity)


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
