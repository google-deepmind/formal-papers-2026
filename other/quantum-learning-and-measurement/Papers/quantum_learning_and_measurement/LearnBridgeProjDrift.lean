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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjDecay

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Total reciprocal-polynomial transfer and residual tail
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

variable {δ C : ℝ} {p J N : ℕ} {S : Finset ℤ}

open scoped Classical in
theorem drift_total (hP : Moment P s) (hQ : Moment Q s) (hJ : 2 * ⌊s⌋₊ ≤ 2 ^ J)
    (hp : 1 ≤ p) (hS : ∀ n ∈ S, n ∉ frame J) :
    ∑ n ∈ S, drift P Q s n ^ p ≤
      4 * transferCost s p * geom 1 * discrepancy P Q s p J := by
  have hh := transferCost_nn s p
  have hc := discrepancy_nn P Q s p J
  have hb := size_pos J
  refine beyond hS (fun _ => pow_nonneg (drift_nn _ _ _ _) _) fun N => ?_
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geom_sum N zero_lt_one)
    (by positivity : 0 ≤ 4 * transferCost s p * discrepancy P Q s p J))
  rw [mul_sum]
  refine sum_le_sum fun ℓ _ => ?_
  have hj := size_pos (J+1+ℓ)
  refine (sum_le_sum fun n hn =>
    decay hP hQ hJ hp (shell_frequency (by omega) hn) (by omega)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (shell_card _)
    (by positivity : 0 ≤ transferCost s p * discrepancy P Q s p J * size J /
      size (J+1+ℓ)^2)).trans ?_
  have he : size (J+1+ℓ) = size J * (2*size ℓ) := by
    simp only [size,Nat.add_assoc,pow_add,pow_one]
  have := size_pos ℓ
  rw [he,dyad_one]
  field_simp
  linarith [mul_nonneg hh hc]

open scoped Classical in
theorem residual_far (hP : Moment P s) (hd : Cover s δ J)
    (hS : ∀ n ∈ S, n ∉ frame J) :
    ∑ n ∈ S, Dark.residual P s n ≤ bandFactor ι M s * geom s * δ := by
  have hc := bandFactor_nonneg ι P.nonneg s
  have hs := hd.positive
  refine beyond hS (residual_nonneg P s) fun N => ?_
  have ha (ℓ : ℕ) : Dark.Active s J (J+1+ℓ) := Or.inr (by omega)
  refine (sum_le_sum (s := range N) fun ℓ _ => residual_band hP hs (ha ℓ)).trans ?_
  rw [geom_tail]
  refine (mul_le_mul_of_nonneg_left (geom_sum N hs)
    (div_nonneg hc (dyad_pos _ _).le)).trans ?_
  rw [← mul_div_right_comm,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (dyad_pos J s)
    (dyad_mono (Nat.le_succ _) hs.le)).trans hd.tail)
      (mul_nonneg hc (geom_pos hs).le)

open scoped Classical in
theorem residual_last (hP : Moment P s) (hd : Cover s δ J) (hJ : J ≠ 0) :
    ∑ i : Index J, Dark.residual P s i.val ≤ bandFactor ι M s * δ := by
  refine (subsum _ _ (residual_nonneg P s)).trans ((residual_band hP hd.positive
    (Or.inr (Nat.pos_of_ne_zero hJ) : Dark.Active s 0 J)).trans ?_)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hd.tail (bandFactor_nonneg ι P.nonneg s)


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
