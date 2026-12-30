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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjLast

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tail estimate for every sufficiently wide final band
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
/-- `outerCost` is given by `Original.dimension ι ^ p * (3^p * (2 * (bandFactor ι M s * geom s)^p
+ 4 * transferCost s p * geom 1 * finalCost ι M s p))`. -/
def outerCost (ι : Type) [Fintype ι] (M s : ℝ) (p : ℕ) :=
  Original.dimension ι ^ p * (3^p * (2 * (bandFactor ι M s * geom s)^p +
    4 * transferCost s p * geom 1 * finalCost ι M s p))

open scoped Classical in
theorem outerCost_nn (ι : Type) [Fintype ι] (hM : 0 ≤ M) (hs : 0 < s) (p : ℕ) :
    0 ≤ outerCost ι M s p := by
  have := bandFactor_nonneg ι hM s
  have := geom_pos hs
  have := geom_pos zero_lt_one
  have := transferCost_nn s p
  have := finalCost_nn ι hM s p
  unfold outerCost Original.dimension
  positivity

open scoped Classical in
theorem outer [Nonempty ι] (hP : Moment P s) (hQ : Moment Q s) (hd : Cover s δ J)
    (hJ : J ≠ 0) (hw : 2 * ⌊s⌋₊ ≤ 2 ^ J) (hp : 1 ≤ p)
    (hS : ∀ n ∈ S, n ∉ frame J) :
    ∑ n ∈ S, difference P Q n ^ p ≤ outerCost ι M s p * (δ^p + last P Q p J) := by
  have ht := transferCost_nn s p
  have hg := geom_pos zero_lt_one
  have hm := P.nonneg
  have hl := last_nn P Q p J
  have hs := geom_pos hd.positive
  have hb := bandFactor_nonneg ι hm s
  have hx := hd.accuracy
  have hc : 0 ≤ Original.dimension ι := Real.sqrt_nonneg _
  have he (n : ℤ) : difference P Q n ^ p ≤ Original.dimension ι ^ p *
      (3^p * (Dark.residual P s n ^ p + Dark.residual Q s n ^ p + drift P Q s n ^ p)) := by
    have hh : near (target P n) (target Q n) ≤
        Dark.residual P s n + Dark.residual Q s n + drift P Q s n := by
      have hr := near_trans (base P s n) (base Q s n) (target Q n)
      rw [near_symm (base Q s n) (target Q n)] at hr
      unfold Dark.residual drift
      linarith [near_trans (target P n) (base P s n) (target Q n)]
    have hu : difference P Q n ≤ Original.dimension ι * near (target P n) (target Q n) :=
      (Original.size_upper _).trans (mul_le_mul_of_nonneg_left (norm_le_radius _) hc)
    refine (pow_le_pow_left₀ (difference_nn _ _ _) hu p).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (power_three (near_pos _ _) (residual_nonneg _ _ _)
      (residual_nonneg _ _ _) (drift_nn _ _ _ _) hh _) (by positivity)
  have hr (W : Spectrum ι M) (hW : Moment W s) :
      ∑ i ∈ S, Dark.residual W s i ^ p ≤
        (bandFactor ι M s * geom s)^p * (δ^p + last P Q p J) := by
    refine (sum_power S _ (residual_nonneg W s) hp).trans ((pow_le_pow_left₀
      (sum_nonneg fun _ _ => residual_nonneg _ _ _) (residual_far hW hd hS) p).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl) (by positivity)
  refine (sum_le_sum fun n _ => he n).trans ?_
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,outerCost,mul_assoc,
    mul_assoc ((3:ℝ)^p),add_mul,mul_assoc (4 * transferCost _ _ * _),mul_assoc 2,two_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hr P hP) (hr Q hQ)) ?_) (by positivity)) (by positivity)
  exact (drift_total hP hQ hw hp hS).trans
    (mul_le_mul_of_nonneg_left (last_control hP hQ hd hJ hp) (by positivity))


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
