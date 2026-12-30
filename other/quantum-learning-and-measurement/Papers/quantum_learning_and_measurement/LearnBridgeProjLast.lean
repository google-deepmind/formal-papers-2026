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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjDrift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Controlling the polynomial discrepancy by the final observed Euclidean errors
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
/-- `difference` is given by `Original.size (target P n - target Q n)`. -/
def difference (P Q : Spectrum ι M) (n : ℤ) := Original.size (target P n - target Q n)

open scoped Classical in
theorem difference_nn (P Q : Spectrum ι M) (n : ℤ) : 0 ≤ difference P Q n :=
  Original.size_nonneg _

open scoped Classical in
theorem difference_near (P Q : Spectrum ι M) (n : ℤ) :
    near (target P n) (target Q n) ≤ traceFactor ι * difference P Q n := by
  exact mul_le_mul_of_nonneg_left (Original.norm_size _)
    (by unfold traceFactor; positivity)

open scoped Classical in
/-- `last` is given by `∑ i : Index J, difference P Q i.val ^ p`. -/
def last (P Q : Spectrum ι M) (p J : ℕ) := ∑ i : Index J, difference P Q i.val ^ p

open scoped Classical in
theorem last_nn (P Q : Spectrum ι M) (p J : ℕ) : 0 ≤ last P Q p J :=
  sum_nonneg fun i _ => pow_nonneg (difference_nn P Q i.val) _

open scoped Classical in
/-- `finalCost` is given by `3^p * (2 * bandFactor ι M s ^ p + traceFactor ι ^ p)`. -/
def finalCost (ι : Type) [Fintype ι] (M s : ℝ) (p : ℕ) :=
  3^p * (2 * bandFactor ι M s ^ p + traceFactor ι ^ p)

open scoped Classical in
theorem finalCost_nn (ι : Type) [Fintype ι] (hM : 0 ≤ M) (s : ℝ) (p : ℕ) :
    0 ≤ finalCost ι M s p := by
  have := bandFactor_nonneg ι hM s
  unfold finalCost traceFactor
  positivity

open scoped Classical in
theorem last_control (hP : Moment P s) (hQ : Moment Q s) (hd : Cover s δ J)
    (hJ : J ≠ 0) (hp : 1 ≤ p) :
    discrepancy P Q s p J ≤ finalCost ι M s p * (δ^p + last P Q p J) := by
  have ht : 0 ≤ traceFactor ι := by unfold traceFactor; positivity
  have hh (n : ℤ) : drift P Q s n ≤ Dark.residual P s n + Dark.residual Q s n +
      traceFactor ι * difference P Q n := by
    have hx := near_trans (base P s n) (target P n) (base Q s n)
    rw [near_symm (base P s n) (target P n)] at hx
    unfold Dark.residual drift
    linarith [near_trans (target P n) (target Q n) (base Q s n),difference_near P Q n]
  have hr (W : Spectrum ι M) (hW : Moment W s) :
      ∑ i : Index J, Dark.residual W s i.val ^ p ≤ (bandFactor ι M s * δ)^p :=
    (sum_power univ (fun i : Index J => Dark.residual W s i.val)
      (fun i => residual_nonneg W s i.val) hp).trans (pow_le_pow_left₀
        (sum_nonneg fun _ _ => residual_nonneg _ _ _) (residual_last hW hd hJ) p)
  refine (sum_le_sum fun i _ => power_three (drift_nn P Q s i.val)
    (residual_nonneg _ _ _) (residual_nonneg _ _ _)
    (mul_nonneg ht (difference_nn _ _ _)) (hh _) p).trans ?_
  simp only [← mul_sum,sum_add_distrib,mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hr P hP) (hr Q hQ)) (le_refl (traceFactor ι ^ p * last P Q p J)))
      (by positivity : (0:ℝ) ≤ 3^p)).trans ?_
  have hb := bandFactor_nonneg ι P.nonneg s
  have hl := last_nn P Q p J
  have hx := hd.accuracy
  rw [mul_pow,finalCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_nonneg (pow_nonneg ht p) (pow_nonneg hx.le p),
    mul_nonneg (pow_nonneg hb p) hl]


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
