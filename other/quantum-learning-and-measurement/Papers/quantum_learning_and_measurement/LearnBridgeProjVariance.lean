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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjBatch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrated noisy variances and the projected scale on one band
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

variable {m : ℝ}

open scoped Classical in
theorem Enough.inverse (h : Enough B s t m ℓ) (ht : 0 < t) : 1/m ≤ t :=
  (div_le_iff₀ h.pos).mpr ((div_le_iff₀' ht).mp h.inv)

open scoped Classical in
theorem Enough.intensity (h : Enough B s t m ℓ) (ht : 0 < t) :
    (B.ρ + height s ℓ)/m ≤ t^2 :=
  (div_le_iff₀ h.pos).mpr ((div_le_iff₀' (by positivity : 0 < t^2)).mp h.var)

open scoped Classical in
/-- `variance` is given by `intensity B P n / m + (1/m)^2`. -/
def variance (B : BinaryDevice) (P : Spectrum ι M) (m : ℝ) (n : ℤ) :=
  intensity B P n / m + (1/m)^2

open scoped Classical in
theorem variance_nn (B : BinaryDevice) (P : Spectrum ι M) (hm : 0 < m) (n : ℤ) :
    0 ≤ variance B P m n :=
  add_nonneg (div_nonneg (intensity_nn _ _ _) hm.le) (sq_nonneg _)

open scoped Classical in
theorem total_variance (hp : Moment P s) (hs : 1 < s) (ht : 0 < t) (h : Enough B s t m ℓ) :
    ∑ i : Index ℓ, variance B P m i.val ≤ (intensityCost M + 4) * size ℓ * t^2 := by
  have hz := size_pos ℓ
  have hm := h.pos
  have hc := intensityCost_nn P.nonneg
  simp only [variance,sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul]
  rw [add_mul,add_mul (_ * size ℓ)]
  refine add_le_add ?_ (mul_le_mul (card _) (pow_le_pow_left₀
    (by positivity) (h.inverse ht) 2) (sq_nonneg _) (by positivity))
  refine (div_le_div_of_nonneg_right (total_intensity B hp hs ℓ) hm.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.intensity ht) (by positivity)

open scoped Classical in
/-- `varianceCost` is given by `amplification s ^ 2 * (intensityCost M + 4)`. -/
def varianceCost (M s : ℝ) := amplification s ^ 2 * (intensityCost M + 4)

open scoped Classical in
theorem varianceCost_nn (hm : 0 ≤ M) (s : ℝ) : 0 ≤ varianceCost M s :=
  mul_nonneg (sq_nonneg _) (add_nonneg (intensityCost_nn hm) (by norm_num))

open scoped Classical in
theorem projected_variance (hp : Moment P s) (hs : 1 < s) (ht : 0 < t)
    (h : Enough B s t m ℓ) (a : Index ℓ) :
    ∑ i : Index ℓ, entry s a i ^ 2 * variance B P m i.val ≤
      varianceCost M s * (t^2 / size ℓ) := by
  have hz := size_pos ℓ
  have he (i : Index ℓ) : entry s a i ^ 2 ≤ (amplification s / size ℓ)^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (bound s a i) 2)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (he i) (variance_nn B P h.pos i.val)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (total_variance hp hs ht h)
    (sq_nonneg (amplification s / size ℓ))).trans_eq ?_
  rw [varianceCost]
  field_simp


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
