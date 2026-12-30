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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjVariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The low and high detector backgrounds satisfy the same bias inequality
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
theorem Enough.skew (h : Enough B s t m ℓ) (ht : 0 < t) (ht' : t ≤ 1) :
    (B.ρ + height s ℓ) * (1+B.ρ) / m^2 ≤ 2*t^3 := by
  have hm := h.pos
  have hv := add_nonneg B.rho_nonneg (height_nn s ℓ)
  have hf : B.ρ / m ≤ t^2 :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (height_nn s ℓ)) hm.le).trans
      (h.intensity ht)
  have hh : (1+B.ρ)/m ≤ 2*t := by
    rw [add_div]
    linarith [h.inverse ht,mul_le_of_le_one_right ht.le ht']
  rw [sq m,← div_mul_div_comm]
  exact (mul_le_mul (h.intensity ht) hh
    (div_nonneg (add_nonneg zero_le_one B.rho_nonneg) hm.le)
    (sq_nonneg _)).trans_eq (by ring)

open scoped Classical in
/-- `sample` is given by `observe B T P i.val (Original.repetitions B m)`. -/
def sample (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (m : ℝ)
    (i : Index ℓ) := observe B T P i.val (Original.repetitions B m)

open scoped Classical in
/-- `expected` is given by `Original.mean (sample B T P m i) (Original.read B T)`. -/
def expected (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (m : ℝ)
    (i : Index ℓ) := Original.mean (sample B T P m i) (Original.read B T)

open scoped Classical in
/-- `shift` is given by `expected B T P m i - field P ℓ i`. -/
def shift (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (m : ℝ)
    (i : Index ℓ) := expected B T P m i - field P ℓ i

open scoped Classical in
/-- `shiftCost` is given by `(Original.dimension ι * Original.biasCost T)^2`. -/
def shiftCost (T : Tuning M G) (ι : Type) [Fintype ι] :=
  (Original.dimension ι * Original.biasCost T)^2

open scoped Classical in
theorem shiftCost_nn (T : Tuning M G) (ι : Type) [Fintype ι] :
    0 ≤ shiftCost T ι := sq_nonneg _

open scoped Classical in
theorem shift_sq (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (hm : 0 < m) (i : Index ℓ) :
    ‖shift B T P m i‖^2 ≤ shiftCost T ι * (intensity B P i.val * (1+B.ρ)) / m^2 := by
  have hp := add_nonneg B.rho_nonneg (P.both_nonneg i.val)
  have hρ := B.rho_nonneg
  have hu : ‖shift B T P m i‖ ≤ (Original.dimension ι * Original.biasCost T) *
      √((B.ρ+P.both i.val)*(1+B.ρ))/m :=
    (Original.norm_size _).trans (Original.original_bias _ _ _ _ hm)
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),shiftCost,intensity]

open scoped Classical in
theorem total_shift (hp : Moment P s) (hs : 1 < s) (ht : 0 < t) (ht' : t ≤ 1)
    (h : Enough B s t m ℓ) (T : Tuning M G) :
    ∑ i : Index ℓ, ‖shift B T P m i‖^2 ≤
      shiftCost T ι * (intensityCost M * size ℓ) * (2*t^3) := by
  have hρ := B.rho_nonneg
  have hz := size_pos ℓ
  have hc := shiftCost_nn T ι
  have hx := intensityCost_nn P.nonneg
  refine (sum_le_sum fun i _ => shift_sq B T P h.pos i).trans ?_
  rw [← sum_div,← mul_sum,← sum_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (total_intensity B hp hs ℓ) (by positivity : 0 ≤ 1+B.ρ))
      hc) (sq_nonneg _)).trans ?_
  rw [mul_assoc (intensityCost _ * _),← mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.skew ht ht') (by positivity)


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
