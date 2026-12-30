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

public import Papers.quantum_learning_and_measurement.LearnBridgeBandSchedule

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single summable cost envelope for the entire moment range
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

theorem Design.base_cost (h : Design σ δ J) (hj : j ≤ J) :
    size j * base σ δ j ≤ size J / δ * (1 / quarter j) := by
  have hd := h.accuracy
  have hx := dyad_pos j σ
  have hq := quarter_pos j
  rw [base]
  field_simp
  linarith [h.at_level hj]

theorem Design.extra_cost (h : Design σ δ J) (j : ℕ) :
    size j * extra δ J j = size J / δ * (half j / half J) := by
  have hd := h.accuracy
  have hj := half_pos j
  have hJ := half_pos J
  rw [extra,← half_sq,← half_sq J]
  field_simp

theorem Design.group_cost (h : Design σ δ J) (hj : j ≤ J) :
    size j * (countAt σ δ J j : ℝ) ≤ size J / δ *
      (1 / quarter j + 2 * (half j / half J)) := by
  refine (mul_le_mul_of_nonneg_left (h.count_upper hj) (size_pos _).le).trans ?_
  linarith [h.base_cost hj,h.extra_cost j]

/-- `costSeries` is given by `geom (1/4) + 2 * geom (1/2)`. -/
def costSeries := geom (1/4) + 2 * geom (1/2)

theorem costSeries_pos : 0 < costSeries :=
  add_pos (geom_pos (by norm_num)) (mul_pos zero_lt_two (geom_pos (by norm_num)))

theorem Design.pilot_cost (h : Design σ δ J) :
    ∑ j ∈ range (J+1), size j * (countAt σ δ J j : ℝ) ≤
      size J / δ * costSeries := by
  refine (sum_le_sum fun j hj => h.group_cost (Nat.le_of_lt_succ (mem_range.mp hj))).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,costSeries]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (geom_sum _ (by norm_num : (0:ℝ) < 1/4))
      (mul_le_mul_of_nonneg_left (geom_reverse _ (by norm_num : (0:ℝ) < 1/2)) zero_le_two))
    (div_nonneg (size_pos J).le h.accuracy.le)

theorem Design.pilot_price (h : Design (order s) δ J) :
    ∑ j ∈ range (J+1), size j * (countAt (order s) δ J j : ℝ) ≤
      2 * price s δ * costSeries :=
  h.pilot_cost.trans (mul_le_mul_of_nonneg_right h.total_price costSeries_pos.le)


end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
