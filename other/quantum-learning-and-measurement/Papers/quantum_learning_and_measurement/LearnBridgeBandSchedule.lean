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

public import Papers.quantum_learning_and_measurement.LearnBridgeBandCutoff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Actual integer counts for the two calibration batches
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

/-- `half` is given by `dyad j (1/2)`. -/
def half (j : ℕ) := dyad j (1/2)
/-- `quarter` is given by `dyad j (1/4)`. -/
def quarter (j : ℕ) := dyad j (1/4)

theorem half_pos (j : ℕ) : 0 < half j := dyad_pos _ _
theorem quarter_pos (j : ℕ) : 0 < quarter j := dyad_pos _ _
theorem quarter_sq (j : ℕ) : (quarter j)^2 = half j := by
  rw [quarter,sq,← dyad_add,half]
  norm_num

theorem half_sq (j : ℕ) : (half j)^2 = size j := by
  rw [half,sq,← dyad_add,← dyad_one j]
  norm_num

theorem half_mono : Monotone half := fun _ _ h => dyad_mono h (by norm_num)

/-- `stretch` is given by `size j * dyad j σ`. -/
def stretch (σ : ℝ) (j : ℕ) := size j * dyad j σ

theorem stretch_pos (σ : ℝ) (j : ℕ) : 0 < stretch σ j :=
  mul_pos (size_pos _) (dyad_pos _ _)

/-- `base` is given by `1 / (δ^2 * dyad j σ * quarter j)`. -/
def base (σ δ : ℝ) (j : ℕ) := 1 / (δ^2 * dyad j σ * quarter j)
/-- `extra` is given by `half J / (δ * half j)`. -/
def extra (δ : ℝ) (J j : ℕ) := half J / (δ * half j)
/-- `countAt` is given by `⌈base σ δ j + extra δ J j⌉₊`. -/
def countAt (σ δ : ℝ) (J j : ℕ) := ⌈base σ δ j + extra δ J j⌉₊

theorem base_pos (σ : ℝ) (hd : 0 < δ) (j : ℕ) : 0 < base σ δ j :=
  one_div_pos.mpr (mul_pos (mul_pos (sq_pos_of_pos hd) (dyad_pos _ _)) (quarter_pos _))

theorem extra_pos (hd : 0 < δ) (J j : ℕ) : 0 < extra δ J j :=
  div_pos (half_pos _) (mul_pos hd (half_pos _))

theorem base_le (hd : 0 < δ) : base σ δ j ≤ (countAt σ δ J j : ℝ) :=
  (le_add_of_nonneg_right (extra_pos hd J j).le).trans (Nat.le_ceil _)

theorem extra_le (hd : 0 < δ) : extra δ J j ≤ (countAt σ δ J j : ℝ) :=
  (le_add_of_nonneg_left (base_pos σ hd j).le).trans (Nat.le_ceil _)

theorem count_pos (hd : 0 < δ) (σ : ℝ) (J j : ℕ) : 0 < countAt σ δ J j :=
  Nat.ceil_pos.mpr (add_pos (base_pos σ hd j) (extra_pos hd J j))

theorem Design.extra_one (h : Design σ δ J) (hj : j ≤ J) : 1 ≤ extra δ J j := by
  rw [extra,le_div_iff₀ (mul_pos h.accuracy (half_pos j)),one_mul]
  exact (mul_le_of_le_one_left (half_pos _).le h.small).trans (half_mono hj)

theorem Design.count_upper (h : Design σ δ J) (hj : j ≤ J) :
    (countAt σ δ J j : ℝ) ≤ base σ δ j + 2 * extra δ J j := by
  have hh := Nat.ceil_lt_add_one
    (add_pos (base_pos σ h.accuracy j) (extra_pos h.accuracy J j)).le
  unfold countAt
  linarith [h.extra_one hj]


end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
