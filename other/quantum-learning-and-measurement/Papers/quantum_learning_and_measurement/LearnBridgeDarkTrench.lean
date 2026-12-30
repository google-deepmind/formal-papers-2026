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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkPowers

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The low-band precision and summation of its losses
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

open scoped Classical in
/-- `fine` is given by `δ / dyad ℓ (slope s)`. -/
def fine (s δ : ℝ) (ℓ : ℕ) := δ / dyad ℓ (slope s)

open scoped Classical in
theorem fine_pos (s : ℝ) (hδ : 0 < δ) (ℓ : ℕ) : 0 < fine s δ ℓ :=
  div_pos hδ (dyad_pos _ _)

open scoped Classical in
theorem fine_le (hs : 0 < s) (hδ : 0 < δ) (ℓ : ℕ) : fine s δ ℓ ≤ δ :=
  div_le_self hδ.le (dyad_lower _ (slope_pos hs).le)

open scoped Classical in
theorem dyad_pow (ℓ : ℕ) (s : ℝ) (j : ℕ) :
    dyad ℓ s ^ j = dyad ℓ (j*s) := by
  rw [mul_comm (j:ℝ),dyad,dyad,Real.rpow_mul_natCast (size_pos _).le]

open scoped Classical in
theorem dyad_sq (ℓ : ℕ) : dyad ℓ 2 = (size ℓ)^2 := by rw [dyad,Real.rpow_two]

open scoped Classical in
theorem Exponent.fine_weight (he : Exponent s p₀) (hδ : 0 < δ) (ℓ : ℕ) :
    size ℓ * fine s δ ℓ ^ p₀ ≤ δ^p₀ * (1/dyad ℓ 1) := by
  have hb := size_pos ℓ
  rw [fine,div_pow,dyad_pow,dyad_one]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (pow_nonneg hδ.le _) (dyad_pos _ _) (dyad_exp ℓ he.lower)) hb.le).trans_eq ?_
  rw [dyad_sq]
  field_simp

open scoped Classical in
theorem Exponent.fine_sum (he : Exponent s p₀) (hδ : 0 < δ) (J : ℕ) :
    ∑ ℓ ∈ range J, size ℓ * fine s δ ℓ ^ p₀ ≤ δ^p₀ * geom 1 := by
  refine (sum_le_sum fun ℓ _ => he.fine_weight hδ ℓ).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_sum J zero_lt_one) (pow_nonneg hδ.le _)

open scoped Classical in
theorem fine_trans (hs : 0 < s) (hδ : 0 < δ) (h : K ≤ ℓ) :
    (size K / size ℓ)^2 * fine s δ K ≤ fine s δ ℓ := by
  have hq := size_pos K
  have hr := size_pos ℓ
  rw [fine,fine,← mul_div_assoc,div_le_div_iff₀ (dyad_pos _ _) (dyad_pos _ _)]
  have hh := dyad_mono h (by linarith [slope_le hs] : 0 ≤ 2-slope s)
  rw [dyad_sub,dyad_sub,dyad_sq,dyad_sq,div_le_div_iff₀ (dyad_pos _ _) (dyad_pos _ _)] at hh
  field_simp
  exact hh

open scoped Classical in
theorem Layout.anchor (hd : Layout s δ K J) :
    1/dyad K s ≤ size K * fine s δ K := by
  have hb := size_pos K
  have hs := hd.frame.positive
  have hp := hd.frame.accuracy
  have hk := dyad_pos K s
  have he := dyad_pos K (slope s)
  have hu := hd.dense.reach
  rw [dyad_add] at hu
  have hm := dyad_exp K (by linarith [slope_le hs] : (1:ℝ)/2 + slope s ≤ 1)
  rw [dyad_add,dyad_one] at hm
  unfold fine
  field_simp
  linarith [mul_le_mul_of_nonneg_right hu he.le,
    mul_le_mul_of_nonneg_left hm (mul_pos hp hk).le]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
