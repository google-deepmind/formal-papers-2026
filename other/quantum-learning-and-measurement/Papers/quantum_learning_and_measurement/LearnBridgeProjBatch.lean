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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjVariable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First batch with the stated effective count and no trials for small moment order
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
/-- `batch` is given by `if 1 < s then ⌈1/t + (B.ρ + height s ℓ)/t^2⌉₊ else 0`. -/
def batch (B : BinaryDevice) (s t : ℝ) (ℓ : ℕ) : ℝ :=
  if 1 < s then ⌈1/t + (B.ρ + height s ℓ)/t^2⌉₊ else 0

open scoped Classical in
/-- `trials` is given by `Original.repetitions B (batch B s t ℓ)`. -/
def trials (B : BinaryDevice) (s t : ℝ) (ℓ : ℕ) :=
  Original.repetitions B (batch B s t ℓ)

open scoped Classical in
theorem no_trials (B : BinaryDevice) (hs : s ≤ 1) (t : ℝ) (ℓ : ℕ) :
    trials B s t ℓ = 0 := by
  simp [trials,batch,not_lt.mpr hs,Original.repetitions]

open scoped Classical in
theorem batch_le (B : BinaryDevice) (ht : 0 < t) (s : ℝ) (ℓ : ℕ) :
    batch B s t ℓ ≤ 1/t + (B.ρ + height s ℓ)/t^2 + 1 := by
  have := B.rho_nonneg
  have := height_nn s ℓ
  unfold batch
  split
  · exact (Nat.ceil_lt_add_one (by positivity)).le
  positivity

open scoped Classical in
/-- Fields of `Enough` for first batch with the stated effective count and no trials for small
moment order: `pos`, `inv`, `var`. -/
structure Enough (B : BinaryDevice) (s t m : ℝ) (ℓ : ℕ) : Prop where
  /-- `Enough.pos` has type `0 < m`. -/
  pos : 0 < m
  /-- `Enough.inv` has type `1/t ≤ m`. -/
  inv : 1/t ≤ m
  /-- `Enough.var` has type `(B.ρ + height s ℓ)/t^2 ≤ m`. -/
  var : (B.ρ + height s ℓ)/t^2 ≤ m

open scoped Classical in
theorem sufficient (B : BinaryDevice) (ht : 0 < t) (hs : 1 < s) (ℓ : ℕ) :
    Enough B s t (batch B s t ℓ) ℓ := by
  have := B.rho_nonneg
  have := height_nn s ℓ
  have he : 1/t + (B.ρ + height s ℓ)/t^2 ≤ batch B s t ℓ := by
    rw [batch,ite_eq_left hs]
    exact Nat.le_ceil _
  exact ⟨lt_of_lt_of_le (by positivity) he,
    (le_add_of_nonneg_right (by positivity)).trans he,
    (le_add_of_nonneg_left (by positivity)).trans he⟩

open scoped Classical in
/-- `intensity` is given by `B.ρ + P.both n`. -/
def intensity (B : BinaryDevice) (P : Spectrum ι M) (n : ℤ) := B.ρ + P.both n

open scoped Classical in
theorem intensity_nn (B : BinaryDevice) (P : Spectrum ι M) (n : ℤ) :
    0 ≤ intensity B P n := add_nonneg B.rho_nonneg (P.both_nonneg n)

open scoped Classical in
/-- `intensityCost` is given by `4 + 32*M`. -/
def intensityCost (M : ℝ) := 4 + 32*M

open scoped Classical in
theorem intensityCost_nn (hM : 0 ≤ M) : 0 ≤ intensityCost M := by
  unfold intensityCost
  positivity

open scoped Classical in
theorem total_intensity (B : BinaryDevice) (hp : Moment P s) (hs : 1 < s) (ℓ : ℕ) :
    ∑ i : Index ℓ, intensity B P i.val ≤
      intensityCost M * size ℓ * (B.ρ + height s ℓ) := by
  have hz := size_pos ℓ
  have hm := P.nonneg
  have hρ := B.rho_nonneg
  have hh := trace hp (zero_lt_one.trans hs) ℓ
  rw [Bands.order,min_eq_right hs.le,dyad_one] at hh
  simp only [intensity,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (card ℓ) hρ) hh).trans ?_
  rw [intensityCost,height,ite_eq_left hs]
  field_simp
  linarith [mul_nonneg (mul_nonneg hm (sq_nonneg (size ℓ))) hρ]


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
