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

public import Papers.quantum_learning_and_measurement.LearnBridgeLinePacking

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two powers of the accuracy in the search and estimation requirements
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick

open Wick.Readout
variable {i : ι} {z z' : Line}
variable {J : ℕ} {T : Tuning M G} {c : ℝ}

namespace Packing

open scoped Classical in
/-- `low` is given by `M / 2 / profile s (freq 1)`. -/
def low (M s : ℝ) := M / 2 / profile s (freq 1)

open scoped Classical in
theorem low_pos (hm : 0 < M) (s : ℝ) : 0 < low M s :=
  div_pos (half_pos hm) (zero_lt_one.trans_le (profile_one _ _))

open scoped Classical in
theorem low_exact (M s : ℝ) : low M s * profile s (freq 1) = M / 2 :=
  div_mul_cancel₀ _ (zero_lt_one.trans_le (profile_one _ _)).ne'

open scoped Classical in
/-- `knownCost` is given by `shiftFactor T p / low M s`. -/
def knownCost (T : Tuning M G) (s p : ℝ) := shiftFactor T p / low M s

open scoped Classical in
/-- `searchCost` is given by `2 * spacing T s * (4 * movement G * multiplier T) / (2*p-1)^2`. -/
def searchCost (T : Tuning M G) (s p : ℝ) :=
  2 * spacing T s * (4 * movement G * multiplier T) / (2*p-1)^2

open scoped Classical in
/-- `basic` is given by `knownCost T s p + searchCost T s p`. -/
def basic (T : Tuning M G) (s p : ℝ) := knownCost T s p + searchCost T s p

open scoped Classical in
theorem knownCost_nonneg (T : Tuning M G) (hm : 0 < M) (s p : ℝ) :
    0 ≤ knownCost T s p :=
  div_nonneg (shiftFactor_nonneg _ _) (low_pos hm _).le

open scoped Classical in
theorem searchCost_nonneg (T : Tuning M G) (s p : ℝ) : 0 ≤ searchCost T s p := by
  have h₁ := spacing_pos T s
  have h₂ := movement_nonneg G
  have h₃ := multiplier_pos T
  unfold searchCost
  positivity

open scoped Classical in
theorem basic_nonneg (T : Tuning M G) (hm : 0 < M) (s p : ℝ) : 0 ≤ basic T s p :=
  add_nonneg (knownCost_nonneg T hm s p) (searchCost_nonneg T s p)

variable (h : Packing T s ε J) (hf : Fits i M s G d ε p batches N) (hp : 1 / 2 < p)
include h hf hp

open scoped Classical in
theorem known : low M s ≤ shiftFactor T p * (N * access d) * ε^2 := by
  have h₁ := low_pos h.mass s
  have h₂ := mul_pos (multiplier_pos T) h.accuracy
  refine hf.known T hp zero_lt_one h₁ ⟨h₁.le,?_⟩ ⟨(add_pos h₁ h₂).le,?_⟩ h.accuracy
  · exact (low_exact M s).trans_le (half_le_self h.mass.le)
  change (low M s + multiplier T * ε) * profile s (freq 1) ≤ M
  rw [add_mul,low_exact]
  linarith [h.first]

open scoped Classical in
theorem estimation : 1/ε^2 ≤ knownCost T s p * (N * access d) := by
  have h₁ := h.accuracy
  have h₂ := low_pos h.mass s
  have hh := h.known hf hp
  unfold knownCost
  field_simp
  linarith

open scoped Classical in
theorem scan : extent s ε / ε ≤ searchCost T s p * (N * access d) := by
  have hh := hf.weak T hp.le h.mass.le (grid_located J) h.lines h.accuracy le_rfl h.unit
  rw [Fintype.card_fin] at hh
  have hδ : 0 < 2*p-1 := by linarith
  have h₁ := h.accuracy
  have h₂ := spacing_pos T s
  unfold searchCost
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.size (sq_nonneg (2*p-1)),
    mul_le_mul_of_nonneg_left hh h₂.le]

open scoped Classical in
theorem price_le : Bands.price s ε ≤ basic T s p * (N * access d) := by
  have hn := mul_nonneg (Nat.cast_nonneg N) (access_pos d).le
  rw [Bands.price,show ε^(-(1+1/s)) = extent s ε / ε by
    rw [extent,← Real.rpow_sub_one h.accuracy.ne']; ring_nf]
  unfold basic
  rw [add_mul]
  exact max_le ((h.estimation hf hp).trans (le_add_of_nonneg_right
    (mul_nonneg (searchCost_nonneg _ _ _) hn)))
    ((h.scan hf hp).trans (le_add_of_nonneg_left
      (mul_nonneg (knownCost_nonneg T h.mass _ _) hn)))


end Packing
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
