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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkLagrange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Common interpolation coefficients for all matrix entries, signs and spectra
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

namespace Leak

variable {z : Fin l → ℤ} {H : ℝ}

open scoped Classical in
/-- Fields of `Nodes` for common interpolation coefficients for all matrix entries, signs and
spectra: `band`, `lower`, `upper`, `parity`, `gap`. -/
structure Nodes (z : Fin l → ℤ) (n : ℤ) (b : ℝ) : Prop where
  /-- `Nodes.band` has type `1 ≤ b`. -/
  band : 1 ≤ b
  /-- `Nodes.lower` has type `∀ i, b ≤ (z i:ℝ)`. -/
  lower : ∀ i, b ≤ (z i:ℝ)
  /-- `Nodes.upper` has type `∀ i, (z i:ℝ) ≤ 2*b`. -/
  upper : ∀ i, (z i:ℝ) ≤ 2*b
  /-- `Nodes.parity` has type `∀ i, Even (z i - n)`. -/
  parity : ∀ i, Even (z i - n)
  /-- `Nodes.gap` has type `∀ i j, i ≠ j → b ≤ 2*l*|(z i:ℝ)-z j|`. -/
  gap : ∀ i j, i ≠ j → b ≤ 2*l*|(z i:ℝ)-z j|

open scoped Classical in
theorem Nodes.positive (hz : Nodes z n b) (i : Fin l) : 0 < (z i:ℝ) :=
  zero_lt_one.trans_le (hz.band.trans (hz.lower i))

open scoped Classical in
theorem Nodes.nonzero (hz : Nodes z n b) (i : Fin l) : inverse (z i) ≠ 0 := by
  have := hz.positive i
  unfold inverse
  positivity

open scoped Classical in
theorem Nodes.injective (hz : Nodes z n b) : Function.Injective (inverse ∘ z) := by
  intro i j he
  simp only [Function.comp_apply,inverse,one_div,inv_inj] at he
  have hh := mul_left_cancel₀ Real.pi_pos.ne' he
  by_contra h
  have hg := hz.gap i j h
  rw [hh,sub_self,abs_zero,mul_zero] at hg
  linarith [hz.band]

open scoped Classical in
/-- `transfer` is given by `inverse n ^ 2 / inverse (z i)^2 * basis z i n`. -/
def transfer (z : Fin l → ℤ) (i : Fin l) (n : ℤ) :=
  inverse n ^ 2 / inverse (z i)^2 * basis z i n

open scoped Classical in
theorem smooth_transfer (hz : Nodes z n b) (hl : l = ⌊s⌋₊) (e : Bool) (w : ℝ) :
    smooth s (signed n e) w =
      ∑ i, transfer z i n * smooth s (signed (z i) e) w := by
  simp only [smooth,numerator_signed,inverse_signed,← hl,← mul_assoc w (direction e)]
  rw [partial_interpolate hz.injective,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [numerator_match (hz.parity i),transfer]
  have := hz.nonzero i
  field_simp

open scoped Classical in
theorem filter_transfer (P : Spectrum ι M) (hz : Nodes z n b) (hl : l = ⌊s⌋₊)
    (e : Bool) (i j : ι) :
    filter P s (signed n e) i j =
      fun w => ∑ a, (transfer z a n : ℂ) * filter P s (signed (z a) e) i j w := by
  funext w
  simp only [filter,smooth_transfer hz hl,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc]


end Leak
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
