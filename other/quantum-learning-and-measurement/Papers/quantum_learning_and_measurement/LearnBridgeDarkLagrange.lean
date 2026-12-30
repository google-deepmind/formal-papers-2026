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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkLeakBand
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interpolation identities in the reciprocal frequency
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
/-- `basis` is given by `Polynomial.eval (inverse n) (Lagrange.basis univ (inverse ∘ z) i)`. -/
def basis (z : Fin l → ℤ) (i : Fin l) (n : ℤ) :=
  Polynomial.eval (inverse n) (Lagrange.basis univ (inverse ∘ z) i)

open scoped Classical in
theorem monomial (hz : Function.Injective (inverse ∘ z)) (hk : k < l) (n : ℤ) :
    inverse n ^ k = ∑ i, inverse (z i) ^ k * basis z i n := by
  have hd : (Polynomial.X ^ k : Polynomial ℝ).degree < ↑(univ : Finset (Fin l)).card := by
    rw [Polynomial.degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast hk
  have h := Lagrange.eq_interpolate (s := univ) hz.injOn hd
  have he := congrArg (Polynomial.eval (inverse n)) h
  rw [Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at he
  simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Function.comp_apply,basis] using he

open scoped Classical in
theorem partial_interpolate (hz : Function.Injective (inverse ∘ z)) (w : ℝ) (n : ℤ) :
    partialSum l (w*inverse n) = ∑ i, partialSum l (w*inverse (z i)) * basis z i n := by
  simp only [partialSum,mul_pow,sum_mul]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun k hk => ?_
  rw [monomial hz (mem_range.mp hk),mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by ring

open scoped Classical in
/-- `direction` is given by `if e then -1 else 1`. -/
def direction (e : Bool) : ℝ := if e then -1 else 1

open scoped Classical in
theorem inverse_signed (n : ℤ) (e : Bool) :
    inverse (signed n e) = direction e * inverse n := by
  cases e <;> simp [direction,inverse,signed]

open scoped Classical in
theorem numerator_signed (n : ℤ) (e : Bool) (w : ℝ) :
    numerator (signed n e) w = numerator n w := by
  cases e
  · rfl
  rw [numerator,numerator,← Real.cos_int_mul_pi,← Real.cos_int_mul_pi]
  simp [signed]

open scoped Classical in
theorem numerator_match (h : Even (m - n)) (w : ℝ) :
    numerator m w = numerator n w := by
  obtain ⟨i,hi⟩ := h
  rw [numerator,numerator,← Real.cos_sub_int_mul_pi,← Real.cos_sub_int_mul_pi,
    show w - m * Real.pi = w - n * Real.pi - i * (2 * Real.pi) by
      have hh : (m:ℝ) - n = i+i := by exact_mod_cast hi
      linarith [congrArg (· * Real.pi) hh],
    Real.cos_sub_int_mul_two_pi]


end Leak
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
