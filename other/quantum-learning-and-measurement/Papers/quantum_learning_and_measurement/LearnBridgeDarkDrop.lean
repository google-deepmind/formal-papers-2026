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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkMiss

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint screening risk for large, intermediate and weak residuals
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

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

variable {steps : Fin (m₀ + 1) → ℕ} {U : Feature ι}

variable {e : ℝ}

open scoped Classical in
theorem fraction_power (ht : 0 < t) (hv : 0 ≤ v) (h : v ≤ t) (hp : 1 ≤ p₀) :
    v ^ p₀ ≤ t ^ p₀ * fraction t v := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [fraction_small ht h,pow_succ,pow_succ,mul_assoc,mul_div_cancel₀ _ ht.ne']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv h p) hv

open scoped Classical in
/-- `dropFactor` is given by `(2*threshold T ι)^p + 2 * factor T ι (2*p) * 16^p`. -/
def dropFactor (T : Tuning M G) (ι : Type) [Fintype ι] (p : ℕ) :=
  (2*threshold T ι)^p + 2 * factor T ι (2*p) * 16^p

variable [Nonempty ι]

open scoped Classical in
theorem dropFactor_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (p : ℕ) :
    0 < dropFactor T ι p := by
  have := factor_pos T ι (2*p)
  have := zero_lt_one.trans_le (threshold_one T ι)
  unfold dropFactor
  positivity

open scoped Classical in
theorem damped_rejection (T : Tuning M G) (hc : Certified B h t u x steps)
    (h₀ : radius U ≤ h) (hp : 2 ≤ p₀) (P : Spectrum ι M) (n : ℤ) :
    (screen B T P n steps).avg (fun w => mark (¬ Passed B T u U w)) *
      near (target P n) U ^ p₀ ≤ dropFactor T ι p₀ * u^p₀ := by
  have h₁ := (hc 0).1.accuracy
  have h₂ := factor_pos T ι (2*p₀)
  have h₃ := zero_lt_one.trans_le (threshold_one T ι)
  rw [dropFactor,add_mul,← mul_pow]
  rcases le_total (near (target P n) U) (2*threshold T ι*u) with hu | hu
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_of_le_one_left (pow_nonneg (near_pos _ _) _)
      (Law.upper _ fun _ => mark_le _)).trans (pow_le_pow_left₀ (near_pos _ _) hu _)
  exact le_add_of_nonneg_of_le (by positivity)
    ((missed T hc h₀ hu hp).trans_eq (by simp only [mul_pow,mul_assoc]))

open scoped Classical in
theorem rejection_loss (T : Tuning M G) (hc : Certified B h t u x steps)
    (hf : Forecast P n U h t u v e) (hp : 2 ≤ p₀) (hc' : u = A * t) :
    (screen B T P n steps).avg (fun w => mark (¬ Passed B T u U w)) *
      near (target P n) U ^ p₀ ≤
        (2^p₀ + dropFactor T ι p₀ * A^p₀) * (t^p₀ * fraction t v + e^p₀) := by
  have ht := hf.low
  have hv := hf.trueNonneg
  have he := hf.errorNonneg
  have hD := dropFactor_pos T ι p₀
  have hA : 0 < A := pos_of_mul_pos_left (hc' ▸ hf.positive) ht.le
  have hq := fraction_nonneg ht hv
  rcases le_total v t with h | h
  · refine (mul_le_of_le_one_left (pow_nonneg (near_pos _ _) _)
      (Law.upper _ fun _ => mark_le _)).trans ?_
    refine (power_pair (near_pos _ _) hv he hf.margin p₀).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (add_le_add (fraction_power ht hv h (by omega)) le_rfl) (by positivity) (by positivity)
  refine (damped_rejection T hc hf.bounded hp P n).trans ?_
  rw [fraction_large ht h,mul_one,hc',mul_pow,← mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
