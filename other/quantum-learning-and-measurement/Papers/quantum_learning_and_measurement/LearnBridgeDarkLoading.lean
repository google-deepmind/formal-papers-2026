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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkRisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First and subsequent stage loads in a common unit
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
/-- `startup` is given by `(1 + Info.depth (r+1) x * fog t B.ρ) / t`. -/
def startup (B : BinaryDevice) (t x : ℝ) (r : ℕ) :=
  (1 + Info.depth (r+1) x * fog t B.ρ) / t

open scoped Classical in
theorem startup_le (B : BinaryDevice) (ht : 0 < t) (hx : 1 ≤ x) (r : ℕ) :
    (1+fog t B.ρ)/t ≤ startup B t x r :=
  div_le_div_of_nonneg_right (add_le_add le_rfl
    (le_mul_of_one_le_left (fog_nonneg ht B.rho_nonneg) (Info.depth_one _ hx))) ht.le

open scoped Classical in
theorem startup_pos (B : BinaryDevice) (ht : 0 < t) (hx : 1 ≤ x) (r : ℕ) :
    0 < startup B t x r := by
  have := fog_nonneg ht B.rho_nonneg
  exact lt_of_lt_of_le (by positivity) (startup_le B ht hx r)

open scoped Classical in
theorem initial_load (B : BinaryDevice) (hl : Ladder x r m₀) (ht : 0 < t) (h : ℝ) :
    request B t h (rung x m₀ 0) 1 ≤
      4 * startup B t x r + rung x m₀ 0 * surcharge t h := by
  rw [hl.initial,request,startup]
  field_simp
  linarith

open scoped Classical in
theorem later_load (B : BinaryDevice) (hl : Ladder x r m₀)
    (hi : i₀ ≤ m₀) (ht : 0 < t) (h : ℝ) :
    request B t h (rung x m₀ i₀) (i₀+1) ≤
      rung x m₀ i₀ * startup B t x r + rung x m₀ i₀ * surcharge t h := by
  have hu := startup_le B ht hl.large.le r
  have hx : 0 ≤ rung x m₀ i₀ := by linarith [hl.minimum i₀]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hu hx) le_rfl)
  rw [request]
  field_simp
  linarith [hl.linear hi]

open scoped Classical in
/-- `charge` is given by `(screen B T P n steps).avg (fun w => mark (Ready B T u U w i.val))`. -/
def charge (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (u : ℝ)
    (U : Feature ι) (steps : Fin (m₀ + 1) → ℕ) (i : Fin (m₀ + 1)) :=
  (screen B T P n steps).avg (fun w => mark (Ready B T u U w i.val))

open scoped Classical in
theorem charge_unit (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (u : ℝ)
    (U : Feature ι) (steps : Fin (m₀ + 1) → ℕ) (i : Fin (m₀ + 1)) :
    charge B T P n u U steps i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Law.nonneg _ fun _ => mark_pos _, Law.upper _ fun _ => mark_le _⟩

open scoped Classical in
theorem sweep_expected (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (u : ℝ)
    (U : Feature ι) (steps : Fin (m₀ + 1) → ℕ) :
    (screen B T P n steps).avg (fun w => B.κ * (sweepCost B T u U w:ℝ)) =
      (width ι:ℝ) * ∑ i, steps i * B.κ * charge B T P n u U steps i := by
  simp only [sweepCost,Nat.cast_sum,mul_sum,asked_cast,Law.sum_avg,Law.left,charge,mul_assoc]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
