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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateStep

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The stated stage-by-stage ceiling with explicit constants
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}

open scoped Classical in
/-- `allocation` is given by `((i:ℝ)+1)/t + step x L i * (fog t B.ρ / t) + Real.log x * surcharge
t h`. -/
def allocation (B : BinaryDevice) (t h x : ℝ) (L i : ℕ) :=
  ((i:ℝ)+1)/t + step x L i * (fog t B.ρ / t) + Real.log x * surcharge t h

open scoped Classical in
/-- `effective` is given by `(⌈8 * allocation B t h x L i⌉₊ : ℝ)`. -/
def effective (B : BinaryDevice) (t h x : ℝ) (L i : ℕ) :=
  (⌈8 * allocation B t h x L i⌉₊ : ℝ)

open scoped Classical in
/-- `orders` is given by `Original.repetitions B (effective B t h x L i.val)`. -/
def orders (B : BinaryDevice) (t h x : ℝ) (L : ℕ) (i : Fin (L + 1)) :=
  Original.repetitions B (effective B t h x L i.val)

open scoped Classical in
theorem allowance (s t : ℝ) (ℓ : ℕ) :
    surcharge t (Project.height s ℓ) =
      if 1 < s then (1/t + (Project.height s ℓ)/t^2) else 0 := by
  have hz := size_pos ℓ
  by_cases h : 1 < s
  · have hh : 0 < Project.height s ℓ := by rw [Project.height,ite_eq_left h]; positivity
    rw [surcharge,ite_eq_right hh.ne',ite_eq_left h]
    by_cases ht : t = 0
    · simp [ht]
    field_simp
  simp [surcharge,Project.height,h]

open scoped Classical in
theorem formula (B : BinaryDevice) (s t : ℝ) (ℓ L i : ℕ) :
    effective B t (Project.height s ℓ) (2 * size ℓ) L i =
      (⌈8 * (((i:ℝ)+1)/t + step (2*size ℓ) L i / (t*rateLog t B.ρ) +
        (if 1 < s then Real.log (2 * size ℓ) * (1/t + Project.height s ℓ / t^2) else 0))⌉₊ : ℝ) :=
            by
  rw [effective,allocation,allowance,fog,div_div,mul_comm (rateLog _ _),
    ← mul_div_assoc,mul_one]
  split <;> simp

open scoped Classical in
theorem allocation_lower (B : BinaryDevice) (ht : 0 < t) (hh : 0 ≤ h)
    (hl : Trim x N L) (hi : i ≤ L) :
    request B t h (rung x L i) (i+1) ≤ 8 * allocation B t h x L i := by
  have hp := fog_nonneg ht B.rho_nonneg
  have hu := surcharge_nonneg ht hh
  have ha := zero_lt_one.trans_le (hl.minimum i)
  have hb := mul_le_mul_of_nonneg_right (hl.bound hi) hu
  have hv : 0 ≤ step x L i * (fog t B.ρ / t) := by positivity
  rw [request,allocation,show rung x L i = 4 * step x L i from rfl]
  linarith [show 0 ≤ ((i:ℝ)+1)/t by positivity]

open scoped Classical in
theorem allocation_upper (B : BinaryDevice) (ht : 0 < t)
    (hl : Trim x N L) (i : ℕ) :
    allocation B t h x L i ≤
      request B t 0 (rung x L i) (i+1) + Real.log x * surcharge t h := by
  have hh : 0 ≤ step x L i := zero_le_one.trans (hl.minimum i)
  have hf := fog_nonneg ht B.rho_nonneg
  rw [request,allocation,show rung x L i = 4 * step x L i from rfl,
    show surcharge t 0 = 0 by simp [surcharge]]
  linarith [show 0 ≤ step x L i * (fog t B.ρ / t) by positivity]


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
