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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkLoading

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrating the deterministic loads with arbitrary stage activation probabilities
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
theorem Ladder.sum_after (hl : Ladder x r m₀) :
    ∑ i : Fin m₀, rung x m₀ i.succ.val ≤ ceiling x ^ 2 := by
  have hh := hl.sum
  rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ] at hh
  have hu : 0 ≤ rung x m₀ 0 := by linarith [hl.minimum 0]
  exact (le_add_of_nonneg_left hu).trans hh

open scoped Classical in
theorem expected_load {ch : Fin (m₀ + 1) → ℝ} (hl : Ladder x r m₀) (B : BinaryDevice)
    (ht : 0 < t) (hh : 0 ≤ h) (hc : ∀ i, ch i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin (m₀+1), request B t h (rung x m₀ i.val) (i.val+1) * ch i ≤
      startup B t x r * (4 + ∑ i : Fin m₀, rung x m₀ i.succ.val * ch i.succ) +
      ceiling x ^ 2 * surcharge t h := by
  let a (i : Fin (m₀+1)) := if i = 0 then (4:ℝ) else rung x m₀ i.val * ch i
  have ha (i : Fin (m₀+1)) :
      request B t h (rung x m₀ i.val) (i.val+1) * ch i ≤
        startup B t x r * a i + rung x m₀ i.val * surcharge t h := by
    have hv := (hc i).1
    have hw := (hc i).2
    have hp := surcharge_nonneg ht hh
    have hz : 0 ≤ rung x m₀ i.val := by linarith [hl.minimum i.val]
    have hq := mul_le_of_le_one_right (mul_nonneg hz hp) hw
    by_cases h0 : i = 0
    · have he : request B t h (rung x m₀ i.val) (i.val+1) ≤
          4*startup B t x r + rung x m₀ i.val * surcharge t h := by
        simpa [h0] using initial_load B hl ht h
      rw [show a i = 4 by simp [a,h0]]
      have hu := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
        (startup_pos B ht hl.large.le r).le) hw
      linarith [mul_le_mul_of_nonneg_right he hv]
    rw [show a i = rung x m₀ i.val * ch i by simp [a,h0]]
    linarith [mul_le_mul_of_nonneg_right
      (later_load B hl (Nat.le_of_lt_succ i.isLt) ht h) hv]
  refine (sum_le_sum (fun i _ => ha i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,Fin.sum_univ_eq_sum_range (rung x m₀)]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl.sum
    (surcharge_nonneg ht hh))
  rw [Fin.sum_univ_succ]
  simp [a]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
