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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkDemand

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Expected later-stage work, including modes that survive through all batches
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

variable [Nonempty ι]

open scoped Classical in
theorem survivor (T : Tuning M G) (hc : Certified B h t u x steps)
    (hf : Forecast P n U h t u v e) (i : Fin m₀) :
    charge B T P n u U steps i.succ ≤
      keepFactor ι * (Real.exp (-rung x m₀ i.val) + fraction t v) :=
  pass_event T hf hc i.castSucc (fun w => Ready B T u U w i.succ.val)
    (fun _ hw => hw _ (by simp))

open scoped Classical in
theorem survivor_sum (T : Tuning M G) (hc : Certified B h t u x steps)
    (hf : Forecast P n U h t u v e) (hl : Ladder x r m₀) :
    ∑ i : Fin m₀, rung x m₀ i.succ.val * charge B T P n u U steps i.succ ≤
      keepFactor ι * (12 + ceiling x ^ 2 * fraction t v) := by
  have hk := zero_lt_one.trans_le (keepFactor_one ι)
  have hv := fraction_nonneg hf.low hf.trueNonneg
  have he (i : Fin m₀) :
      rung x m₀ i.succ.val * charge B T P n u U steps i.succ ≤
      keepFactor ι * (Real.exp (-rung x m₀ i.val)*rung x m₀ (i.val+1) +
        rung x m₀ i.succ.val * fraction t v) := by
    have hu : 0 ≤ rung x m₀ i.succ.val := by linarith [hl.minimum i.succ.val]
    refine (mul_le_mul_of_nonneg_left (survivor T hc hf i) hu).trans_eq ?_
    rw [Fin.val_succ]
    ring
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => Real.exp (-rung x m₀ i)*rung x m₀ (i+1))]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hl.series (mul_le_mul_of_nonneg_right hl.sum_after hv)) hk.le

open scoped Classical in
theorem sweep_load (T : Tuning M G) (hc : Certified B h t u x steps)
    (hf : Forecast P n U h t u v e) (hl : Ladder x r m₀) :
    ∑ i, steps i * B.κ * charge B T P n u U steps i ≤
      2 * (startup B t x r * (4 + keepFactor ι * (12 + ceiling x ^ 2 * fraction t v)) +
        ceiling x ^ 2 * surcharge t h) := by
  have hh := (hc 0).1.baseline
  have hq := charge_unit B T P n u U steps
  refine (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hc i).2 (hq i).1).trans ?_
  simp only [mul_assoc (2:ℝ) (request _ _ _ _ _),← mul_sum]
  refine mul_le_mul_of_nonneg_left ((expected_load hl B hf.low hh hq).trans ?_) zero_le_two
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (survivor_sum T hc hf hl)) (startup_pos B hf.low hl.large.le r).le) le_rfl


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
