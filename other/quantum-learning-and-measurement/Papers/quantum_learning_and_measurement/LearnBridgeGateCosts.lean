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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateWork

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First and subsequent screening charges conditional on survival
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
variable {steps : Fin (L + 1) → ℕ}

open scoped Classical in
theorem weighted (hb : Valid B t h x N steps) {f : Fin (L + 1) → ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, steps i * B.κ * f i ≤
      32 * (startup B t x N * (4 + ∑ i : Fin L, rung x L i.succ.val * f i.succ) +
        8 * Real.log x ^ 2 * surcharge t h) := by
  have hh := (hb.available 0).baseline
  have hc := surcharge_nonneg hb.accuracy hh
  have hx := hb.trim.log_pos
  have he (i : Fin (L+1)) :
      steps i * B.κ * f i ≤
        32 * (request B t 0 (rung x L i.val) (i.val+1) * f i + Real.log x * surcharge t h) := by
    refine (mul_le_mul_of_nonneg_right (hb.fee i) (hf i).1).trans ?_
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_right (by positivity) (hf i).2)) (by norm_num)
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hl := expected_load hb.trim.adapt B hb.accuracy (le_refl (0:ℝ)) hf
  rw [show surcharge t 0 = 0 by simp [surcharge],mul_zero,add_zero,
    show startup B t x L = startup B t x N by rw [startup,startup,hb.trim.first]] at hl
  exact mul_le_mul_of_nonneg_left (add_le_add hl (extra_bound hb.trim hb.accuracy hh))
    (by norm_num)

open scoped Classical in
/-- `demand` is given by `∑ i : Fin L, rung (extent ℓ) L i.succ.val * population B T P s t ℓ steps
i.succ.val`. -/
def demand (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s t : ℝ) (ℓ : ℕ) (steps : Fin (L + 1) → ℕ) :=
  ∑ i : Fin L, rung (extent ℓ) L i.succ.val *
    population B T P s t ℓ steps i.succ.val

open scoped Classical in
theorem band_work (T : Tuning M G) (P : Spectrum ι M) (s : ℝ)
    (hb : Valid B t h (extent ℓ) N steps) :
    ∑ a : Project.Index ℓ, meanWork B T P s t a steps ≤
      (width ι:ℝ) * 32 * (startup B t (extent ℓ) N *
        ((Fintype.card (Project.Index ℓ) : ℝ) * 4 + demand B T P s t ℓ steps) +
        (Fintype.card (Project.Index ℓ) : ℝ) * (8 * Real.log (extent ℓ)^2 * surcharge t h)) := by
  have he (a : Project.Index ℓ) :=
    weighted hb (f := fun i => probability B T P s t a steps i.val)
      (fun i => probability_unit _ _ _ _ _ _ _ _)
  simp only [meanWork_eq,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => he a)
    (Nat.cast_nonneg (width ι))).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_const,card_univ,nsmul_eq_mul,sum_comm]
  simp only [← mul_sum,demand,population,mul_assoc]


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
