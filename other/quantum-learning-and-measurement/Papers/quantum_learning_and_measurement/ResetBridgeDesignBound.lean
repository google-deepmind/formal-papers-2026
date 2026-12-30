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

public import Papers.quantum_learning_and_measurement.ResetBridgeDesignMatrix

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset
open scoped Matrix

noncomputable section
namespace QuantumLearning.Reset.Reuse.Design

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {B : Matrix ι ι ℝ} {x y H : ι → ℝ} {v : κ → ι → ℝ}

theorem exchange_sum (h : 0 < (information v).det) (y : ι → ℝ)
    (hm : ∀ i, (information v + vecMulVec y y - vecMulVec (v i) (v i)).det ≤
      (information v).det) :
    ((Fintype.card κ : ℝ) - Fintype.card ι) * (1 + leverage (information v) y) +
      leverage (information v) y ≤ Fintype.card κ := by
  have hi (i : κ) : (1 - leverage (information v) (v i)) * (1 + leverage (information v) y) +
      (v i ⬝ᵥ (information v)⁻¹ *ᵥ y) ^ 2 ≤ 1 := by
    have z := hm i
    rw [exchange (symm v) h] at z
    exact (mul_le_mul_iff_right₀ h).mp (by simpa only [mul_one] using z)
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => hi i)
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, sum_mixed h,
    trace_leverage h, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] using hs

theorem leverage_le_one [Nonempty ι] (h : 0 < (information v).det)
    (hr : Fintype.card κ = 2 * Fintype.card ι - 1) (y : ι → ℝ)
    (hm : ∀ i, (information v + vecMulVec y y - vecMulVec (v i) (v i)).det ≤
      (information v).det) : leverage (information v) y ≤ 1 := by
  have hc : 0 < Fintype.card ι := Fintype.card_pos
  have hr' : (Fintype.card κ : ℝ) + 1 = 2 * Fintype.card ι := by
    exact_mod_cast (show Fintype.card κ + 1 = 2 * Fintype.card ι by omega)
  have hs := exchange_sum h y hm
  rw [show (Fintype.card κ : ℝ) = 2 * Fintype.card ι - 1 by linarith] at hs
  apply (mul_le_mul_iff_right₀ (show 0 < (Fintype.card ι : ℝ) by exact_mod_cast hc)).mp
  linarith

theorem transfer (h : 0 < (information v).det) (hu : leverage (information v) y ≤ 1)
    (H : ι → ℝ) : (y ⬝ᵥ H) ^ 2 ≤ ∑ i, (v i ⬝ᵥ H) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => v i ⬝ᵥ H)
    (fun i => v i ⬝ᵥ (information v)⁻¹ *ᵥ y)
  rw [← quadratic, resolve h, dotProduct_comm, sum_mixed h] at hcs
  exact hcs.trans (mul_le_of_le_one_right (by positivity) hu)

end QuantumLearning.Reset.Reuse.Design

end

end Papers.quantum_learning_and_measurement
