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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitExtend

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {A B W : Mat n} {u v : ℂ}

lemma unit_powers (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (k : ℕ) :
    ‖u ^ k - v ^ k‖ ≤ k * ‖u-v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show u^(k+1)-v^(k+1) = (u^k-v^k)*v + (u-v)*u^k by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ih)
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu))

/-- `remainder` is given by `(u^(k+1) - v^(k+1)) - ((k:ℂ)+1)*(u-v)*v^k`. -/
def remainder (k : ℕ) (u v : ℂ) :=
  (u^(k+1) - v^(k+1)) - ((k:ℂ)+1)*(u-v)*v^k

lemma remainder_succ (k : ℕ) (u v : ℂ) :
    remainder (k+1) u v = remainder k u v * v + (u-v)*(u^(k+1)-v^(k+1)) := by
  unfold remainder
  push_cast
  ring

lemma remainder_le (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (k : ℕ) :
    ‖remainder k u v‖ ≤ (k+1:ℝ)*k/2 * ‖u-v‖ ^ 2 := by
  induction k with
  | zero => simp [remainder]
  | succ k ih =>
    rw [remainder_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have h₁ := (mul_le_of_le_one_right (norm_nonneg _) hv).trans ih
    have h₂ := mul_le_mul_of_nonneg_left (unit_powers hu hv (k+1)) (norm_nonneg (u-v))
    exact (add_le_add h₁ h₂).trans_eq (by push_cast; ring)

theorem unwrap_unit (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (h₁ : k * (1 - ‖v‖) ≤ 1 / 4) (h₂ : k * ‖u - v‖ ≤ 1 / 4) :
    ((k:ℝ)+1)/2 * ‖u-v‖ ≤ ‖u^(k+1)-v^(k+1)‖ := by
  have hpow : 3/4 ≤ ‖v‖ ^ k := by
    have hn := one_add_mul_le_pow (show -2 ≤ ‖v‖-1 by linarith [norm_nonneg v]) k
    rw [add_sub_cancel] at hn
    linarith
  have h := norm_sub_norm_le (((k:ℂ)+1)*(u-v)*v^k) (u^(k+1)-v^(k+1))
  rw [norm_sub_rev _ (u^(k+1)-v^(k+1))] at h
  have hr := h.trans (remainder_le hu hv k)
  have hc : ‖(k:ℂ)+1‖ = (k:ℝ)+1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul,norm_mul,norm_pow,hc] at hr
  have hnn : 0 ≤ ((k:ℝ)+1) * ‖u-v‖ := by positivity
  nlinarith only [hr, mul_le_mul_of_nonneg_left hpow hnn, mul_le_mul_of_nonneg_left h₂ hnn, hnn]

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
