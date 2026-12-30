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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitPowers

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

/-- `depth` is given by `max 1 (m/8)`. -/
def depth (m : ℕ) := max 1 (m/8)

lemma depth_pos (m : ℕ) : 0 < depth m := by unfold depth; omega
lemma depth_le (hm : 0 < m) : depth m ≤ m := by unfold depth; omega
lemma length_le (m : ℕ) : m ≤ 16 * depth m := by unfold depth; omega

lemma unwrap_scale (hm : 0 < m) (hk : k + 1 = depth m)
    (h : t ≤ 1 / (m : ℝ) + 1 / (m : ℝ)) : k * t ≤ 1/4 := by
  have hd : 8*k ≤ m := by unfold depth at hk; omega
  have hd' : 8*(k:ℝ) ≤ m := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)).trans ?_
  field_simp
  linarith

omit [Nonempty n] in
theorem unwrap (hm : 0 < m) (hx : X ∈ possible V m Y) (hw : W ∈ possible V m Y)
    (hz : Z ∈ low V m Y) :
    depth m / (2:ℝ) * ‖z Z X - z Z W‖ ≤ ‖z Z X ^ depth m - z Z W ^ depth m‖ := by
  by_cases he : m = 1
  · subst m
    rw [show depth 1 = 1 by decide, Nat.cast_one,pow_one,pow_one]
    linarith [norm_nonneg (z Z X-z Z W)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (depth_pos m).ne'
  rw [hk,Nat.cast_succ]
  refine unwrap_unit (hz.1.disk hx.1) (hz.1.disk hw.1)
    (unwrap_scale hm hk.symm ?_) (unwrap_scale hm hk.symm ?_)
  · have h₁ := hz.2.resolve_left he
    have h₂ : loss Z W - loss Z Y ≤ 1/(m:ℝ) :=
      (loss_bound Z Y W).trans (by
        rw [norm_sub_rev]
        exact hw.2 he Z hz)
    have h₃ : rp W Z ≤ ‖z Z W‖ := Complex.re_le_norm _
    unfold loss at h₁ h₂
    linarith
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (z Z Y) _).trans
      (add_le_add (hx.2 he Z hz) (by rw [norm_sub_rev]; exact hw.2 he Z hz))

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
