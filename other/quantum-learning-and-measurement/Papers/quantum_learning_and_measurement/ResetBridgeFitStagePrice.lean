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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitPrice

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

variable {α β γ ι : Type} {R N M : ℕ}


theorem real_price (hv : traceless V) (hp : 0 < dim V) (hr : 0 < R)
    (hh : 0 < h) (hh' : h ≤ 1) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hy : proc V Y) :
    ∃ p : Eval n (Model V), Lab V R ⌊8192 * price (dim V) h ξ⌋₊ p ∧
      ∀ X, proc V X → Comparable V h X Y →
        p X (miss (fun W => Accurate V h X W.val)) ≤ ξ := by
  obtain ⟨k,hk,h₁,h₂⟩ := trials hp (by norm_num : (1:ℝ) ≤ 2048) hh hh' hξ hξ'
  obtain ⟨p,hp',he⟩ := real_stage hv hp hr hh hy hk h₁
  refine ⟨p,hp'.cap (Nat.le_floor ?_),he⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (slots_le V) (Nat.cast_nonneg _)).trans
    (h₂.trans_eq (by norm_num))

theorem phase_price (hv : traceless V) (hp : 0 < dim V) (hm : 0 < m) (hr : m ≤ R)
    (he : 0 < η) (he' : η ≤ 1 / 8) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hy : proc V Y) :
    ∃ p : Eval n (Model V), Lab V R ⌊1048576 * m * price (dim V) η ξ⌋₊ p ∧
      ∀ (j : ℕ), m ≤ 2*j → ∀ X, proc V X → (m ≠ 1 → Coherent V j (1/8) X Y) →
        p X (miss (fun W => Coherent V m η X W.val)) ≤ ξ := by
  obtain ⟨k,hk,h₁,h₂⟩ := trials hp (by norm_num : (1:ℝ) ≤ 131072) he (by linarith) hξ hξ'
  obtain ⟨p,hp',he⟩ := phase_stage hv hp hm hr he he' hy hk h₁
  refine ⟨p,hp'.cap (Nat.le_floor ?_),he⟩
  push_cast
  have hc : (depth m:ℝ) ≤ m := by exact_mod_cast depth_le hm
  calc
    _ = 2 * ((Fintype.card (Slots V):ℝ)*k) * depth m := by ring
    _ ≤ 2 * (4 * 131072 * price (dim V) η ξ) * m := by
      have h := (mul_le_mul_of_nonneg_right (slots_le V) (Nat.cast_nonneg _)).trans h₂
      have hnn := price_nn (dim V) η hξ.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) hc
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
