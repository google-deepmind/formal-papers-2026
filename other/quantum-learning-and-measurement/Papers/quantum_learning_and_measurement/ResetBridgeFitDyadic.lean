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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitStagePrice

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


/-- `stepSize` is given by `(1/2)^j`. -/
def stepSize (j : ℕ) : ℝ := (1/2)^j

lemma step_pos (j : ℕ) : 0 < stepSize j := by unfold stepSize; positivity

lemma step_le (j : ℕ) : stepSize j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma step_succ (j : ℕ) : stepSize j = 2 * stepSize (j+1) := by
  rw [stepSize,stepSize,pow_succ]; ring

lemma step_price (d j : ℕ) (ξ : ℝ) :
    32768 * price d (stepSize j) (ξ/2) + 8192 * price d (stepSize (j+1)) (ξ/2) ≤
      32768 * price d (stepSize (j+1)) ξ := by
  rw [step_succ j]
  unfold price
  exact le_of_eq (by ring)

theorem real_dyadic (hv : traceless V) (hp : 0 < dim V) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (j : ℕ) :
    ∃ p : Eval n (Model V), Lab V R ⌊32768 * price (dim V) (stepSize j) ξ⌋₊ p ∧
      ∀ X, proc V X → p X (miss (fun W => Accurate V (stepSize j) X W.val)) ≤ ξ := by
  induction j generalizing ξ with
  | zero =>
    have hx := proc_one V
    obtain ⟨p,hp',he⟩ := real_price hv hp hr (step_pos 0) (step_le 0) hξ hξ' hx
    exact ⟨p,hp'.cap (Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num)
      (price_nn _ _ hξ.le))),fun X hX => he X hX (by simpa [stepSize] using start hX hx)⟩
  | succ j ih =>
    have hξ₂ : 0 < ξ/2 := by positivity
    have hξ₂' : ξ/2 ≤ 1 := by linarith
    obtain ⟨p,hp',he⟩ := ih hξ₂ hξ₂'
    choose q hq hq' using fun Y : Model V =>
      real_price hv hp hr (step_pos (j+1)) (step_le _) hξ₂ hξ₂' Y.prop
    have hcost := step_price (dim V) j ξ
    refine ⟨_,hp'.combine hq
      (mul_nonneg (by norm_num) (price_nn _ _ hξ₂.le))
      (mul_nonneg (by norm_num) (price_nn _ _ hξ₂.le)) hcost, fun X hx => ?_⟩
    have h (Y : Model V) (hy : Accurate V (stepSize j) X Y.val) :
        q Y X (miss (fun W => Accurate V (stepSize (j+1)) X W.val)) ≤ ξ/2 := by
      rw [step_succ] at hy
      exact hq' Y X hx (next hv hx hy)
    exact (hp'.union hq hx hξ₂.le (he X hx) h).trans_eq (by ring)

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
