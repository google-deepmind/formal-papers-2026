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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitDoubling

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


lemma final_cost (d : ℕ) (he : 0 < η) (he' : η ≤ 1 / 8) (hξ : 0 < ξ)
    (hm : m ≤ b) :
    16777216 * m * price d (1/8) (ξ/2) + 1048576 * b * price d η (ξ/2) ≤
      67108864 * b * price d η ξ := by
  have h₁ := price_nn d η hξ.le
  have h₂ : price d η (ξ/2) = 2*price d η ξ := by unfold price;ring
  have h₃ := (price_anti d he he' (by positivity : 0 < ξ/2)).trans_eq h₂
  have h₄ : (m:ℝ) * price d (1/8) (ξ/2) ≤ b * (2*price d η ξ) :=
    mul_le_mul (by exact_mod_cast hm) h₃ (price_nn _ _ (by positivity)) (by positivity)
  rw [h₂]
  linarith [mul_nonneg (Nat.cast_nonneg b) h₁]

theorem phase_final (hv : traceless V) (hp : 0 < dim V) (hb : 0 < b) (hr : b ≤ R)
    (he : 0 < η) (he' : η ≤ 1 / 8) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ p : Eval n (Model V), Lab V R ⌊67108864 * b * price (dim V) η ξ⌋₊ p ∧
      ∀ X, proc V X → p X (miss (fun W => Coherent V b η X W.val)) ≤ ξ := by
  by_cases h : b = 1
  · subst b
    obtain ⟨p,hp',he⟩ := phase_price hv hp hb hr he he' hξ hξ' (proc_one V)
    exact ⟨p,hp'.cap (Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num)
      (price_nn _ _ hξ.le))),fun X hX => he 1 (by norm_num) X hX (by simp)⟩
  let j := (b-1).log2
  have hm : 2^j ≤ b-1 := Nat.log2_self_le (by omega)
  have hm' : b ≤ 2 * 2^j := by
    have hlt : b-1 < 2^(j+1) := Nat.lt_log2_self
    rw [pow_succ'] at hlt
    omega
  have hξ₂ : 0 < ξ/2 := by positivity
  obtain ⟨p,hp',hg⟩ := phase_dyadic (R := R) hv hp hξ₂ (by linarith) j (by omega)
  choose q hq hq' using fun Y : Model V =>
    phase_price hv hp hb hr he he' hξ₂ (by linarith) Y.prop
  refine ⟨_,hp'.combine hq
    (mul_nonneg (by positivity) (price_nn _ _ hξ₂.le))
    (mul_nonneg (by positivity) (price_nn _ _ hξ₂.le))
    (final_cost (m := 2^j) (b := b) (dim V) he he' hξ (by omega)), fun X hx => ?_⟩
  exact (hp'.union hq hx hξ₂.le (hg X hx)
    (fun Y hy => hq' Y (2^j) hm' X hx (fun _ => hy))).trans_eq (by ring)

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
