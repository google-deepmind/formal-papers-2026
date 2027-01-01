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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitPhaseStage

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

variable {p : Eval n α} {q : α → Eval n β}


/-- `price` is given by `(d:ℝ)^2 / (h^2*ξ)`. -/
def price (d : ℕ) (h ξ : ℝ) := (d:ℝ)^2 / (h^2*ξ)

lemma price_nn (d : ℕ) (h : ℝ) (hξ : 0 ≤ ξ) : 0 ≤ price d h ξ := by
  unfold price; positivity

lemma price_anti {h' : ℝ} (d : ℕ) (hh : 0 < h) (hh' : h ≤ h') (hξ : 0 < ξ) :
    price d h' ξ ≤ price d h ξ := by
  unfold price
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hh' 2) hξ.le)

lemma trials {d : ℕ} {C : ℝ} (hd : 0 < d) (hc : 1 ≤ C)
    (hh : 0 < h) (hh' : h ≤ 1) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ C*d ≤ (k:ℝ)*h^2*ξ ∧
      2*d*(k:ℝ) ≤ 4*C*price d h ξ := by
  have hpos : 0 < h^2*ξ := by positivity
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hu : 1 ≤ C*d/(h^2*ξ) := by
    rw [one_le_div hpos]
    exact ((mul_le_of_le_one_left hξ.le (pow_le_one₀ hh.le hh')).trans hξ').trans
        (one_le_mul_of_one_le_of_one_le hc hd')
  let k := ⌈C*d/(h^2*ξ)⌉₊
  have hpos' := zero_lt_one.trans_le hu
  refine ⟨k,Nat.ceil_pos.mpr hpos', ?_,?_⟩
  · rw [mul_assoc (k:ℝ)]
    exact (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hceil : (k:ℝ) ≤ 2 * (C*d/(h^2*ξ)) := by
    unfold k
    linarith [Nat.ceil_lt_add_one hpos'.le]
  exact (mul_le_mul_of_nonneg_left hceil (by positivity : (0:ℝ) ≤ 2*d)).trans_eq
    (by unfold price; ring)

omit [Nonempty n] in
theorem Lab.combine {s t u : ℝ} (hp : Lab V R ⌊s⌋₊ p) (hq : ∀ a, Lab V R ⌊t⌋₊ (q a))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : s + t ≤ u) : Lab V R ⌊u⌋₊ (bind p q) := by
  apply (hp.chain hq).cap
  apply Nat.le_floor
  rw [Nat.cast_add]
  exact (add_le_add (Nat.floor_le hs) (Nat.floor_le ht)).trans hu

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
