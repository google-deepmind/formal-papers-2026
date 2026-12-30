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

public import Papers.quantum_learning_and_measurement.GateTetraChance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rational bounds for the one-device optimum and short certificates for its powers
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


/-- `covers` is given by `0 ≤ l ∧ l ≤ x^n ∧ x^n ≤ u`. -/
def covers (x : ℝ) (n : ℕ) (l u : ℝ) : Prop := 0 ≤ l ∧ l ≤ x^n ∧ x^n ≤ u

lemma covers_first (x : ℝ) (h : 0 ≤ x) : covers x 1 x x := by
  simp [covers,h]

lemma covers_mul {x : ℝ} {m n : ℕ} {l u a b : ℝ} (h : covers x m l u)
    (k : covers x n a b) (r s : ℝ) (hr : 0 ≤ r) (hrl : r ≤ l * a) (hsu : u * b ≤ s) :
    covers x (m+n) r s := by
  rw [covers,pow_add]
  have hm := h.1.trans h.2.1
  have hn := k.1.trans k.2.1
  exact ⟨hr,hrl.trans (mul_le_mul h.2.1 k.2.1 k.1 hm),
    (mul_le_mul h.2.2 k.2.2 hn (hm.trans h.2.2)).trans hsu⟩

theorem optimum_digits :
    0.99984505079 < optimum ∧ optimum < 0.99984505080 := by
  have h := c_sq
  have h0 : 0 ≤ c := Real.sqrt_nonneg _
  norm_num [b,a] at h
  have hl : 0.4963678736638 < c := by nlinarith
  have hu : c < 0.4963678736640 := by nlinarith
  unfold optimum right
  norm_num [b,a]
  constructor <;> nlinarith

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
