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

public import Papers.quantum_learning_and_measurement.WordSelectionScheduleBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The number of scheduling queries, including the initial call
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {A : Type*}

/-- `rounds` is given by `Nat.clog 2 (128 * Nat.clog 2 (1 + 6 * m))`. -/
def rounds (m : ℕ) : ℕ := Nat.clog 2 (128 * Nat.clog 2 (1 + 6 * m))

lemma rounds_enough (m : ℕ) : 1 + 6 * (m:ℝ) ≤ factor (rounds m) := by
  let k := Nat.clog 2 (1 + 6*m)
  have h : 1 + 6 * (m:ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast Nat.le_pow_clog (b:=2) (by decide) (1 + 6*m)
  have hg : (2:ℝ) ≤ (129 / 128:ℝ)^128 := by
    have hb := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1 / 128) 128
    norm_num at hb ⊢
  refine h.trans ((pow_le_pow_left₀ (by norm_num) hg k).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 129 / 128)
    (Nat.le_pow_clog (by decide) _)

/-- Calls in the number of scheduling queries, including the initial call. -/
inductive Calls (P : Scheme A) : ℕ → A → List ℝ → A → Prop where
  | done (a : A) : Calls P 0 a [] a
  | step (s : ℕ) (a : A) (qs : List ℝ) (c : A) (q : ℝ) (b : A)
      (level : q = factor s * P.ratio a) (answer : b = P.ask q)
      (next : Calls P s (if q ≤ P.ratio b then b else a) qs c) :
      Calls P (s+1) a (q :: qs) c

theorem Scheme.calls (P : Scheme A) (s : ℕ) (a : A) :
    ∃ qs, Calls P s a qs (P.run s a) ∧ qs.length = s := by
  induction s generalizing a with
  | zero => exact ⟨[], .done _, rfl⟩
  | succ s ih =>
    let q := factor s * P.ratio a
    obtain ⟨qs,h,hq⟩ := ih (if q ≤ P.ratio (P.ask q) then P.ask q else a)
    exact ⟨q :: qs, .step _ _ _ _ q (P.ask q) rfl rfl h, by simp [hq]⟩

theorem Scheme.total (P : Scheme A) (m : ℕ) :
    ∃ qs, Calls P (rounds m) (P.ask 0) qs (P.result (rounds m)) ∧
      (0 :: qs).length = rounds m + 1 := by
  obtain ⟨qs,h,hq⟩ := P.calls (rounds m) (P.ask 0)
  exact ⟨qs,h,by simp [hq]⟩

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
