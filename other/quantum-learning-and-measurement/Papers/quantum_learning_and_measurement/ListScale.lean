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

public import Papers.quantum_learning_and_measurement.WordSelectionBinaryNetwork
public import Papers.quantum_learning_and_measurement.PaperAuditFifthNetwork
public import Papers.quantum_learning_and_measurement.WordSelectionMillion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A scale search for an approximate scheduler

A query supplies a weighted list. The approximation factor multiplies
the fixed term of the cost, not the measured loss on the selected list.
All updates use only the witnessed ratio.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


variable {A : Type*} (P : Scheme A) (α : ℝ)

/-- `worth` is given by `P.x a / (α + P.cost a)`. -/
def worth (a : A) := P.x a / (α + P.cost a)
/-- `magnify` is given by `(1025 / 1024 : ℝ)^(2^s)`. -/
def magnify (s : ℕ) := (1025 / 1024 : ℝ)^(2^s)

lemma mag_one (s : ℕ) : 1 ≤ magnify s :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1025 / 1024)

lemma mag_step (s : ℕ) : magnify (s+1) = magnify s * magnify s := by
  rw [magnify,magnify,pow_succ,pow_mul,sq]

lemma mag_sufficient (k : ℕ) : WordSelection.factor k ≤ magnify (k+3) := by
  rw [WordSelection.factor,magnify,pow_add, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma denom (hα : 0 < α) (a : A) : 0 < α + P.cost a :=
  add_pos_of_pos_of_nonneg hα (P.nonneg a)

lemma worth_test (hα : 0 < α) (q : ℝ) (a : A) :
    q ≤ worth P α a ↔ α*q ≤ P.x a - q*P.cost a := by
  rw [worth,le_div_iff₀ (denom P α hα a)]
  constructor <;> intro <;> linarith

/-- `refineAt` has type `ℕ → A → A | 0, a => a | k+1, a => let q` in the companion construction.
-/
def refineAt : ℕ → A → A
  | 0, a => a
  | k+1, a =>
    let q := magnify k * worth P α a
    let b := P.ask q
    refineAt k (if q ≤ worth P α b then b else a)

/-- `selectAt` is given by `refineAt P α k (P.ask 0)`. -/
def selectAt (k : ℕ) := refineAt P α k (P.ask 0)

lemma bisect {R : ℝ}
    (ok : ∀ q : ℝ, 0 ≤ q → q ≤ R → q ≤ worth P α (P.ask q))
    (s : ℕ) (a : A) (ha : 0 ≤ worth P α a)
    (hb : R ≤ magnify s * worth P α a) :
    0 ≤ worth P α (refineAt P α s a) ∧
      1024/1025 * R ≤ worth P α (refineAt P α s a) := by
  induction s generalizing a with
  | zero =>
    norm_num [magnify] at hb
    exact ⟨ha, by rw [refineAt]; linarith⟩
  | succ s ih =>
    have h := zero_le_one.trans (mag_one s)
    have hq := mul_nonneg h ha
    rw [mag_step,mul_assoc] at hb
    rw [refineAt]
    dsimp only
    split
    · rename_i hh
      exact ih _ (hq.trans hh) (hb.trans (mul_le_mul_of_nonneg_left hh h))
    · rename_i hh
      exact ih _ ha (le_of_not_gt fun he => hh (ok _ hq he.le))

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
