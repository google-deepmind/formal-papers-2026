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

public import Papers.quantum_learning_and_measurement.WordBinaryGrid

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Geometric bisection with a linear optimization routine
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {A : Type*}

/-- Fields of `Scheme` for geometric bisection with a linear optimization routine: `x`, `cost`,
`ask`, `nonneg`, `start`. -/
structure Scheme (A : Type*) where
  /-- `Scheme.x` has type `A → ℝ`. -/
  x : A → ℝ
  /-- `Scheme.cost` has type `A → ℝ`. -/
  cost : A → ℝ
  /-- `Scheme.ask` has type `ℝ → A`. -/
  ask : ℝ → A
  /-- `Scheme.nonneg` has type `∀ a, 0 ≤ cost a`. -/
  nonneg : ∀ a, 0 ≤ cost a
  /-- `Scheme.start` has type `0 ≤ x (ask 0)`. -/
  start : 0 ≤ x (ask 0)

variable (P : Scheme A)

/-- `Scheme.ratio` is given by `P.x a / (1 + P.cost a)`. -/
def Scheme.ratio (a : A) : ℝ := P.x a / (1 + P.cost a)

lemma Scheme.denom (a : A) : 0 < 1 + P.cost a := by linarith [P.nonneg a]

lemma Scheme.test (q : ℝ) (a : A) : q ≤ P.ratio a ↔ q ≤ P.x a - q * P.cost a := by
  rw [Scheme.ratio, le_div_iff₀ (P.denom a)]
  constructor <;> intro <;> linarith

/-- `factor` is given by `(129 / 128 : ℝ)^(2^s)`. -/
def factor (s : ℕ) : ℝ := (129 / 128 : ℝ)^(2^s)

lemma factor_ge (s : ℕ) : 1 ≤ factor s :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 129 / 128)

lemma factor_succ (s : ℕ) : factor (s+1) = factor s * factor s := by
  rw [factor, factor, pow_succ, pow_mul, sq]

/-- `Scheme.run` in geometric bisection with a linear optimization routine. -/
def Scheme.run : ℕ → A → A
  | 0, a => a
  | s+1, a =>
    let q := factor s * P.ratio a
    let b := P.ask q
    run s (if q ≤ P.ratio b then b else a)

/-- `Scheme.result` is given by `P.run s (P.ask 0)`. -/
def Scheme.result (s : ℕ) := P.run s (P.ask 0)

lemma Scheme.retain {R : ℝ}
    (ok : ∀ q : ℝ, 0 ≤ q → q ≤ R → q ≤ P.ratio (P.ask q)) (s : ℕ) (a : A)
    (ha : 0 ≤ P.ratio a) (hb : R ≤ factor s * P.ratio a) :
    0 ≤ P.ratio (P.run s a) ∧ 128 / 129 * R ≤ P.ratio (P.run s a) := by
  induction s generalizing a with
  | zero =>
    norm_num [factor] at hb
    exact ⟨ha, by rw [Scheme.run]; linarith⟩
  | succ s ih =>
    have hh : 0 ≤ factor s := zero_le_one.trans (factor_ge _)
    have hq := mul_nonneg hh ha
    rw [factor_succ, mul_assoc] at hb
    rw [Scheme.run]
    dsimp only
    split
    · rename_i h
      exact ih _ (hq.trans h) (hb.trans (mul_le_mul_of_nonneg_left h hh))
    · rename_i h
      exact ih a ha (le_of_not_gt fun he => h (ok _ hq he.le))

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
