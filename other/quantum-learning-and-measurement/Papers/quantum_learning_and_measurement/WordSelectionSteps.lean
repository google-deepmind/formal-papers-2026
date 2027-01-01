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

public import Papers.quantum_learning_and_measurement.WordSelectionInitialize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common query bound for the two tasks
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {Ω : Type} {m s : ℕ}

/-- `stretch` is given by `(513 / 512 : ℝ)^(2^s)`. -/
def stretch (s : ℕ) : ℝ := (513 / 512 : ℝ)^(2^s)
/-- `steps` is given by `Nat.clog 2 (512 * Nat.clog 2 (2+6*m))`. -/
def steps (m : ℕ) : ℕ := Nat.clog 2 (512 * Nat.clog 2 (2+6*m))

lemma stretch_succ (s : ℕ) : stretch (s+1) = stretch s * stretch s := by
  rw [stretch,stretch,pow_succ,pow_mul,sq]

lemma stretch_one (s : ℕ) : 1 ≤ stretch s :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 513/512)

lemma stretch_steps (m : ℕ) : 2+6*(m:ℝ) ≤ stretch (steps m) := by
  let k := Nat.clog 2 (2 + 6*m)
  have h : 2 + 6 * (m:ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast Nat.le_pow_clog (b:=2) (by decide) (2 + 6*m)
  have hg : (2:ℝ) ≤ (513 / 512:ℝ)^512 := by
    have hb := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1 / 512) 512
    norm_num at hb
    exact hb
  refine h.trans ((pow_le_pow_left₀ (by norm_num) hg k).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 513 / 512)
    (Nat.le_pow_clog (by decide) _)

lemma steps_binary (m : ℕ) : 1+6*(m:ℝ) ≤ factor (steps m) :=
  (show 1+6*(m:ℝ) ≤ 2+6*(m:ℝ) by linarith).trans
    ((stretch_steps m).trans (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (513:ℝ)/512 ≤ 129/128) _))

/-- Abbreviation for `ℝ → Option Ω`. -/
abbrev Query (Ω : Type) := ℝ → Option Ω

/-- `refineWord` has type `ℝ × Ω` in A common query bound for the two tasks. -/
def refineWord (ask : Query Ω) (s : ℕ) (v : ℝ × Ω) : ℝ × Ω :=
  let q := stretch s * v.1
  match ask q with
  | none => v
  | some w => (q,w)

/-- `search` in A common query bound for the two tasks. -/
def search (ask : Query Ω) : ℕ → ℝ × Ω → ℝ × Ω
  | 0, v => v
  | s+1, v => search ask s (refineWord ask s v)

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
