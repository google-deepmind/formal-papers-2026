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

public import Papers.quantum_learning_and_measurement.ResetBridgePortBasis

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

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

open Testing.State

omit [Nonempty n] [DecidableEq n] in
lemma process_scale (X : Mat n) :
    process X = (Fintype.card n:ℂ) • X := by
  rw [process]

lemma scale_atom (i : n) :
    (((Fintype.card n:ℝ)⁻¹ • atom i i) * process (atom i i)).trace = 1 := by
  rw [process_scale,Matrix.smul_mul,Matrix.mul_smul,atom_mul,trace_smul,trace_smul,atom_trace,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul,mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

omit [Nonempty n] in
lemma scale_other {i j : n} (h : i ≠ j) :
    (((Fintype.card n:ℝ)⁻¹ • atom i i) * process (atom j j)).trace = 0 := by
  rw [process_scale,Matrix.smul_mul,Matrix.mul_smul,atom_zero _ _ _ _ h,smul_zero,smul_zero,
      trace_zero]

theorem state_flag (h : 1 < Fintype.card n) : ∃ A B, Flag (Fit.states n) A B := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp h
  let r := (Fintype.card n:ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨_,_,process_valid (atom_psd i) (atom_trace i),
    process_valid (atom_psd j) (atom_trace j),⟨_,_,(atom_psd i).smul hr,
      uniform_tester (proper n),?_,scale_atom i,scale_other hij⟩⟩
  rw [Matrix.le_iff,← smul_sub]
  exact (atom_complement i).smul hr

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
