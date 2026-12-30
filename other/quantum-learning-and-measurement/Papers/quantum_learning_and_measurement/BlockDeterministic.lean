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

public import Papers.quantum_learning_and_measurement.BlockChoiExperiment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Deterministic normalized Choi matrices for arbitrary turn sequences

The earlier port constraint traces out the rightmost output. The final
output is written first, matching the existing last-channel action.
The identity strategy satisfies each earlier constraint. Any admissible
last channel completes it to a full deterministic process.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u

namespace Last

open Lower

variable {T A B R : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype R] [DecidableEq R]

/-- Partial trace on the trailing factor. -/
def discard (X : Mat (T × B)) : Mat T :=
  Matrix.of fun t s => ∑ b, X (t, b) (s, b)

omit [Nonempty T] [Nonempty B] [Fintype T] in
theorem discard_one :
    discard (1 : Mat (T × B)) = (Fintype.card B : ℂ) • (1 : Mat T) := by
  ext t s
  simp [discard, Matrix.one_apply]

omit [Nonempty T] [Nonempty B] [DecidableEq T] [DecidableEq B] in
theorem trace_discard (X : Mat (T × B)) :
    Matrix.trace (discard X) = Matrix.trace X := by
  simp only [discard, Matrix.trace, Matrix.diag_apply, of_apply, Fintype.sum_prod_type]

namespace Earlier

/-- Recursive Choi equations through all earlier turns. -/
def Valid : {T : Type u} → [Fintype T] → [DecidableEq T] → [Nonempty T] →
    Earlier T → Mat T → Prop
  | _, _, _, _, .nil, X => X = 1
  | _, _, _, _, @Earlier.turn _ _ _ _ pre A B _ _ _ _ _ _, X =>
    0 ≤ X ∧ ∃ W, pre.Valid W ∧
      discard X = (Fintype.card B : ℂ) • (W ⊗ₖ (1 : Mat A))

theorem valid_one (pre : Earlier T) : pre.Valid 1 := by
  induction pre with
  | nil => rfl
  | turn prev A B ih =>
    rw [Valid]
    exact ⟨zero_le_one, 1, ih, by rw [discard_one, one_kronecker_one]⟩

theorem Valid.trace {pre : Earlier T} {W : Mat T} (h : pre.Valid W) :
    Matrix.trace W = (Fintype.card T : ℂ) := by
  induction pre with
  | nil =>
    rw [Valid] at h
    rw [h, trace_one]
  | turn prev A B ih =>
    rw [Valid] at h
    obtain ⟨_, Z, hz, he⟩ := h
    rw [← trace_discard W, he, trace_smul, smul_eq_mul, trace_kronecker, ih hz,
      trace_one, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_comm]

/-- The last input A is paired with the entire earlier port product T. -/
def Deterministic (pre : Earlier T) (X : Mat (B × T × A)) : Prop :=
  0 ≤ X ∧ ∃ W, pre.Valid W ∧
    traceOut X = (Fintype.card B : ℂ) • (W ⊗ₖ (1 : Mat A))

omit [Nonempty B] [Nonempty A] [DecidableEq B] [Fintype A] in
theorem of_device (pre : Earlier T) {X : Mat (B × T × A)} (hx : Device X) :
    pre.Deterministic X :=
  ⟨hx.1, 1, pre.valid_one, by rw [hx.2, one_kronecker_one]⟩

omit [Nonempty B] [Nonempty A] [DecidableEq B] in
theorem Deterministic.trace {pre : Earlier T} {X : Mat (B × T × A)}
    (h : pre.Deterministic X) : Matrix.trace X = (Fintype.card (B × T × A) : ℂ) := by
  obtain ⟨_, W, hw, he⟩ := h
  rw [← traceOut_trace X, he, trace_smul, smul_eq_mul, trace_kronecker, hw.trace,
    trace_one, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]

omit [DecidableEq B] in
theorem Deterministic.state {pre : Earlier T} {X : Mat (B × T × A)}
    (h : pre.Deterministic X) :
    0 ≤ normalized X ∧ Matrix.trace (normalized X) = 1 := by
  constructor
  · exact ((Matrix.nonneg_iff_posSemidef.mp h.1).smul (invCard_nonneg _)).nonneg
  · rw [normalized, trace_smul, h.trace, smul_eq_mul, invCard]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

end Earlier
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
