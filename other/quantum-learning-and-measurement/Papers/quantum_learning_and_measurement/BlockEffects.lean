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

public import Papers.quantum_learning_and_measurement.BlockTesterOrder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive normalized testers

The total effect is normalized on every Choi matrix obeying the full
turn-by-turn trace constraints. Normalized Choi tests belong to this class,
and their implementation on the hard family is a legal port tree.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {Ω : Type v} [Fintype Ω] {pre : Earlier T}
  {E F X Y : Mat (B × T × A)}

/-- `Budget` is given by `∀ X, pre.Deterministic X → pair W X = 1`. -/
def Budget (pre : Earlier T) (W : Mat (B × T × A)) : Prop :=
  ∀ X, pre.Deterministic X → pair W X = 1

/-- `Effects` is given by `(∀ y, 0 ≤ f y) ∧ Budget pre (∑ y, f y)`. -/
def Effects (pre : Earlier T) (f : Ω → Mat (B × T × A)) : Prop :=
  (∀ y, 0 ≤ f y) ∧ Budget pre (∑ y, f y)

/-- `Binary` is given by `0 ≤ E ∧ 0 ≤ F ∧ Budget pre (E + F)`. -/
def Binary (pre : Earlier T) (E F : Mat (B × T × A)) : Prop :=
  0 ≤ E ∧ 0 ≤ F ∧ Budget pre (E + F)

omit [DecidableEq B] in
theorem Budget.trace (h : Budget pre E) : (Matrix.trace E).re = 1 := by
  classical
  have hx : Device (1 : Mat (B × T × A)) := ⟨zero_le_one, traceOut_one⟩
  have hh := h 1 (pre.of_device hx)
  rwa [pair, mul_one] at hh

theorem Binary.bounded (h : Binary pre E F) :
    E + F ≤ 1 := trace_le_one (add_nonneg h.1 h.2.1) h.2.2.trace.le

omit [DecidableEq B] in
theorem Binary.pair_sum (h : Binary pre E F) (hx : pre.Deterministic X) :
    pair E X + pair F X = 1 := by
  classical
  rw [pair, pair, ← Complex.add_re, ← trace_add, ← add_mul]
  exact h.2.2 X hx

omit [DecidableEq B] in
theorem Effects.law {f : Ω → Mat (B × T × A)} (h : Effects pre f)
    (hx : pre.Deterministic X) :
    (∀ y, 0 ≤ pair (f y) X) ∧ ∑ y, pair (f y) X = 1 := by
  classical
  refine ⟨fun y => (Complex.nonneg_iff.mp (Registers.trace_positive (h.1 y) hx.1)).1, ?_⟩
  unfold pair
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
  exact h.2 X hx

omit [DecidableEq B] in
theorem Binary.bool_iff :
    Binary pre E F ↔ Effects pre (fun b : Bool => if b then E else F) := by
  simp [Binary, Effects]
  tauto

theorem bell_pair {D : Type*} [Fintype D] (E X : Mat D) :
    pair (normalized E) X = pair E (normalized X) := by
  rw [pair, pair, normalized, normalized, smul_mul_assoc, mul_smul_comm]

theorem bell_binary [Nonempty A] [Nonempty B] (pre : Earlier T) (he : 0 ≤ E) (hf : 0 ≤ F) (ht : E +
    F = 1) :
    Binary pre (normalized E) (normalized F) := by
  refine ⟨((Matrix.nonneg_iff_posSemidef.mp he).smul (invCard_nonneg _)).nonneg,
    ((Matrix.nonneg_iff_posSemidef.mp hf).smul (invCard_nonneg _)).nonneg, ?_⟩
  intro X hx
  have h : normalized E + normalized F = normalized (1 : Mat (B × T × A)) := by
    rw [normalized, normalized, ← smul_add, ht, normalized]
  rw [h, bell_pair, pair, one_mul, hx.state.2, Complex.one_re]

/-- The action on honest deterministic devices is implemented by the
independent-input experiment followed by the given POVM. -/
theorem bell_realized [Nonempty A] (pre : Earlier T) (f : Ω → Mat (B × T × A))
    (hf : ∀ y, 0 ≤ f y) (ht : ∑ y, f y = 1) :
    PortTree (pre.start A) 1 (fun X y => pair (normalized (f y)) X)
      (fun _ => 1) .empty 0 univ (fun _ => bell PUnit.{u+1}) := by
  simp_rw [bell_pair]
  exact pre.choi_experiment f hf ht

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
