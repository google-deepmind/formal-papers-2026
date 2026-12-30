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

public import Papers.quantum_learning_and_measurement.BlockPrefix
public import Papers.quantum_learning_and_measurement.BlockOperational
public import Papers.quantum_learning_and_measurement.BlockPositive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Binary tests on an actual multi-turn Choi experiment

For each candidate model it is enough to predict the two probabilities
of every binary POVM after the independent Bell-input experiment. Any
uniform interactive testing guarantee must in particular pass these tests.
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

variable {D Ω : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {ε : ℝ}

/-- `Close` is given by `∀ E F : Mat D, 0 ≤ E → 0 ≤ F → E + F = 1 → |pair E ρ - pair E σ| + |pair
F ρ - pair F σ| ≤ ε`. -/
def Close (ρ σ : Mat D) (ε : ℝ) : Prop :=
  ∀ E F : Mat D, 0 ≤ E → 0 ≤ F → E + F = 1 →
    |pair E ρ - pair E σ| + |pair F ρ - pair F σ| ≤ ε

omit [Nonempty D] in
theorem binary_law {ρ : Mat D} (hr : 0 ≤ ρ) (htr : Matrix.trace ρ = 1)
    {E F : Mat D} (he : 0 ≤ E) (hf : 0 ≤ F) (h : E + F = 1) :
    0 ≤ pair E ρ ∧ 0 ≤ pair F ρ ∧ pair E ρ + pair F ρ = 1 := by
  refine ⟨(Complex.nonneg_iff.mp (Registers.trace_positive he hr)).1,
    (Complex.nonneg_iff.mp (Registers.trace_positive hf hr)).1, ?_⟩
  rw [pair, pair, ← Complex.add_re, ← trace_add, ← add_mul, h, one_mul, htr, Complex.one_re]

omit [Nonempty D] [DecidableEq D] in
theorem born_normalized (E X : Mat D) :
    pair E (normalized X) = (Fintype.card D : ℝ)⁻¹ * pair E X := by
  rw [pair, normalized, invCard, mul_smul_comm, trace_smul, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, pair]

theorem close_normalized {X Y : Mat D} :
    Close (normalized X) (normalized Y) ε ↔ BinaryClose X Y ε := by
  have hn : 0 < (Fintype.card D : ℝ) := by positivity
  unfold Close BinaryClose
  simp only [born_normalized, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn),
    ← mul_add, inv_mul_le_iff₀ hn, pair_sub]

namespace Earlier

theorem law (pre : Earlier T) {X : Mat (B × T × A)} (hx : Device X)
    {E F : Mat (B × T × A)} (he : 0 ≤ E) (hf : 0 ≤ F) (h : E + F = 1) :
    0 ≤ pair E (pre.test X) ∧ 0 ≤ pair F (pre.test X) ∧
      pair E (pre.test X) + pair F (pre.test X) = 1 :=
  binary_law (pre.output_state hx).1 (pre.output_state hx).2 he hf h

/-- Uniform success on the strategies realized by the fixed earlier
isometries and an arbitrary trace-preserving last operation. -/
def Successful (pre : Earlier T) (p : Mat (B × T × A) → Ω → ℝ)
    (Y : Ω → Mat (B × T × A)) (ε : ℝ) : Prop :=
  ∀ X, Device X → Succeeds (p X) (fun y => Close (pre.test X) (normalized (Y y)) ε)

theorem Successful.signed {pre : Earlier T} {p : Mat (B × T × A) → Ω → ℝ}
    {Y : Ω → Mat (B × T × A)} (h : pre.Successful p Y ε) :
    let s := split (T × A) (halves B)
    Learns s (p ∘ s.base) Y ε := by
  intro s H ha
  apply (h (s.base H) (valid (halves B) H ha)).mono
  intro y hy
  rw [pre.output, close_normalized] at hy
  exact hy

end Earlier
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
