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

public import Papers.quantum_learning_and_measurement.BlockTraceTests
public import Papers.quantum_learning_and_measurement.BlockSurvey

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Explicit finite-process converse for normalized trace norm

Take arbitrary earlier port dimensions, final input A and final output B.
The same unknown process is supplied afresh. Its earlier operations are
fixed isometries and its last operation is an arbitrary physical channel.
Success is required only for this subfamily. The estimate may be any
matrix-valued function of the recorded transcript.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {Ω : Type v} [Fintype Ω] {r : ℕ} {p : Mat (B × T × A) → Ω → ℝ}
  {c : Ω → ℕ} {ε : ℝ} {pre : Earlier T}

variable {Z : Ω → Mat (B × T × A)}

/-- `Earlier.TraceSuccess` is given by `∀ X, Device X → Succeeds (p X) fun y => traceNorm
(pre.test X - Z y) ≤ ε`. -/
def Earlier.TraceSuccess (pre : Earlier T) (p : Mat (B × T × A) → Ω → ℝ)
    (Z : Ω → Mat (B × T × A)) (ε : ℝ) : Prop :=
  ∀ X, Device X → Succeeds (p X) fun y => traceNorm (pre.test X - Z y) ≤ ε

theorem normalized_scale {D : Type*} [Fintype D] [Nonempty D] (Z : Mat D) :
    normalized ((Fintype.card D : ℂ) • Z) = Z := by
  rw [normalized, invCard, smul_smul, inv_mul_cancel₀
    (by exact_mod_cast Fintype.card_pos.ne'), one_smul]

omit [Fintype Ω] in
theorem Earlier.TraceSuccess.binary (h : pre.TraceSuccess p Z ε) :
    ∀ X, Device X → Succeeds (p X) (fun y =>
      BinaryClose X ((Fintype.card (B × T × A) : ℂ) • Z y) ε) := by
  intro X hx
  apply (h X hx).mono
  intro y hy
  rw [← close_normalized, normalized_scale, ← pre.output]
  exact traceNorm_close hy

omit [Fintype Ω] in
theorem Earlier.Successful.trace {Y : Ω → Mat (B × T × A)} (h : pre.Successful p Y ε)
    (hy : ∀ y, IsSelfAdjoint (Y y)) :
    pre.TraceSuccess p (fun y => normalized (Y y)) ε := by
  intro X hx
  apply (h X hx).mono
  intro y he
  have hs : IsSelfAdjoint (normalized (Y y)) :=
    IsSelfAdjoint.smul (invCard_nonneg _).isSelfAdjoint (hy y)
  exact (traceNorm_iff ((pre.output_state hx).1.isSelfAdjoint.sub hs)).mp he

namespace Survey

/-- Both sample obstructions for a general finite adaptive survey with
bounded expected charge. D is the product of all port dimensions. -/
theorem trace_expected (h : Survey B (T × A) r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℝ} (hc : ∀ X, Device X → ∑ y, p X y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : pre.TraceSuccess p Z ε) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    D ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 := by
  have hi := h.tradeoff_expected hb hc he he' hs.binary
  rw [pre.full_card A B] at hi
  exact hi

/-- Both obstructions for a pathwise budget. -/
theorem trace_lower (h : Survey B (T × A) r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℕ} (hc : ∀ y, c y ≤ N) (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : pre.TraceSuccess p Z ε) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    D ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 := by
  have hi := h.tradeoff hb hc he he' hs.binary
  rw [pre.full_card A B] at hi
  exact hi

/-- Uniform binary testing, as implied by a uniform interactive guarantee.
This does not require Hermitian estimates. -/
theorem testing_lower (h : Survey B (T × A) r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℕ} (hc : ∀ y, c y ≤ N) (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    {Y : Ω → Mat (B × T × A)} (hs : pre.Successful p Y ε) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    D ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 := by
  have ht (X : Mat (B × T × A)) (hx : Device X) :
      Succeeds (p X) (fun y => BinaryClose X (Y y) ε) := by
    apply (hs X hx).mono
    intro y hy
    rwa [pre.output, close_normalized] at hy
  have hi := h.tradeoff hb hc he he' ht
  rw [pre.full_card A B] at hi
  exact hi

end Survey
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
