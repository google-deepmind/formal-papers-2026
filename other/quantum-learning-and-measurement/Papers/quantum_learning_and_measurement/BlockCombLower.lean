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

public import Papers.quantum_learning_and_measurement.BlockMetric
public import Papers.quantum_learning_and_measurement.BlockPortConverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strategy-distance lower bound

A calibration rule is only analyzed on the explicitly constructed family
of processes. The success criterion quantifies over all deterministic Choi
matrices satisfying the recursive constraints. For the converse it suffices
to keep the physically realized binary Choi tests.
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
  {Y : Ω → Mat (B × T × A)}

/-- `Earlier.StrategySuccess` is given by `∀ X, pre.Deterministic X → Succeeds (p X) (fun y =>
pre.dist X (Y y) ≤ ε)`. -/
def Earlier.StrategySuccess (pre : Earlier T) (p : Mat (B × T × A) → Ω → ℝ)
    (Y : Ω → Mat (B × T × A)) (ε : ℝ) : Prop :=
  ∀ X, pre.Deterministic X → Succeeds (p X) (fun y => pre.dist X (Y y) ≤ ε)

omit [Fintype Ω] in
theorem Earlier.StrategySuccess.binary (h : pre.StrategySuccess p Y ε) :
    pre.Successful p Y ε := by
  intro X hx
  apply (h X (pre.of_device hx)).mono
  intro y hy E F he hf ht
  have h₀ := ((bell_binary pre he hf ht).le (X - Y y)).trans hy
  rw [bell_pair, bell_pair] at h₀
  have hh : normalized (X - Y y) = normalized X - normalized (Y y) := by
    rw [normalized, smul_sub, normalized, normalized]
  rw [hh, pair_sub, pair_sub] at h₀
  rwa [pre.output]

omit [Fintype Ω] in
theorem Earlier.StrategySuccess.trace (h : pre.StrategySuccess p Y ε)
    (hv : ∀ y, pre.Deterministic (Y y)) :
    pre.TraceSuccess p (fun y => normalized (Y y)) ε :=
  h.binary.trace fun y => (hv y).1.isSelfAdjoint

namespace Network

/-- Uniform strategy-distance accuracy implies both sample lower bounds.
The matrix estimates need not themselves satisfy the causal constraints. -/
theorem strategy (h : Network B (pre.start A) r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℕ} (hc : ∀ y, c y ≤ N) (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : pre.StrategySuccess p Y ε) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    D ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 :=
  h.testing_lower hb hc he he' hs.binary

/-- The expected-budget variant for valid reported strategies. -/
theorem strategy_expected (h : Network B (pre.start A) r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℝ} (hc : ∀ X, pre.Deterministic X → ∑ y, p X y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : pre.StrategySuccess p Y ε) (hv : ∀ y, pre.Deterministic (Y y)) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    D ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 :=
  h.trace_expected hb (fun X hx => hc X (pre.of_device hx)) he he' (hs.trace hv)

end Network
end Last


end QuantumLearning.Block



end

end Papers.quantum_learning_and_measurement
