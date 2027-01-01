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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorScheme

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}

open Real
variable {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ}
  {C : Criterion (B × P)} {Y : Ω → Mat (B × P)}

/-- `SucceedsAt` is given by `∃ S : Finset Ω, 1/2 + γ ≤ ∑ y ∈ S, p₀ y ∧ ∀ y ∈ S, P y`. -/
def SucceedsAt (p₀ : Ω → ℝ) (γ : ℝ) (P : Ω → Prop) : Prop :=
  ∃ S : Finset Ω, 1/2 + γ ≤ ∑ y ∈ S, p₀ y ∧ ∀ y ∈ S, P y

theorem survey (h : Survey B P r p c) (hb : 2 ≤ Fintype.card B) (hn : ∀ y, c y ≤ n)
    (he : 0 < ε) (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ)
    (hc : ∀ X, Device X → SucceedsAt (p X) γ (fun y => C.gap X (Y y) ≤ ε)) :
    (Fintype.card (B × P) : ℝ)^2 < factor γ * n * ε^2 ∧
    (Fintype.card (B × P) : ℝ)^3 < 12 * factor γ * n * √r * ε^2 := by
  obtain ⟨w,hw,hmatch⟩ := h.realize
  refine scheme_expected hw hb (Nat.cast_nonneg n) ?_ he he' hγ (C := C) (Y := Y) ?_
  · intro H ha
    obtain ⟨e,_,ht⟩ := hw.experiment H ha (Coordinates.canonical _)
    rw [← ht.base]
    exact e.mean_le hn
  · intro H ha
    rw [hmatch H ha]
    exact hc _ (valid _ H ha)

theorem combine {D : ℝ} (hr : 1 ≤ r) (hn : 0 ≤ N)
    (he : 0 < ε) (hγ : 0 < γ)
    (h : D ^ 2 ≤ factor γ * N * ε ^ 2 ∧ D ^ 3 ≤ 12 * factor γ * N * √r * ε ^ 2) :
    max (D^2) (D^3 / √r) / (12 * factor γ * ε^2) ≤ N := by
  have hp := factor_pos hγ
  have ht : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [div_le_iff₀ (by positivity),max_le_iff,div_le_iff₀ (by positivity)]
  constructor
  · have hy : 0 ≤ factor γ * N * ε^2 := by positivity
    linarith only [h.1,hy]
  · exact h.2.trans_eq (by ring)

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
