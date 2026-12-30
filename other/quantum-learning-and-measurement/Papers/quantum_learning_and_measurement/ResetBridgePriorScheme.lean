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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorStrategy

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
variable {p : Mat (Half B × P) → Ω → ℝ} {c : Ω → ℕ}
  {C : Criterion (B × P)} {Y : Ω → Mat (B × P)}

/-- `factor` is given by `9 * gain^2 * copies γ`. -/
def factor (γ : ℝ) := 9 * gain^2 * copies γ

theorem factor_pos (hγ : 0 < γ) : 0 < factor γ := by
  have hg := gain_pos
  have hk := copies_pos hγ
  unfold factor
  positivity

omit [Nonempty B] [Nonempty P] [DecidableEq B] [DecidableEq P] in
theorem two_d (B P : Type) [Fintype B] [Fintype P] :
    (2:ℝ) * Fintype.card (Half B × P) ≤ Fintype.card (B × P) := by
  norm_cast
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem joint_required (hb : 2 ≤ Fintype.card B)
    {q : Coordinates (Half B × P) κ}
    (hp : Regular q p (2 * Fintype.card (Half B × P) * N)) (hn : 0 ≤ N)
    (he : 0 < ε) (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ)
    (hc : Confident C (split P (halves B)) p Y ε γ) :
    (Fintype.card (B × P) : ℝ)^2 < factor γ * N * ε^2 := by
  let : Nonempty (Half B) := half_nonempty hb
  have ht := operational (doubles P (halves B)) hp (by positivity)
    (Last.dimension P hb) he he' hγ hc
  have hp' := factor_pos hγ
  have hu := mul_le_mul_of_nonneg_left (two_d B P)
    (show 0 ≤ factor γ * N * ε^2 by positivity)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (Fintype.card (B × P)) : (0:ℝ) ≤ _)
  unfold factor at *
  linarith only [ht,hu]

theorem scheme_expected (h : Scheme B P r p c) (hb : 2 ≤ Fintype.card B)
    (hn : 0 ≤ N) (hn' : ∀ H, Admissible H → ∑ y, p H y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ)
    (hc : Confident C (split P (halves B)) p Y ε γ) :
    (Fintype.card (B × P) : ℝ)^2 < factor γ * N * ε^2 ∧
    (Fintype.card (B × P) : ℝ)^3 < 12 * factor γ * N * √r * ε^2 := by
  let : Nonempty (Half B) := half_nonempty hb
  refine ⟨joint_required hb (h.coherent (Coordinates.canonical _) hn') hn he he' hγ hc, ?_⟩
  have ht := operational (doubles P (halves B)) (h.expected (Coordinates.canonical _) hn')
    (by positivity) (Last.dimension P hb) he he' hγ hc
  exact ht.trans_eq (by unfold factor; ring)

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
