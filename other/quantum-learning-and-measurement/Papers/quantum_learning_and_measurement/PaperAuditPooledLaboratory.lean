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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A circuit may choose its next device using every recorded outcome
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q : ℕ} {M : Type} [Fintype M] [DecidableEq M] {p : Law n}

/-- `observed` is given by `fun j x => if g = j then ∑ m, ‖ψ x m‖^2 else 0`. -/
def observed (ψ : State n M) (g : Answers n) : Law n :=
  fun j x => if g = j then ∑ m, ‖ψ x m‖^2 else 0

omit [DecidableEq M] in
lemma born (ψ : State n M) (g : Answers n) : observed ψ g = announce (gram ψ) g := by
  funext j x
  rw [observed,announce]
  split
  · rw [gram,Matrix.mul_apply,Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rfl

/-- A laboratory may use any finite-dimensional memory, purify every
discard, make arbitrary instruments and feed back all recorded outcomes.
In this upper bound it can also see the flag of each substituted call. -/
inductive Laboratory (n : ℕ) : (M : Type) → [Fintype M] → [DecidableEq M] →
    ℕ → State n M → Law n → Prop
  | finish {M : Type} [Fintype M] [DecidableEq M] (q : ℕ) (ψ : State n M)
      (g : Answers n) : Laboratory n M q ψ (observed ψ g)
  | update {M J : Type} [Fintype M] [DecidableEq M] [Fintype J] {L : J → Type}
      [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)] {q : ℕ} {ψ : State n M}
      {p : J → Law n} (V : ∀ j, Matrix M (L j) ℂ)
      (hv : Instrument V) (h : ∀ j, Laboratory n (L j) q (ψ * V j) (p j)) :
      Laboratory n M q ψ (∑ j, p j)
  | query {M Z : Type} [Fintype M] [DecidableEq M] [Fintype Z] [DecidableEq Z]
      {q : ℕ} {ψ : State n (D × M)} {p r : Law n} (i : Fin n)
      (W : Label → Matrix (D × M) Z ℂ) (hw : ∀ g, W g * (W g)ᴴ = 1)
      (ok : Laboratory n (D × M) q (applyGate i ψ) p)
      (bad : Laboratory n Z q (replace i ψ W) r) :
      Laboratory n (D × M) (q+1) ψ (mix p r)

theorem recorded {ψ : State n M} (h : Laboratory n M q ψ p) : Tree n q (gram ψ) p := by
  induction h with
  | finish q ψ g =>
    rw [born]
    exact Tree.stop (positive _) g
  | update V hv _ ih =>
    rw [← split_gram _ V hv]
    exact Tree.record ih
  | @query M Z _ _ _ _ q ψ p r i W hw _ _ h0 h1 =>
    have hs := label_only i ψ W hw
    rw [← gram_reduce] at hs ⊢
    rw [physical_call] at h0
    exact Tree.call i (block_positive ψ) (positive _) hs h0 h1

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
