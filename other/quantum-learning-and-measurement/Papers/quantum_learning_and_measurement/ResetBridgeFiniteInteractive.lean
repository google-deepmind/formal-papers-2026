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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteCollect

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
open MeasureTheory Block.Learn
variable {I M D T' P G : Type} [Fintype M] [DecidableEq M]
  [Fintype D] [DecidableEq D] [Fintype T'] [DecidableEq T'] [Nonempty T']
  [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] [Nonempty G]
  [MeasurableSpace I] {root : Stage P PUnit} {pending : Pending P M}
  {ρ : Mat (B × P) → Mat (M × D)}
  {q : Source B P → Set I → ℝ} {t : ℕ}

omit [Nonempty T] [Nonempty A] [Nonempty B] in
lemma chance_cons (L : Readout (B × T × A) t Ω) (X : Mat (B × T × A))
    (U : (Fin (n + 1) → Ω) → Prop) :
    Block.Learn.chance (L.law X) U = ∑ y, L.prob (normalized X) y *
      Block.Learn.chance (L.law X) (fun w : Fin n → Ω => U (Fin.cons y w)) := by
  classical
  unfold Block.Learn.chance
  rw [Finset.sum_filter,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Ω)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (if U (Fin.cons y w) then L.law X (Fin.cons y w : Fin (n+1) → Ω) else 0) = _
  rw [mul_ite,mul_zero]
  simp only [Readout.law,iid,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem fixed_tree (L : Readout (B × T × A) t Ω) (pre : Earlier T)
    (ht : t ≤ R) (f : (Fin n → Ω) → I) :
    Interactive (pre.start A) R (n*t)
      (fun X s => Block.Learn.chance (L.law X.val) (fun w => f w ∈ s)) := by
  induction n with
  | zero =>
    classical
    refine ⟨PUnit, inferInstance, inferInstance, bell PUnit, bell_positive _, bell_trace _, ?_⟩
    have h : Interaction (B := B) (pre.start A) R .empty 0 (0*t)
        (fun _ => bell PUnit) (fun _ s =>
          s.indicator (fun _ => (Matrix.trace (bell PUnit)).re) (f default)) :=
      .emit (f default)
    simpa only [Block.Learn.chance,Finset.sum_filter,Fintype.sum_unique,Readout.law,iid,
      Finset.prod_of_isEmpty,Set.indicator,bell_trace,Complex.one_re] using h
  | succ n ih =>
    rw [Nat.succ_mul]
    simp_rw [chance_cons]
    exact gather L pre ht _ (fun y => ih (fun w => f (Fin.cons y w)))

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
