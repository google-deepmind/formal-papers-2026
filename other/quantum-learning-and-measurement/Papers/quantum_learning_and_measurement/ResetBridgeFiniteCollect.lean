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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteFollow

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

lemma possible (L : Readout (B × T × A) t Ω) (pre : Earlier T) : Nonempty Ω := by
  by_contra! h
  have he := L.prob_total (pre.of_device (device_one (B := B) (P := T × A))).state
  simp at he

theorem collect (L : Readout (B × T × A) t Ω) (pre : Earlier T)
    (ht : t ≤ R) (hk : k ≤ t)
    (u : Ω → Source B (T × A) → Set I → ℝ)
    (hu : ∀ y, Interactive (pre.start A) R n (u y)) :
    Interaction (pre.start A) R .empty k (n + (t - k))
      (fun X => onRight PUnit (Block.Learn.copies k (normalized X)))
      (fun X s => ∑ y, L.prob (normalized X.val) y * u y X s) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self, add_zero]
    let : MeasurableSpace Ω := ⊤
    have : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
    have := possible L pre
    have h := measureNext (pending := .empty) (k := t)
      (ρ := fun X => onRight PUnit (Block.Learn.copies t (normalized X)))
      L.effect L.positive L.total u hu
    simp only [single_trace] at h
    exact h
  | of_succ k hk ih =>
    rw [show n + (t - k) = n + (t - (k+1)) + 1 by omega]
    apply storeOne (fun X => Block.Learn.copies k (normalized X)) pre (by omega)
    apply Interaction.local_route (Fin.consEquiv (fun _ : Fin (k+1) => B × T × A))
    simpa only [add_register] using ih

theorem gather (L : Readout (B × T × A) t Ω) (pre : Earlier T)
    (ht : t ≤ R) (u : Ω → Source B (T × A) → Set I → ℝ)
    (hu : ∀ y, Interactive (pre.start A) R n (u y)) :
    Interactive (pre.start A) R (n + t)
      (fun X s => ∑ y, L.prob (normalized X.val) y * u y X s) := by
  refine ⟨PUnit, inferInstance, inferInstance, bell PUnit, bell_positive _, bell_trace _, ?_⟩
  apply Interaction.local_route (Equiv.ofUnique PUnit (Fin 0 → B × T × A))
  have he : (fun _ : Mat (B × T × A) =>
      route (Equiv.prodCongr (Equiv.refl _) (Equiv.ofUnique PUnit
        (Fin 0 → B × T × A))) (bell PUnit)) =
      (fun X => onRight PUnit (Block.Learn.copies 0 (normalized X))) :=
    funext fun X => empty_register (normalized X)
  rw [he]
  exact collect L pre ht (Nat.zero_le _) u hu

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
