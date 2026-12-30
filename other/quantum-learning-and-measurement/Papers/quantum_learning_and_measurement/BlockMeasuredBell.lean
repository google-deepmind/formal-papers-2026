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

public import Papers.quantum_learning_and_measurement.BlockReadout
public import Papers.quantum_learning_and_measurement.BlockChoiExperiment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A physical normalized Choi test with the general event law

At each port the learner creates one maximally entangled pair by a
single-outcome local instrument. Apply a final finite POVM to its own
wires. This uses a single opened specimen.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  {N A T C : Type u} [Fintype N] [DecidableEq N]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype C] [DecidableEq C] [Nonempty C]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {p : Source B P → Set Ω → ℝ}
  {R : Type u} [Fintype R] [DecidableEq R]
  {root : Stage P PUnit.{u + 1}} {a : Pending P M} {ρ : Mat (B × P) → Mat (M × R)}

namespace Interaction

theorem local_iso (V : Matrix N R ℂ) (hv : Vᴴ * V = 1)
    (next : Interaction root r a k n (fun X => onRight M V * ρ X * (onRight M V)ᴴ) p) :
    Interaction root r a k n ρ p := by
  let μ : Measure PUnit.{v+1} := Measure.dirac PUnit.unit
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have h : Interaction root r a k n ρ (fun X s => ∫ _ : PUnit.{v+1}, p X s ∂μ) := by
    apply Interaction.branch (q := fun _ => p) (G := PUnit.{u+1}) μ (fun _ _ => V)
    · exact integrable_const _
    · simp [hv]
    · exact fun _ _ _ => integrable_const _
    · intro i
      simpa [instrument] using next
  simpa using h

theorem local_route (e : R ≃ N)
    (next : Interaction root r a k n
      (fun X => route (Equiv.prodCongr (Equiv.refl M) e) (ρ X)) p) :
    Interaction root r a k n ρ p := by
  apply local_iso (perm e) (perm_iso e)
  simpa only [right_perm, permute] using next

theorem supply (next : Interaction root r a k n (fun X => supplied A (ρ X)) p) :
    Interaction root r a k n ρ p :=
  local_iso (feed A R) (feed_iso A R) next

omit [Nonempty T] in
theorem bell_step {rest : Stage P ((T × A) × C)}
    (next : Interaction root r (.push rest .empty) k n (fun _ => stored ((T × A) × C)) p) :
    Interaction root r (.push (.more A C rest) .empty) k n (fun _ => stored T) p := by
  apply supply (A := A)
  apply earlier
  apply local_route (Equiv.prodComm C (T × A))
  simpa only [stored_turn] using next

theorem bell_sequence (pre : Earlier T) (rest : Stage P T)
    (next : Interaction root r (.push rest .empty) k n (fun _ => stored T) p) :
    Interaction root r (.push (pre.prepend rest) .empty) k n
      (fun _ => stored PUnit.{u+1}) p := by
  induction pre with
  | nil => exact next
  | turn prev A C ih =>
    rw [Earlier.prepend]
    exact ih _ (bell_step next)

end Interaction

variable [Fintype Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]

theorem Earlier.measured_bell (pre : Earlier T) (F : Ω → Mat (B × T × A))
    (hp : ∀ y, 0 ≤ F y) (ht : ∑ y, F y = 1) :
    Interactive (pre.start A) 1 1 (fun X s =>
      ∑ y, s.indicator (fun _ => choiReadout F X.val y) y) := by
  refine ⟨PUnit.{u+1}, inferInstance, inferInstance, bell PUnit.{u+1}, bell_positive _,
      bell_trace _, ?_⟩
  apply Interaction.fresh (by simp [Pending.count])
  have hstart : route (startRegister PUnit.{u+1} PUnit.{u+1}) (bell PUnit.{u+1}) =
      stored PUnit.{u+1} := by
    ext ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
    rfl
  simp_rw [hstart]
  apply Interaction.bell_sequence pre (.last A (Equiv.refl _))
  apply Interaction.supply (A := A)
  apply Interaction.last
  simp_rw [stored_last]
  have he (X : Source B (T × A)) (y : Ω) : choiReadout F X.val y =
      (Matrix.trace (onRight PUnit.{u+1} (F y) * onRight PUnit.{u+1} (normalized X.val))).re := by
    rw [single_trace]
    rfl
  simp_rw [he]
  exact .readout _ hp ht

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
