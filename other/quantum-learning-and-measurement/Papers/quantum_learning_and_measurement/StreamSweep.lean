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

public import Papers.quantum_learning_and_measurement.StreamBinary
public import Papers.quantum_learning_and_measurement.StreamWords

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single qubit between independent devices of different types
-/

noncomputable section
namespace QuantumLearning.CombFactor.Network
open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate

variable {M : ℕ} {E : Fin M → Type} [∀ t, Fintype (E t)] {A : ∀ t, Bool → E t → ℂ}

/-- Order from the highest numbered site to the lowest. -/
def sweep : {m : ℕ} → (Fin m → Qub → Qub) → Qub
  | 0,_ => fringe 1
  | _+1,F => F 0 (sweep (fun i => F i.succ))

theorem sweep_eq (ha : ∀ t, UnitArms (A t)) :
    sweep (fun t => applyControl (A t)) =
      fringe (∏ t, overlapEntry (A t) false true) := by
  induction M with
  | zero => simp [sweep]
  | succ m ih =>
    rw [sweep,ih (E := fun i => E i.succ) (A := fun i => A i.succ)
      (fun i => ha i.succ),control_step (ha 0),Fin.prod_univ_succ]

/-- `serial` is given by `(trace (phaseEffect u * sweep (fun t => applyControl (A t)))).re`. -/
def serial (A : ∀ t, Bool → E t → ℂ) (u : ℂ) : ℝ :=
  (trace (phaseEffect u * sweep (fun t => applyControl (A t)))).re

/-- `simultaneous` is given by `(evenProb A (axes hm u)).re`. -/
def simultaneous (A : ∀ t, Bool → E t → ℂ) (u : ℂ) (hm : 1 ≤ M) : ℝ :=
  (evenProb A (axes hm u)).re

theorem equal_readouts (ha : ∀ t, UnitArms (A t)) (u : ℂ) (hm : 1 ≤ M) :
    simultaneous A u hm = serial A u := by
  rw [simultaneous,evenProb_eq ha hm,axes_prod,serial,sweep_eq ha,phaseEffect_prob]

variable {P : Fin M → List Port} {a b : ∀ t, Arm (P t)} {c : ∀ t, Circuit (P t)}
  {z : Fin M → ℂ} {Z : ∀ t, Sq (P t) ℂ}

/-- `siteArms` is given by `fun t => branchPair (a t) (b t) (c t) (z t)`. -/
def siteArms (a b : ∀ t, Arm (P t)) (c : ∀ t, Circuit (P t)) (z : Fin M → ℂ) :=
  fun t => branchPair (a t) (b t) (c t) (z t)

theorem serial_eq (he : ∀ t, (a t).wiresᴴ * (b t).wires = (outputDim (P t) : ℂ) • Z t)
    (hc : ∀ t, (c t).ValidAt (z t)) (u : ℂ) :
    serial (siteArms a b c z) u = Phase.Stream.phaseBit (n:=fun t => history (P t))
      u (fun t => (c t).scaled (z t)) Z := by
  have hu : ∀ t, UnitArms (siteArms a b c z t) :=
    fun t => branchUnit _ _ (hc t)
  rw [serial,sweep_eq hu,phaseEffect_prob]
  unfold siteArms Phase.Stream.phaseBit
  simp_rw [branchOverlap, fun t => Arm.coherence (he t)]
  simp


/-- One choice per laboratory works for all purifications of each promise. -/
theorem uniform_eighth {X Y : ∀ i, Sq (P i) ℂ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0) (hm : 1 ≤ M)
    (hx : ∀ i, Phase.proc (portSpace (P i)) (X i))
    (hy : ∀ i, Phase.proc (portSpace (P i)) (Y i)) :
    ∃ (a b : ∀ t, Arm (P t)) (u : ℂ), u * conj u = 1 ∧
      (∀ t, axes hm u t * conj (axes hm u t) = 1) ∧
      ∀ (c₀ c₁ : ∀ t, Circuit (P t)) (z₀ z₁ : Fin M → ℂ),
        (∀ t, (c₀ t).ValidAt (z₀ t)) → (∀ t, (c₁ t).ValidAt (z₁ t)) →
        (∀ t, (c₀ t).scaled (z₀ t) = X t) → (∀ t, (c₁ t).scaled (z₁ t) = Y t) →
        Phase.Stream.tAll (n := fun t => history (P t)) (fun t => portSpace (P t)) X Y / 8 ≤
          |serial (siteArms a b c₁ z₁) u - serial (siteArms a b c₀ z₀) u| ∧
        Phase.Stream.tAll (n := fun t => history (P t)) (fun t => portSpace (P t)) X Y / 8 ≤
          |simultaneous (siteArms a b c₁ z₁) u hm - simultaneous (siteArms a b c₀ z₀) u hm| := by
  let _ : ∀ t, Nonempty (history (P t)) := fun t => history_nonempty _ (ha t) (ho t)
  obtain ⟨Z,u,hz,hu,hgap⟩ :=
    Phase.Stream.bit_eighth (n := fun t => history (P t)) (fun t => portSpace_traceless (P t)) hx hy
  choose a b he using fun i => arms_realized (ha i) (ho i) (hz i)
  refine ⟨a,b,u,hu,axes_unit hm hu,?_⟩
  intro c₀ c₁ z₀ z₁ hc₀ hc₁ hx₀ hx₁
  have u₀ : ∀ t, UnitArms (siteArms a b c₀ z₀ t) := fun t => branchUnit _ _ (hc₀ t)
  have u₁ : ∀ t, UnitArms (siteArms a b c₁ z₁ t) := fun t => branchUnit _ _ (hc₁ t)
  rw [equal_readouts u₀,equal_readouts u₁,and_self,serial_eq he hc₁,serial_eq he hc₀]
  rw [show (fun t => (c₀ t).scaled (z₀ t)) = X from funext hx₀,
      show (fun t => (c₁ t).scaled (z₁ t)) = Y from funext hx₁]
  exact hgap

end QuantumLearning.CombFactor.Network



end

end Papers.quantum_learning_and_measurement
