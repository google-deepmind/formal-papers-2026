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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsStrategy

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
theorem finite (h : Lab flex Ω B X P) : Strategy flex Ω B X P := by
  induction h with
  | finish _ hh => exact .finish _ hh
  | @process α I _ _ _ A _ _ C t X Q hc _ ih =>
    let _ : MeasurableSpace I := ⊤
    let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    rw [marginal_count]
    exact .process (count_branch hc) (good:=fun _ => True) (Filter.Eventually.of_forall fun _ =>
        trivial)
      (fun _ _ => Integrable.of_finite.aestronglyMeasurable) (fun i _ => ih i)
  | @step α _ _ n G β _ _ B X Q p ha _ ih =>
    have he : OnGrid G (fun i => Report.single (p.C i)) :=
      (prefix_grid (G:=G) (M:=fun i => Report.single (p.C i)) (C:=p.C)
        (fun i => (Report.single_effect (p.C i)).symm)).mp p.valid
    have h := Strategy.step (X:=X) p.active p.offset ha he
      (fun i => Report.single_measurable (p.C i) (Q i)) (fun i _ _ => ih i)
    simpa only [Report.single_expected] using h

/-- `Can` is given by `∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α), X.PosSemidef
∧ X.trace = 1 ∧ Strategy flex Ω B (fun _ => X) P`. -/
def Can (flex : Bool) (B : Multiset ℕ) (P : Ω → ℝ → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Strategy flex Ω B (fun _ => X) P

theorem can_iff : Can flex B P ↔ Performs flex B P := by
  constructor
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,reduction h fun _ => hx⟩
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,finite h⟩

theorem Can.model (h : Can flex B P) {k : ℕ} (hc : Cap B k) : Model P (rate flex k * energy B) :=
  (can_iff.mp h).model hc

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
