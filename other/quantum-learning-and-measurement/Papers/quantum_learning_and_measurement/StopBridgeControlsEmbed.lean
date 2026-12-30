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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsDiscrete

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
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
variable {Q : Event → ℝ → ℝ}

variable {H : Ω → Mat α} {g : Ω → ℝ}
open scoped Classical in
theorem embed (h : Lab flex Ω B X P) (g : Ω → ℝ) :
    Readout flex B X (record P g) := by
  induction h with
  | finish X hh =>
    rw [record_finish X hh]
    exact .finish _ _
  | @process α I _ _ _ A _ _ C t X R hc _ ih =>
    let _ : MeasurableSpace I := ⊤
    let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    rw [record_merge,marginal_count]
    exact .process (count_branch hc) (good:=fun _ => True) (Filter.Eventually.of_forall fun _ =>
        trivial)
      (fun _ _ => Integrable.of_finite.aestronglyMeasurable) (fun i _ => ih i)
  | @step α _ _ n G β _ _ B X R p ha _ ih =>
    have he : OnGrid G (fun i => Report.single (p.C i)) :=
      (prefix_grid (G:=G) (M:=fun i => Report.single (p.C i)) (C:=p.C)
        (fun i => (Report.single_effect (p.C i)).symm)).mp p.valid
    have h := Readout.step (X:=X) p.active p.offset ha he
      (fun i => Report.single_measurable (p.C i) (record (R i) g)) (fun i _ _ => ih i)
    simpa only [Report.single_expected,record_merge] using h

open scoped Classical in
/-- `atomic` is given by `∑ i, ENNReal.ofReal (P i x) • Measure.dirac (g i)`. -/
def atomic (P : Ω → ℝ → ℝ) (g : Ω → ℝ) (x : ℝ) :=
  ∑ i, ENNReal.ofReal (P i x) • Measure.dirac (g i)

open scoped Classical in
theorem measure_atomic (h : Laws (record P g)) (hp : ∀ y x, 0 ≤ P y x) :
    h.measure = atomic P g := by
  funext x
  ext s hs
  rw [h.measure_eq x ⟨s,hs⟩]
  simp only [record,atomic,FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (by
    intro i _
    split
    · exact hp i x
    · exact le_rfl)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : g i ∈ s <;> simp [hi,Measure.dirac_apply]

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
