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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsAdditive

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
theorem laws (h : Readout flex B X Q) (hx : ∀ x, (X x).PosSemidef) : Laws Q := by
  induction h with
  | finish X H => exact H.laws hx
  | @process α I _ _ _ ν _ good A _ _ C B X Q hn hg hm next ih =>
    have hp (i) (x) := (C i).push_psd (hx x)
    refine Laws.mix (hg.mono (fun i hi => ih i hi (hp i))) ?_
    intro s x
    have hq := hn.envelope (G:=fun i y => Q i (cell (event s) y)) hg
      (fun y => hm (cell (event s) y))
      (fun i hi => binned (next i hi) (hp i) (event s)) true x
    simpa only [cell_true] using hq
  | @step α _ _ n G B X M Q hn a ha hp hm next ih =>
    refine Laws.join fun i => ?_
    have hz (j) (x) := (hx x).kronecker (((M i).map j).push_psd (slots_pos a i x))
    refine Laws.mix ((M i).events.full.mono fun j hj => ih i j hj (hz j)) ?_
    intro s x
    have hq := MeasurablePolicy.Packet.envelope (C:=(M i).map)
      (Y:=slots G a i) (G:=fun j y => Q i j (cell (event s) y))
      (M i).integrable (M i).events.full (fun y => hm i (cell (event s) y))
      hx (fun j hj => binned (next i j hj) (hz j) (event s)) true x
    simpa only [cell_true] using hq

namespace Laws
/-- `measure` in the companion construction. -/
def measure (h : Laws Q) (x : ℝ) : Measure ℝ := Measure.ofMeasurable
  (fun s hs => ENNReal.ofReal (Q ⟨s,hs⟩ x))
  (by rw [h.empty x,ENNReal.ofReal_zero])
  (fun f hm hd => by
    have he := h.sum f hm hd x
    rw [← he.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => h.positive _ x) he.summable])

variable (h : Laws Q)
include h

theorem measure_eq (x : ℝ) (s : Event) :
    h.measure x s.val = ENNReal.ofReal (Q s x) :=
  Measure.ofMeasurable_apply _ s.prop

theorem real_eq (x : ℝ) (s : Event) :
    (h.measure x).real s.val = Q s x := by
  rw [Measure.real,h.measure_eq x s,ENNReal.toReal_ofReal (h.positive s x)]

theorem probability (x : ℝ) (ht : Q ⟨Set.univ, MeasurableSet.univ⟩ x = 1) :
    IsProbabilityMeasure (h.measure x) :=
  isProbabilityMeasure_iff_real.mpr ((h.real_eq _ ⟨_,MeasurableSet.univ⟩).trans ht)

end Laws

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
