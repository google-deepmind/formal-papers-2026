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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsResponse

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
/-- `OnGrid` is given by `∀ Z : ℕ → Mat Slot, (∀ j, proc Repeat.gate.slice (Z j)) → ∑ i, ((M
i).effect * Stream.tensor (onWord (Tester.calls G i) Z)).trace = 1`. -/
def OnGrid (G : Grid n) (M : ∀ i : Fin n, Report (Circle.entry G i)) :=
  ∀ Z : ℕ → Mat Slot, (∀ j, proc Repeat.gate.slice (Z j)) →
    ∑ i, ((M i).effect * Stream.tensor (onWord (Tester.calls G i) Z)).trace = 1

variable {M : ∀ i, Report (Circle.entry G i)}

theorem prefix_grid {C : ∀ i, Operation (Circle.entry G i) (β i)}
    (he : ∀ i, (C i).pull 1 = (M i).effect) :
    Prefix G (fun _ => Repeat.gate.slice) C ↔ OnGrid G M := by
  unfold Prefix OnGrid outputAt
  simp only [Operation.trace_push,he]

theorem compress {A : Type} [Fintype A] [DecidableEq A]
    {Y : ℝ → Mat A} (R : Report A) {Q : R.events.X → Ω → ℝ → ℝ}
    (hm : R.Measurable Q) (hx : ∀ x, (X x).PosSemidef) (hy : ∀ x, (Y x).PosSemidef)
    (h : ∀ i, R.events.good i → Lab flex Ω B (fun x => X x ⊗ₖ R.output Y i x) (Q i)) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (D : Operation A T),
      D.pull 1 = R.effect ∧ Lab flex Ω B (fun x => X x ⊗ₖ D.push (Y x)) (R.expected Q) := by
  refine R.compress (R:=@Lab flex Ω _ B) (fun hc h => .process hc h)
    (fun h k _ => scale h k) hm hx (rank B ((coordinates_fg X).mul (coordinates_fg Y)))
    ?_ ?_ h
  · exact fun i hi => response (h i hi) ((contains X).tensor ((contains Y).push (R.map i)))
  · exact fun i hi => distribution (h i hi)
      (fun x => (hx x).kronecker ((R.map i).push_psd (hy x)))

theorem step {Q : ∀ i, (M i).events.X → Ω → ℝ → ℝ}
    (hn : 0 < n) (a : ℝ) (ha : Circle.Allowed flex B G)
    (hp : OnGrid G M) (hm : ∀ i, (M i).Measurable (Q i))
    (hx : ∀ x, (X x).PosSemidef)
    (h : ∀ i j, (M i).events.good j →
      Lab flex Ω (B.erase (duration G i))
        (fun x => X x ⊗ₖ (M i).output (slots G a i) j x) (Q i j)) :
    Lab flex Ω B X (marginal (fun i => (M i).expected (Q i))) := by
  choose T f d D he hh using fun i =>
    compress (M i) (hm i) hx (slots_pos a i) (h i)
  exact .step ⟨hn,a,D,(prefix_grid he).mpr hp⟩ ha hh

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
