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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredUnit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
open WordFamily StopHull StopTail
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq α] {T : Layout E}
variable {b : Block E} {child : Fin b.count → Layout E}
/-- `OnPrefixes` is given by `∀ Z : ∀ j, Mat (b.space j), (∀ j, proc (b.slice j) (Z j)) → ∑ i, ((M
i).effect * Stream.tensor (onWord (Tester.calls b.grid i) Z)).trace = 1`. -/
def OnPrefixes (b : Block E) (M : ∀ i, Report (b.rows i)) :=
  ∀ Z : ∀ j, Mat (b.space j), (∀ j, proc (b.slice j) (Z j)) →
    ∑ i, ((M i).effect * Stream.tensor (onWord (Tester.calls b.grid i) Z)).trace = 1

variable {A : Fin b.count → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation (b.rows i) (A i)} {M : ∀ i, Report (b.rows i)}

theorem prefix_iff (he : ∀ i, (C i).pull 1 = (M i).effect) :
    Prefix b.grid b.slice C ↔ OnPrefixes b M := by
  unfold Prefix OnPrefixes outputAt
  simp only [Operation.trace_push,he]

theorem source_pos (i : Fin b.count) (x : E) : (source b i x).PosSemidef :=
  Stream.tensor_psd (fun j => (Unitary.physical ((b.gates j).unitary x)).1)

variable [DecidableEq β]

theorem compress (M : Report β) {G : M.events.X → Ω → E → ℝ}
    (hm : M.Measurable G) (hx : ∀ x, (X x).PosSemidef) (hy : ∀ x, (Y x).PosSemidef)
    (h : ∀ i, M.events.good i → Archive Ω T (fun x => X x ⊗ₖ M.output Y i x) (G i)) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (D : Operation β B),
      D.pull 1 = M.effect ∧ Archive Ω T (fun x => X x ⊗ₖ D.push (Y x)) (M.expected G) := by
  refine M.compress (R:=@Archive E _ _ Ω _ T) (fun hc h => .process hc h)
    (fun h k _ => scale h k) hm hx (responses_fg T ((coordinates_fg X).mul (coordinates_fg Y)))
    ?_ ?_ h
  · exact fun i hi => response (h i hi) ((contains X).tensor ((contains Y).push (M.map i)))
  · exact fun i hi => distribution (h i hi)
      (fun x => (hx x).kronecker ((M.map i).push_psd (hy x)))

theorem step {G : ∀ i, (M i).events.X → Ω → E → ℝ}
    (hp : OnPrefixes b M) (hm : ∀ i, (M i).Measurable (G i))
    (hx : ∀ x, (X x).PosSemidef)
    (h : ∀ i j, (M i).events.good j →
      Archive Ω (child i) (fun x => X x ⊗ₖ (M i).output (source b i) j x) (G i j)) :
    Archive Ω (.node b child) X (marginal (fun i => (M i).expected (G i))) := by
  choose B f d D he hh using fun i =>
    compress (M i) (hm i) hx (source_pos i) (h i)
  exact .step ((prefix_iff he).mpr hp) hh

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
