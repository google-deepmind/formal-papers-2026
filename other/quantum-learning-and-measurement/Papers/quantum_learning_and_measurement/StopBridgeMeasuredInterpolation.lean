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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredProbe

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
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
/-- `constants` is given by `Submodule.span ℝ ({(1:E → ℝ)} : Set (E → ℝ))`. -/
def constants (E : Type) := Submodule.span ℝ ({(1:E → ℝ)} : Set (E → ℝ))

theorem constants_fg (E : Type) : (constants E).FG :=
  Submodule.fg_span (Set.finite_singleton _)

omit [Fintype α] [DecidableEq α] in
theorem constant (Z : Mat α) : Contains (constants E) (fun _ => Z) := by
  intro L
  exact Submodule.mem_span_singleton.mpr ⟨L Z,funext fun x => mul_one _⟩

theorem interpolate (hB : Model B Q) (hs : S.Finite)
    (h : ∀ (J : Type) [Fintype J] (u : J → E),
      ∃ Q, Declared.Physical B S Q ∧ ∀ j y, Q y (u j) = P y (u j)) :
    Declared.Physical B S P := by
  refine simultaneous (R:=fun Z => Declared.Physical B S Z)
    (along_fg hB.rank (constants_fg E) hs) ?_ h
  rintro _ ⟨_,_,_,Z,_,_,hz⟩
  exact response hz hB (constant Z)

theorem integrated (hB : Model B Q) (hs : S.Finite) :
    Reset.Reuse.Records.Archive B Set.univ S P ↔ Declared.Physical B S P := by
  refine ⟨fun h => interpolate hB hs ?_,fun h => from_finite h Set.univ⟩
  exact fun _ _ u => h.reduce u fun _ => Set.mem_univ _

theorem equivalent (hB : Model B Q) (hs : S.Finite) :
    Reset.Reuse.Records.Archive B Set.univ S P ↔ Realizable B S P :=
  (integrated hB hs).trans (realizable_iff hB hs).symm

end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
