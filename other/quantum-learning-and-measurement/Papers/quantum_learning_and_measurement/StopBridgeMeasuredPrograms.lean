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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredProgram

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
omit [Fintype Ω] in
theorem closed {R : Family Ω E} (hr : Integrates R) : Closed R := by
  intro α J _ _ _ A _ _ C X G hc h
  let _ : MeasurableSpace J := ⊤
  let _ : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  rw [marginal_count]
  exact hr (count_branch hc) (good:=fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
    (fun _ _ => Integrable.of_finite.aestronglyMeasurable) (fun j _ => h j)

theorem Program.finite (h : Declared.Protocol B Ω S X P) : Program B Ω S X P := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | process hc _ ih => exact closed integrates hc ih
  | step i hy _ ih => exact .step i hy ih

/-- `Realizable` is given by `∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
X.PosSemidef ∧ X.trace = 1 ∧ Program B Ω S (fun _ => X) P`. -/
def Realizable (B : Declared.Blocks I E) (S : Set (List I)) (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Program B Ω S (fun _ => X) P

theorem realizable_iff (hB : Model B Q) (hs : S.Finite) :
    Realizable B S P ↔ Declared.Physical B S P := by
  constructor
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,h.reduce hB hs fun _ => hx⟩
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,Program.finite h⟩

theorem realizable_eq (hB : Model B Q) (hs : S.Finite) :
    (fun Ω _ => Realizable (Ω:=Ω) B S : Procedures E) = (fun Ω _ => Declared.Physical (Ω:=Ω) B S :
        Procedures E) := by
  funext Ω inst P
  exact propext (realizable_iff hB hs)

end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
