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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredPrograms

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
open QuantumLearning.StopBridge.Dyadic
variable {A : Type} [Fintype A] [DecidableEq A] {V : Submodule ℝ (Mat A)}
  {f : E → Mat A} {F : Set (List ℕ)} {n m : ℕ}
/-- `slots` is given by `copies n (f x)`. -/
def slots (f : E → Mat A) (n : ℕ) (x : E) := copies n (f x)

/-- `span` is given by `coordinates (slots f n)`. -/
def span (f : E → Mat A) (n : ℕ) := coordinates (slots f n)

omit [DecidableEq A] in
omit [Fintype A] in
theorem rank [Finite A] (f : E → Mat A) (n : ℕ) : (span f n).FG := by
  let _ := Fintype.ofFinite A
  exact coordinates_fg _

theorem model (hf : ∀ x, proc V (f x)) : Model (blocks V f) (span f) := by
  refine ⟨rank f,?_⟩
  rintro n β _ _ _ ⟨C,hc,rfl⟩
  refine ⟨fun x => C.push_psd (copies_psd n (hf x).1),?_,(contains (slots f n)).push C⟩
  intro x
  rw [C.trace_push]
  exact hc (fun _ => f x) (fun _ => hf x)

theorem allowed {M : Report (Fin n → A)} (h : Phase.normalized V M.effect) :
    Allowed (blocks V f) n (slots f n) M :=
  fun C he => ⟨C,he.symm ▸ h,rfl⟩

theorem laboratory (hf : ∀ x, proc V (f x)) (hs : F.Finite) :
    Realizable (blocks V f) F P ↔ Laboratory V f F P :=
  realizable_iff (model hf) hs

theorem report {M : Report (Fin n → A)} {G : M.events.X → Ω → E → ℝ}
    (hf : ∀ x, proc V (f x)) (h : Phase.normalized V M.effect)
    (hg : M.Measurable G) (hr : ∀ j, M.events.good j →
      Program (blocks V f) Ω (Declared.after F n)
        (fun x => X x ⊗ₖ M.output (slots f n) j x) (G j)) :
    Program (blocks V f) Ω F X (M.expected G) :=
  .report n (fun x => copies_psd n (hf x).1) (allowed h) hg hr

end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
