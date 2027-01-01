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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredRestriction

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

variable {U : Mat A → Mat α} {Z : Ω → Mat A → ℝ}
namespace Stop
theorem restrict (h : Stopped V id Ω F U Z) (f : E → Mat A) :
    Stopped V f Ω F (U ∘ f) (fun y => Z y ∘ f) := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | process hc _ ih => exact .process hc ih
  | step hc hl _ ih => exact .step hc hl ih

theorem extend (h : Stopped V f Ω F X P)
    (hu : ∀ x, U (f x) = X x) :
    ∃ Z, Stopped V id Ω F U Z ∧ ∀ y x, Z y (f x) = P y x := by
  induction h with
  | @measure α _ _ F X H hl hh =>
    exact ⟨_,.measure U hl hh,fun y x => congrArg (rp (H y)) (hu x)⟩
  | @process α J _ _ _ B _ _ C F X G hc _ ih =>
    choose Z hz he using fun j => ih j (U:=(C j).push ∘ U) (fun x => congrArg (C j).push (hu x))
    exact ⟨_,.process hc hz,fun y x => sum_congr rfl fun j _ => he j y x⟩
  | @step α J _ _ _ B _ _ d C F X G hc hl _ ih =>
    choose Z hz he using fun j =>
      ih j (U:=fun e => U e ⊗ₖ output d C id j e) (fun x => by rw [hu];rfl)
    exact ⟨_,.step hc hl hz,fun y x => sum_congr rfl fun j _ => he j y x⟩

theorem feasible_iff :
    Feasible V f F P ↔ ∃ Z, Reset.Renewal.Future V F Z ∧ ∀ y x, Z y (f x) = P y x := by
  constructor
  · rintro ⟨α,_,_,ρ,hρ,ht,h⟩
    obtain ⟨Z,hz,he⟩ := extend h (U:=fun _ => ρ) (fun _ => rfl)
    exact ⟨Z,⟨α,_,_,ρ,hρ,ht,hz⟩,he⟩
  · rintro ⟨Z,⟨α,_,_,ρ,hρ,ht,h⟩,he⟩
    rw [← show (fun y => Z y ∘ f) = P from funext fun y => funext (he y)]
    exact ⟨α,_,_,ρ,hρ,ht,restrict h f⟩

theorem interpolate (hs : F.Finite)
    (h : ∀ (J : Type) [Fintype J] (u : J → E),
      ∃ Q, Feasible V f F Q ∧ ∀ j y, Q y (u j) = P y (u j)) :
    Feasible V f F P := by
  refine simultaneous (R:=fun Z => Feasible V f F Z)
    (along_fg (rank f) (constants_fg E) hs) ?_ h
  rintro _ ⟨_,_,_,Z,_,_,hz⟩
  exact response hz (constant Z)

end Stop
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
