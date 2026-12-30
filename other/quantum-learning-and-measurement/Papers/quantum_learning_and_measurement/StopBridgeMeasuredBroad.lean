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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredFuture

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
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {D : E →L[ℝ] Mat A} {v : E}

/-- `fixed` is given by `sSup {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (Z : Ω → Mat A → ℝ),
Reset.Reuse.Records.Future V F Z ∧ z = earned (fun y => Z y ∘ f) v}`. -/
def fixed (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ)) (v : E) :=
  sSup {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (Z : Ω → Mat A → ℝ),
    Reset.Reuse.Records.Future V F Z ∧ z = earned (fun y => Z y ∘ f) v}

/-- `active` is given by `sSup {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (Z : Ω → Mat A → ℝ),
Reset.Renewal.Broad V F Z ∧ earned (fun y => Z y ∘ f) v = z}`. -/
def active (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ)) (v : E) :=
  sSup {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (Z : Ω → Mat A → ℝ),
    Reset.Renewal.Broad V F Z ∧ earned (fun y => Z y ∘ f) v = z}

theorem fixed_eq (hf : ∀ x, proc V (f x)) (hs : F.Finite) (v : E) :
    fixed V f F v = optimum V f F v := by
  unfold fixed optimum archiveValues
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨Ω,_,Z,hz,rfl⟩
    exact ⟨Ω,_,_,(full_declared_iff hf hs).mp ⟨Z,hz,fun _ _ => rfl⟩,rfl⟩
  · rintro ⟨Ω,_,P,hp,rfl⟩
    obtain ⟨Z,hz,he⟩ := (full_declared_iff hf hs).mpr hp
    exact ⟨Ω,_,Z,hz,congrArg (fun L => earned L v) (funext fun y => funext (he y)).symm⟩

theorem active_eq (hf : ∀ x, proc V (f x)) (hs : Reset.Schedules m F) (v : E) :
    active V f F v = information V f F v := by
  unfold active information Dyadic.values
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨Ω,_,Z,hz,rfl⟩
    exact ⟨Ω,_,_,(full_stopped_iff hf hs).mp ⟨Z,hz,fun _ _ => rfl⟩,rfl⟩
  · rintro ⟨Ω,_,P,hp,rfl⟩
    obtain ⟨Z,hz,he⟩ := (full_stopped_iff hf hs).mpr hp
    exact ⟨Ω,_,Z,hz,congrArg (fun L => earned L v) (funext fun y => funext (he y))⟩

theorem broad_price [Nonempty A] (s : Surface V f D) (hs : Reset.Schedules m F) (v : E) :
    fixed V f F v ≤ active V f F v ∧
      active V f F v ≤ (2 * ((1+m.log2 : ℕ) : ℝ)) * fixed V f F v := by
  rw [fixed_eq s.valid hs.finite,active_eq s.valid hs]
  exact Dyadic.price s hs v

end Stop
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
