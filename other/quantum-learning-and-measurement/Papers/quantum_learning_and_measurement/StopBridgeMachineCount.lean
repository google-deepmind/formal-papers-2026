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

public import Papers.quantum_learning_and_measurement.StopBridgeEngineExecuted

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Machine
open Sequential
variable {X₁ : Type} [Fintype X₁] {B₁ : Register} {C₁ : X₁ → Register}
  {V₁ : ∀ x : X₁, Matrix (C₁ x).X B₁.X ℂ}


/-- `register` is given by `⟨X,inferInstance,inferInstance⟩`. -/
def register (X : Type) [Fintype X] [DecidableEq X] : Register :=
  ⟨X,inferInstance,inferInstance⟩

/-- `events` has type `Events` in the companion construction. -/
def events (X : Type) [Fintype X] : Events := by
  let _ : MeasurableSpace X := ⊤
  exact ⟨X,inferInstance,Measure.count,inferInstance,Set.univ,
    Eventually.of_forall fun _ => trivial⟩

/-- `instrument` in the companion construction. -/
def instrument (B : Register) (X : Type) [Fintype X] (C : X → Register)
    (V : ∀ x, Matrix (C x).X B.X ℂ) : Instrument B (events X) C where
  rank _ := Unit
  finite _ := inferInstance
  factors x _ := V x

theorem instrument_valid (hv : Complete V₁) :
    (instrument B₁ X₁ C₁ V₁).Valid := by
  let _ : MeasurableSpace X₁ := ⊤
  constructor
  · change Integrable (fun x : X₁ => Operation.effect (fun _ : Unit => V₁ x)) Measure.count
    exact Integrable.of_finite
  change (∫ x : X₁, Operation.effect (fun _ : Unit => V₁ x) ∂Measure.count) = 1
  rw [integral_count]
  simpa [Operation.effect,Complete] using hv

theorem instrument_recorded (G : ∀ x, Reply D (C₁ x).X n) :
    (instrument B₁ X₁ C₁ V₁).Recorded G := by
  intro P _ K _
  exact measurable_from_top.aestronglyMeasurable

omit [Fintype D] [DecidableEq D] in
theorem instrument_run (G : ∀ x, Reply D (C₁ x).X n) :
    (instrument B₁ X₁ C₁ V₁).run G = Reply.split V₁ G := by
  let _ : MeasurableSpace X₁ := ⊤
  funext P K
  change (∫ x : X₁, G x (Operation.pass (fun _ : Unit => V₁ x) P) K ∂Measure.count) = _
  rw [integral_count,Reply.split]
  simp [Operation.pass]

end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
