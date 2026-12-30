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

public import Papers.quantum_learning_and_measurement.StopBridgeTransition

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

open Matrix UnitaryMemory QuantumLearning.CombFactor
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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}


namespace Raw
variable {B : Register} {C : I → Register}
  {Λ : I → Type} [∀ i, MeasurableSpace (Λ i)]
  (A : ∀ i, Sector (Λ i) B.X (C i).X) {ok : ∀ i, Λ i → Prop}
  (hg : ∀ i, ∀ᵐ x ∂(A i).mass, ok i x)

/-- `events` in the companion construction. -/
def events (hg : ∀ i, ∀ᵐ x ∂(A i).mass, ok i x) : Events where
  X := Σ i, Λ i
  measurable := inferInstance
  mass := Sector.reference A
  finite := inferInstance
  accepted := {y | ok y.1 y.2}
  full := Sector.joint_ae (p := fun y => ok y.1 y.2) hg

/-- `operation` in the companion construction. -/
def operation (hg : ∀ i, ∀ᵐ x ∂(A i).mass, ok i x) :
    Instrument B (events A hg) (fun y => C y.1) where
  rank y := (C y.1).X × B.X
  finite _ := inferInstance
  factors := Sector.maps A

theorem valid (hn : Sector.Consistent A) : (operation A hg).Valid :=
  ⟨Sector.family_integrable A,hn.total⟩

theorem slice (P : Mat B.X) (i : I) (x : Λ i) :
    (operation A hg).part P ⟨i,x⟩ = QuantumLearning.Reset.Reuse.Records.forward P
      ((A i).density x) := (A i).pass_eq _ _

theorem event (P : Mat B.X) (i : I) {t : Set (Λ i)} (ht : MeasurableSet t) :
    (∫ x in t, (operation A hg).part P ⟨i,x⟩ ∂(A i).mass) =
      QuantumLearning.Reset.Reuse.Records.forward P ((A i).op t) :=
  (A i).output_event ht P

theorem measured (Q : ∀ i, Λ i → Reply D (C i).X n)
    (hm : ∀ i K, (∀ j, Channel (K j)) →
      Measurable (fun p : Λ i × Mat (C i).X => Q i p.1 p.2 K)) :
    (operation A hg).Recorded (fun y => Q y.1 y.2) :=
  Sector.recorded (A₀ := A) (Q₀ := Q)
    (fun i => Sector.measurable_reply (Q i) (A i) (hm i))

end Raw
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
