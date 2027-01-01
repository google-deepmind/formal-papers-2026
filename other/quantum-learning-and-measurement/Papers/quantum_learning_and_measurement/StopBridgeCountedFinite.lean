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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedAtom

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

open Operation

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

namespace Atomic
variable {Y Z : Type} [Fintype Y] [Fintype Z]
  [DecidableEq Y] [DecidableEq Z]

variable {X : Type} [Fintype X] {label : X → I}
  {W₀ : ∀ x, Matrix (C (label x)).X B.X ℂ}


/-- `read` in the companion construction. -/
abbrev read (label : X → I) (V : ∀ x, Matrix (C (label x)).X B.X ℂ)
    (hv : Complete V) : Readout B C where
  sectors := X
  count := inferInstance
  label := label
  outcome _ := Unit
  space _ := inferInstance
  maps x := sector (V x)
  normalized := by
    rw [Sector.Counted.Normalized]
    have h : (∑ x, traceOut ((sector (V x)).op Set.univ)) = (1:Mat B.X) := by
      simpa only [Complete,univ,effect] using hv
    exact h ▸ hasSum_fintype _
  accepted _ := Set.univ
  full _ := Eventually.of_forall fun _ => trivial

theorem recorded (hv : Complete W₀)
    (G : ∀ x, Reply D ((read label W₀ hv).output x).X n) :
    (read label W₀ hv).operation.Recorded G := by
  intro P _ K _
  apply Sector.Counted.recorded
  intro i
  have h (f : Unit → ℝ × ℝ) (μ : Measure Unit) : AEStronglyMeasurable f μ :=
    (measurable_of_countable f).aestronglyMeasurable
  exact h _ _

theorem response (hv : Complete W₀) (P : Mat B.X)
    (Q : ∀ x, Mat (C (label x)).X → ℝ × ℝ)
    (hr : ∀ x, IsLinearMap ℝ (Q x)) :
    (read label W₀ hv).value (fun y => Q y.1) P = ∑ x : X, Q x (push (W₀ x) P) := by
  change (∑' x : X, ∫ y : Unit, Q x (Records.forward P ((sector (W₀ x)).density y))
    ∂(sector (W₀ x)).mass) = _
  rw [tsum_fintype]
  exact sum_congr rfl fun x _ => constant (W₀ x) P (Q x) (hr x)

end Atomic
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
