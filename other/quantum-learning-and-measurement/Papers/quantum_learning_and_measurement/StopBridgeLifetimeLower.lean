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

public import Papers.quantum_learning_and_measurement.StopBridgeStopsRealized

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
variable {A' : Mat (D × D) → Prop} {p : ℝ}
variable {H : Stops D} {P Q : Mat (D × D) → ℝ}

namespace Stops

variable (h : H.Truncates cap S)
include h

theorem arbitrary (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hp : reliable H.target.approval η) (hr : H.Reliable (ChannelFault D ε) η)
    (ht : H.target.finite) :
    max (dim D / ε) (dim D / (ε^2 * (1 + S/dim D))) * log (1/η) ≤
      32400 * exp 1 * H.target.mean := by
  rw [show 32400 * exp 1 = 6 * Resources.constant by rw [Resources.constant];ring]
  exact (horizon h physical_channels hr).confidence (Standard.channels hd he he') hp ht

theorem unitary (ho : ordinary D ε) (hp : reliable H.target.approval η)
    (hr : H.Reliable (UnitFault D ε) η) (ht : H.target.finite) :
    max (dim D / ε) (dim D / (ε^2 * (1 + S/dim D))) * log (1/η) ≤
      32400 * exp 1 * H.target.mean := by
  rw [show 32400 * exp 1 = 6 * Resources.constant by rw [Resources.constant];ring]
  exact (horizon h physical_gates hr).confidence (Standard.gates ho) hp ht

theorem exceptional (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hp : Arc.errors H.target.approval η)
    (hr : H.Reliable (UnitFault D ε) η) (ht : H.target.finite) :
    1 + log (1/η) / log (1/(1-ε^2)) ≤ 363 * H.target.mean :=
  (horizon h physical_gates hr).special unit_includes hd.ge he he' hp ht

theorem infinite_allowed (hs : Standard A' ε) (ha : Physical A') (hp : reliable H.target.approval η)
    (hr : H.Reliable A' η) :
    ENNReal.ofReal (Resources.cost (dim D) S ε * binary H.target.approval η) ≤
      ENNReal.ofReal Resources.constant * H.target.expected :=
  (horizon h ha hr).entropy hs hp

end Stops
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
