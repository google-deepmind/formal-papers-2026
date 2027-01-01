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

public import Papers.quantum_learning_and_measurement.StopBridgeArcExpected
public import Papers.quantum_learning_and_measurement.CertFiniteNoise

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

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

variable {Q : Mat (D × D) → Y → ℝ}

theorem available (D : Type) [Fintype D] [DecidableEq D] : Available D :=
  fun hd => Phase.Certification.Finite.qubit_noise hd

theorem joint_perfect (hc : ChannelConfidence B ε η) (ht : JointTester B)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hp : 0 < η) (hp' : η ≤ 1) (hn : law B 1 true = 1) :
    (Fintype.card D:ℝ) / ε * log (1/η) ≤ 12 * π * n :=
  hc.exact ht (available D) hd he he' hp hp' hn

theorem joint_two (hc : ChannelConfidence B ε η) (ht : JointTester B)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hp : 0 < η) (hp' : η ≤ 1 / 3) (hn : law B 1 false ≤ η) :
    (Fintype.card D:ℝ) / ε * log (1/η) ≤ 192 * π * n :=
  hc.two ht (available D) hd he he' hp hp' hn

theorem joint_exponent (n : ℕ) (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1) :
    -log (risk D n ε) ≤ 24 * π * Short.scale (Fintype.card D) n ε :=
  each_budget n (available D) hd he he'

theorem process_price (h : Process F N Q T) (hc : Promise Q T ε η)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : η ≤ pathAcceptance F T 1) :
    (Fintype.card D:ℝ)/ε * binary (pathAcceptance F T 1) η ≤ 12*π * calls (F 1) N :=
  h.price hc (available D) hd he he' hr ha

theorem expected {G : Horizon} (h : Limit D ε η G)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε)
    (he' : ε ≤ 1) (hr : reliable G.approval η) (ht : G.finite) :
    (Fintype.card D:ℝ)/ε * log (1/η) ≤ 72 * π * G.mean :=
  h.confidence (available D) hd he he' hr ht

end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
