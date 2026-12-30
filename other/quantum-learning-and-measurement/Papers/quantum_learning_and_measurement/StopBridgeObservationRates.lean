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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationInfimum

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



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

open Cuts Cuts.Build
open Cuts.Sequential.Loop
variable {T : Mat D} {A₀ : Mat (D × D) → Prop} {perfect : Bool} {ε η : ℝ}
  {F : Bool → Mat (Slots n D)} {G : Mat (D × D) → ℝ}

open Known (noise gates)

theorem channel_cost (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    Product.costOrder (dim D / ε * log (1/η)) (192*π) 1752195
      (costs T perfect (noise T ε) η) := by
  rw [costs_eq ht (fun _ h => h.1)]
  exact (Known.channel_cost ht hd he he' hr).2.2

theorem unitary_cost (ht : Tᴴ * T = 1) (ho : ordinary D ε) (hr : allowed perfect η) :
    Product.costOrder (dim D / ε * log (1/η)) (192*π) 1752195
      (costs T perfect (gates T ε) η) := by
  rw [costs_eq ht (fun _ h => (Known.Minimax.gate_noise h).1)]
  exact (Known.unitary_cost ht ho hr).2.2

theorem special_cost (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2)
    (he : 1 / 2 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    Product.costOrder (Arc.cost ε η) 961 1 (costs T perfect (gates T ε) η) := by
  rw [costs_eq ht (fun _ h => (Known.Minimax.gate_noise h).1)]
  exact (Known.special_cost ht hd he he' hr).2.2

theorem channel_rate (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    Product.range (Short.scale (Fintype.card D) n ε) (minimax T (noise T ε) n) := by
  rw [noise_eq ht hd he']
  exact (Known.channel_rate ht hd hn he he').2.2

theorem unitary_rate (ht : Tᴴ * T = 1) (ho : ordinary D ε) (hn : 0 < n) :
    Product.range (Short.scale (Fintype.card D) n ε) (minimax T (gates T ε) n) := by
  rw [gates_eq ht ho.1 ho.2.2.1]
  exact (Known.unitary_rate ht ho hn).2.2

theorem special_rate (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (he : 1 / 2 < ε)
    (he' : ε < 1) (n : ℕ) :
    let r := minimax T (gates T ε) n
    0 < r ∧ n * Arc.rate ε ≤ -log r ∧ -log r ≤ 60 * Arc.rate ε * n := by
  rw [gates_eq ht hd.ge he'.le]
  exact (Known.sharp_all ht hd he he' n Nat.one_pos).2.2

theorem exact (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (hn : 0 < n) :
    0 ∈ risk T (gates T 1) n ∧ minimax T (gates T 1) n = 0 := by
  rw [risk_eq ht (fun _ h => (Known.Minimax.gate_noise h).1),gates_eq ht hd.ge le_rfl]
  exact (Known.exact_all ht hd hn Nat.one_pos).2.2

end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
