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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordRates

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}
open scoped ENNReal

variable {T : Type} [MeasurableSpace T] {p : Mat n → Measure T} {d : T → Model V}

open QuantumLearning.CombFactor

theorem reuse_rates {P : List Port} (h : Access P)
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    0 < lowerFactor ξ ∧ 0 < upperFactor (portSpace P) ξ ∧
      ∀ (R : ℕ) (ε : ℝ), 0 < R → 0 < ε → ε ≤ 1/512 →
        (∀ l : List ℕ, (∀ i ∈ l, 0 < i) →
          Rates (portSpace P) {l} R ε ξ (weight R l)) ∧
        (∀ m k : ℕ, 0 < k → k ≤ m →
          Rates (portSpace P) (capped m k) R ε ξ (m * max 1 ((k:ℝ)/R))) := by
  let _ : Nonempty (history P) := history_nonempty P ha ho
  obtain ⟨F,hF⟩ := h.rotor ha ho
  have hv := portSpace_traceless P
  exact ⟨lower_positive hξ',upper_positive _ _,fun _ _ hr he he' =>
    ⟨fun _ hl => list_rate hF hv hl hr he he' hξ hξ',
      fun _ _ hk hm => fixed_rate hF hv hk hm hr he he' hξ hξ'⟩⟩

theorem state_port_rates {P : List Port} (hi : inputDim P = 1) (ho : 1 < outputDim P)
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1 / 32) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    (∀ l : List ℕ, Rates (portSpace P) {l} R ε ξ l.sum) ∧
    (∀ m k : ℕ, 0 < k → Rates (portSpace P) (capped m k) R ε ξ m) := by
  have hn : 1 < Fintype.card (history P) := by rwa [history_size,hi,one_mul]
  let _ : Nonempty (history P) := history_nonempty P (by omega) (by omega)
  rw [port_states hi]
  refine ⟨fun l => state_rate hn (by simp) ⟨l,Set.mem_singleton _,rfl⟩ hr he he' hξ hξ',?_⟩
  intro m k hk
  have h : (List.replicate m 1).sum = m := by simp [List.sum_replicate]
  refine state_rate hn (fun _ hl => hl.1) ⟨_,⟨h.le,?_⟩,h⟩ hr he he' hξ hξ'
  intro i hi
  rw [(List.mem_replicate.mp hi).2]
  exact ⟨by decide,hk⟩

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
