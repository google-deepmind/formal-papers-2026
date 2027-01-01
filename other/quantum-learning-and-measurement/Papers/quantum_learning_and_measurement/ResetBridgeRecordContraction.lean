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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordDecision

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

omit [Nonempty n] in
omit [Fintype n] in
theorem Decision.endpoints [Finite n] (h : Decision V R N H) (hx : proc V X) (hz : proc V Z) :
    ∃ p : Eval n Chance, Strategy V R Chance N p ∧
      p X Subtype.val = H X ∧ p Z Subtype.val = H Z := by
  let _ := Fintype.ofFinite n
  obtain ⟨p,hp,he⟩ := h.reduce (fun i : Bool => if i then X else Z)
    (by intro b;split <;> assumption)
  exact ⟨p,hp,he true,he false⟩

omit [Nonempty n] in
omit [Fintype n] in
theorem Decision.phase [Finite n] (h : Decision V R N H) {F : ℝ → Mat n}
    (hf : Harmonic V F) (s t : ℝ) :
    (H (F s) - H (F t))^2 ≤ N * R * (t-s)^2 := by
  let _ := Fintype.ofFinite n
  obtain ⟨p,hp,hs,ht⟩ := h.endpoints (hf.physical s) (hf.physical t)
  rw [← hs,← ht]
  exact hp.phase_advantage hf s t (fun i => i.prop)

omit [Nonempty n] in
omit [Fintype n] in
theorem Decision.rate_bound [Finite n] (h : Decision V R N H) {t u : ℝ}
    (hx : proc V X) (hz : proc V Z) (ht : 1 ≤ t) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    (H (blend X Z (rate t 0)) - H (blend X Z (rate t u)))^2 * t ≤ 32 * N * u^2 := by
  let _ := Fintype.ofFinite n
  have ha := rate_zero ht
  have hb := rate_mem ht hu
  obtain ⟨p,hp,hs,he⟩ := h.endpoints (hx.blend hz ha.1.le ha.2.le) (hx.blend hz hb.1.le hb.2.le)
  rw [← hs,← he]
  exact hp.rate_advantage hx hz ht hu (fun i => i.prop)

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
