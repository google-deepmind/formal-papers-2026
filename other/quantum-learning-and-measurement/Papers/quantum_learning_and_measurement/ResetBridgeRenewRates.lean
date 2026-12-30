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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewSufficient

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

/-- Fields of `Rates` for the companion construction: `lab`, `attained`, `classical`, `lower`,
`middle`, `finite`, `upper`. -/
structure Rates (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (R : ℕ) (ε ξ w : ℝ) : Prop where
  /-- `Rates.lab` has type `sInf (labCosts V L R ε ξ) ∈ labCosts V L R ε ξ`. -/
  lab : sInf (labCosts V L R ε ξ) ∈ labCosts V L R ε ξ
  /-- `Rates.attained` has type `sInf (stopCosts V L R ε ξ) ∈ stopCosts V L R ε ξ`. -/
  attained : sInf (stopCosts V L R ε ξ) ∈ stopCosts V L R ε ξ
  /-- `Rates.classical` has type `sInf (classicalStopCosts V L R ε ξ) ∈ classicalStopCosts V L R
  ε ξ`. -/
  classical : sInf (classicalStopCosts V L R ε ξ) ∈ classicalStopCosts V L R ε ξ
  /-- `Rates.lower` has type `lowerFactor ξ * w / ε^2 ≤ sInf (classicalStopCosts V L R ε ξ)`. -/
  lower : lowerFactor ξ * w / ε^2 ≤ sInf (classicalStopCosts V L R ε ξ)
  /-- `Rates.middle` has type `sInf (classicalStopCosts V L R ε ξ) ≤ sInf (stopCosts V L R ε
  ξ)`. -/
  middle : sInf (classicalStopCosts V L R ε ξ) ≤ sInf (stopCosts V L R ε ξ)
  /-- `Rates.finite` has type `sInf (stopCosts V L R ε ξ) ≤ sInf (labCosts V L R ε ξ)`. -/
  finite : sInf (stopCosts V L R ε ξ) ≤ sInf (labCosts V L R ε ξ)
  /-- `Rates.upper` has type `((sInf (labCosts V L R ε ξ) : ℕ) : ℝ) ≤ ceilingFactor V ξ * w /
  ε^2`. -/
  upper : ((sInf (labCosts V L R ε ξ) : ℕ) : ℝ) ≤ ceilingFactor V ξ * w / ε^2

omit [Nonempty A] in
theorem of_bounds (he : 0 < ε)
    (hh : ∃ N ∈ labCosts V L R ε ξ, (N : ℝ) ≤ ceilingFactor V ξ * w / ε ^ 2)
    (hc : ∀ N ∈ classicalStopCosts V L R ε ξ, (1 - 2 * ξ) ^ 2 * w ≤ 8192 * N * ε ^ 2) :
    Rates V L R ε ξ w := by
  obtain ⟨N,hN,hu⟩ := hh
  have ha := Nat.sInf_mem (Set.nonempty_of_mem hN)
  have hm := Nat.sInf_mem (Set.nonempty_of_mem (lab_subset ha))
  have ht := Nat.sInf_mem (Set.nonempty_of_mem (classic_subset hm))
  exact ⟨ha,hm,ht,lower_scale he (hc _ ht),Nat.sInf_le (classic_subset hm),
    Nat.sInf_le (lab_subset ha),(Nat.cast_le.mpr (Nat.sInf_le hN)).trans hu⟩

theorem stop_rate (hv : traceless V) (h : Rotor V M) (hl : Schedules m L)
    (hr : 0 < R) (he : 0 < ε) (hs : ε ≤ 1 / 40) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    Rates V L R ε ξ (price m R L) := by
  refine of_bounds he (affordable hv hr he (by linarith) hξ (by linarith) hl) ?_
  intro N hN
  have ht := required hN h hl hr he hs hξ'.le
  linarith only [ht,show 0 ≤ (N:ℝ)*ε^2 by positivity]

open QuantumLearning.CombFactor

theorem stopcost {p : List Port} (h : Access p) (ha : inputDim p ≠ 0)
    (ho : outputDim p ≠ 0) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    0 < lowerFactor ξ ∧ 0 < ceilingFactor (portSpace p) ξ ∧
      ∀ (R : ℕ) (ε : ℝ), 0 < R → 0 < ε → ε ≤ 1/40 →
        ∀ (m : ℕ) (L : Set (List ℕ)), Schedules m L →
          Rates (portSpace p) L R ε ξ ((m:ℝ) + F m L / R) := by
  let _ := history_nonempty p ha ho
  obtain ⟨_,hu⟩ := h.rotor ha ho
  exact ⟨lower_positive hξ',ceiling_positive _ _,fun _ _ hr he hs _ _ hl =>
    stop_rate (portSpace_traceless _) hu hl hr he hs hξ hξ'⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
