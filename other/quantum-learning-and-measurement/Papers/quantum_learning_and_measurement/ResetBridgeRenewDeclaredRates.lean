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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewDeclared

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

lemma switch_weight (hc : (1 - 2 * ξ) ^ 2 * weight R l ≤ 4096 * N * ε ^ 2)
    (hw : w ≤ 2 * weight R l) : (1-2*ξ)^2 * w ≤ 8192 * N * ε^2 := by
  linarith only [hc,mul_le_mul_of_nonneg_left hw (sq_nonneg (1-2*ξ))]

theorem declared_rate (hv : traceless V) (h : Rotor V M) (hl : Schedules m L)
    (hr : 0 < R) (he : 0 < ε) (hs : ε ≤ 1 / 512) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    Records.Rates V L R ε ξ (declaredPrice m R L) := by
  obtain ⟨l,ha,hw⟩ := declared_witness hl R
  have ht := declared_paths hl R
  refine Records.rates_of_sharp ?_ he
    (fun _ hn => switch_weight (Records.required hn h ha hr he hs hξ'.le) hw)
  rcases declared_range hl R with hz|hz
  · rw [hz] at ht ⊢
    exact without_paths hv hr he.le hξ.le ht
  refine sharp_of_bounds he (by linarith) hz
    (with_paths hv hr he hξ (by linarith) (by linarith) ht) ?_
  rintro N ⟨Q,hq,hQ⟩
  exact switch_weight (hQ.required hq h.flag h ha hr he hs hξ'.le) hw

open QuantumLearning.CombFactor

theorem declared_cost {p : List Port} (h : Access p) (ha : inputDim p ≠ 0)
    (ho : outputDim p ≠ 0) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    0 < lowerFactor ξ ∧ 0 < upperFactor (portSpace p) ξ ∧
      ∀ (R : ℕ) (ε : ℝ), 0 < R → 0 < ε → ε ≤ 1/512 →
        ∀ (m : ℕ) (L : Set (List ℕ)), Schedules m L →
          Records.Rates (portSpace p) L R ε ξ ((m:ℝ) + greatest L / R) := by
  let _ := history_nonempty p ha ho
  obtain ⟨_,hu⟩ := h.rotor ha ho
  exact ⟨lower_positive hξ',upper_positive _ _,fun _ _ hr he hs _ _ hl =>
    declared_rate (portSpace_traceless _) hu hl hr he hs hξ hξ'⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
