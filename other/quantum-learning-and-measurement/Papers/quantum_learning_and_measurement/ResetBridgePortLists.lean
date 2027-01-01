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

public import Papers.quantum_learning_and_measurement.ResetBridgePortSharp

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}
open Fit

variable {L : Set (List ℕ)} {l : List ℕ}
variable {R N M : ℕ} {ξ ε : ℝ} {Q : Eval n (Model V)}

theorem Access.list_rate (h : Access P) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hl : ∀ i ∈ l, 0 < i) (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1 / 512)
    (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    Sharp (portSpace P) {l} R ε ξ (weight R l) := by
  let _ : Nonempty (history P) := history_nonempty P ha ho
  obtain ⟨F,hf⟩ := h.rotor ha ho
  exact hf.list_rate (portSpace_traceless P) hl hr he he' hξ hξ'

theorem Access.fixed_rate (h : Access P) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hk : 0 < k) (hm : k ≤ m) (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1 / 512)
    (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    Sharp (portSpace P) (capped m k) R ε ξ (m * max 1 ((k:ℝ)/R)) := by
  let _ : Nonempty (history P) := history_nonempty P ha ho
  obtain ⟨F,hf⟩ := h.rotor ha ho
  exact hf.fixed_rate (portSpace_traceless P) hk hm hr he he' hξ hξ'

theorem reuse_rates (h : Access P) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    0 < lowerFactor ξ ∧ 0 < upperFactor (portSpace P) ξ ∧
      ∀ (R : ℕ) (ε : ℝ), 0 < R → 0 < ε → ε ≤ 1/512 →
        (∀ l : List ℕ, (∀ i ∈ l, 0 < i) →
          Sharp (portSpace P) {l} R ε ξ (weight R l)) ∧
        (∀ m k : ℕ, 0 < k → k ≤ m →
          Sharp (portSpace P) (capped m k) R ε ξ (m * max 1 ((k:ℝ)/R))) :=
  ⟨lower_positive hξ',upper_positive _ _,fun _ _ hr he he' =>
    ⟨fun _ hl => h.list_rate ha ho hl hr he he' hξ hξ',
      fun _ _ hk hm => h.fixed_rate ha ho hk hm hr he he' hξ hξ'⟩⟩

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
