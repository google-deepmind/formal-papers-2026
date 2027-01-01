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

public import Papers.quantum_learning_and_measurement.ResetBridgePortTrivial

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

theorem state_port_rates (hi : inputDim P = 1) (ho : 1 < outputDim P)
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1 / 32) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    (∀ l : List ℕ, Sharp (portSpace P) {l} R ε ξ l.sum) ∧
    (∀ m k : ℕ, 0 < k → Sharp (portSpace P) (capped m k) R ε ξ m) := by
  have hn : 1 < Fintype.card (history P) := by rwa [history_size,hi,one_mul]
  let _ : Nonempty (history P) := history_nonempty P (by omega) (by omega)
  rw [port_states hi]
  exact ⟨fun l => states_list_rate hn l hr he he' hξ hξ',
    fun m _ hk => states_fixed_rate hn m hk hr he he' hξ hξ'⟩

theorem state_device (hi : inputDim P = 1) (ho : outputDim P ≠ 0)
    (hn : 0 < N) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ (q : Instrument P (Model (portSpace P))) (model : Model (portSpace P) → Circuit P),
      Procedure P 1 N q ∧
      (∀ W s, (model W).ValidAt s ∧ (model W).scaled s = W.val) ∧
      ∀ (c : Circuit P) (s : ℂ), c.ValidAt s →
        q c s (miss (fun W => stateUses N ξ (c.scaled s) W.val)) ≤ ξ := by
  have ha : inputDim P ≠ 0 := by omega
  let _ : Nonempty (history P) := history_nonempty P ha ho
  have hh : ∃ U : Eval (history P) (Model (portSpace P)), Lab (portSpace P) 1 N U ∧
      ∀ X, proc (portSpace P) X →
        U X (miss (fun W => stateUses N ξ X W.val)) ≤ ξ := by
    rw [port_states hi]
    exact states_only _ hn hξ hξ'
  obtain ⟨U,hu,hs⟩ := hh
  obtain ⟨q,hq,he⟩ := hu.implement ha ho
  choose model hm using fun W : Model (portSpace P) => portProcess_realized ha ho W.prop
  exact ⟨q,model,hq,hm,fun c s hc => by rw [he c s hc];exact hs _ (c.physical s hc)⟩

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
