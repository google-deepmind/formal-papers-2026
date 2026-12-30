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

public import Papers.quantum_learning_and_measurement.ParityGateSharp
public import Papers.quantum_learning_and_measurement.ParityGateHidden
public import Papers.quantum_learning_and_measurement.ParityGatePhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Success, bias and the size of the coherent-order advantage
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

theorem one_pair : 926776/10^6 < ceiling 1 ∧ ceiling 1 < 926777/10^6 := by
  have hp := price_bounds
  rw [ceiling,pow_one]
  constructor <;> linarith only [hp.1,hp.2]

theorem pp_forty :
    49911244008885/10^12 < 100*(1-ceiling 40) ∧
    100*(1-ceiling 40) < 49911244008886/10^12 := by
  constructor <;> linarith only [forty.1,forty.2]

theorem relative_bias (n : ℕ) :
    2 * (ceiling n - 1/2) = b^n ∧ 0 < b ∧ b < 1 :=
  ⟨by rw [ceiling]; ring,price_pos,price_bounds.2.trans_lt (by norm_num)⟩

theorem edge_vanishes : Tendsto (fun n => ceiling n - 1/2) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one price_pos.le (relative_bias 1).2.2
  have he : (fun n => ceiling n - 1/2) = (fun n => b^n / 2) := by
    funext n
    rw [ceiling]
    ring
  rw [he]
  simpa using h.div_const 2

theorem separation (n : ℕ) (hn : 0 < n) :
    (∀ j, ∑ a : Assignment n, givenParity j a = 1) ∧
    (∀ a : Assignment n, ∀ j, (switchPort a j)ᴴ * switchPort a j =
       if truth a = bitSign j then 1 else 0) ∧
    IsGreatest {r : ℝ | ∃ p : Report n, runLab p ∧ win p = r}
      ((1 + ((2+Real.sqrt 2)/4)^n)/2) :=
  ⟨fun j => (given_law hn j).1,switch_exact,optimal_ordered n⟩
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
