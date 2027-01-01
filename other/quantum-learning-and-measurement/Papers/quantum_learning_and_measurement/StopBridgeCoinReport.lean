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

public import Papers.quantum_learning_and_measurement.StopBridgeCoinRisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Coin
open Declared

/-- `fair` is given by `1/2`. -/
def fair (_ : Bool) : ℝ := 1/2

theorem fair_report (L : ℕ) (h : 0 < L) :
    ∃ (Ω : Bool → Type) (_ : ∀ i, Fintype (Ω i))
        (P : ∀ i, Ω i → E → ℝ) (Y : ∀ i, Ω i → ℝ),
      (∀ i, (pulses L h).Series (path L i) (Ω i) (P i) (Y i)) ∧
      whole L h (schedules L) _ (mixed fair P) ∧
      Calibrated (mixed fair P) (fun z => 2 / energy L * tagged Y z) g ∧
      risk (mixed fair P) (fun z => 2 / energy L * tagged Y z) = 4 / energy L := by
  choose Ω f P Y hs using fun i => (pulses L h).exists_series (path L i)
  have hw : ∀ i, 0 < fair i := fun _ => by norm_num [fair]
  have ht : ∑ i, fair i = 1 := by norm_num [Fintype.sum_bool,fair]
  have hm := Measured.mix (fun i => (hs i).realized.2) (fun i => (hw i).le) ht
  have hr := hm.scale (2 / energy L)
  have hp := energy_pos L h
  refine ⟨Ω,f,P,Y,hs,?_,hr.calibrated ?_,hr.risk_eq.trans ?_⟩
  · apply ((schedules L).flexible (pulses L h).segments).allows
    refine Draw.mix ?_ hw ht (fun i => (hs i).simple ⟨i,rfl⟩)
    simp [E,Module.finrank_prod]
  · intro v
    simp only [Fintype.sum_bool,fair,signal,target]
    field_simp
    simp only [response,ite_true,Bool.false_eq_true,ite_false,energy]
    ring
  · simp only [Fintype.sum_bool,fair,cost]
    field_simp
    ring

end Coin
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
