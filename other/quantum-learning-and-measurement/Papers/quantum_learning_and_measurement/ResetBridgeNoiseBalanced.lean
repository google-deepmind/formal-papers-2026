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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseMatched

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The physical encoder attains the angular bound with a balanced binary test
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


theorem equal (hv : Valid v) (hm : 0 < m) :
    (v/√(loss v) * Angle.gain Finset.univ (fun _ : Fin m => gamma m v))^2 =
      formula m v := by
  rw [mul_pow,div_pow,Real.sq_sqrt (loss_pos hv).le,Angle.equal_sq,
    square hv hm,profile,formula]
  ring

open StopBridge

theorem balanced (hv : Valid v) (hm : 0 < m) :
    ∃ E : Bool → Mat Q, POVM E ∧
      (∀ y, Visibility.run v (fun _ : Fin m => design m v) E y 0 = 1/2) ∧
      StopFilter.information (Visibility.run v (fun _ : Fin m => design m v) E) =
        formula m v := by
  obtain ⟨E,he,hq,hb⟩ := (arm hv hm).experiment (visible hv) m
  exact ⟨E,he,hb,hq.trans (reward_eq hv hm)⟩

theorem sharp (hv : Valid v) (hm : 0 < m) :
    IsGreatest {a : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Experiment v m P ∧ StopFilter.information P = a} (formula m v) := by
  constructor
  · obtain ⟨E,he,_,heq⟩ := balanced hv hm
    exact ⟨Bool,inferInstance,_,⟨_,E,fun _ => valid hv hm,he,rfl⟩,heq⟩
  · rintro _ ⟨_,_,_,⟨_,_,hz,he,rfl⟩,rfl⟩
    rw [raw_information (visible hv) hz he]
    exact Angle.smoothed_bound hv hm hz he.positive he.total

end Encoder
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
