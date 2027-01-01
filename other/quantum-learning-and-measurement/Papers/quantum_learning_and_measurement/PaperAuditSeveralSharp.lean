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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralInspect
public import Papers.quantum_learning_and_measurement.PaperAuditSeveralMaximum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact universal fraction on a menu of p commuting binary sensors
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

/-- `rates` has type `Set ℝ` in the exact universal fraction on a menu of p commuting binary
sensors. -/
def rates (p : ℕ) : Set ℝ :=
  {c | ∃ (A : Fin p → Type) (_ : ∀ i, Fintype (A i)) (H : ∀ i, A i → Mat (entries i)),
    Test sensors bitSpace H ∧
    ∀ (B : Fin p → Type) [∀ i, Fintype (B i)] (G : ∀ i, B i → Mat (entries i)),
      Test sensors bitSpace G → ∀ v, c * worth G v ≤ worth H v}

/-- A single design works for every direction against a different specialist for each.
The dimensional price is unavoidable even with unrestricted quantum memory. -/
theorem sharp (hp : 0 < p) : IsGreatest (rates p) (1 / (p:ℝ)) := by
  constructor
  · refine ⟨fun _ => Bool,inferInstance,inspect (uniform p),(balanced hp).1,?_⟩
    intro B _ G hg v
    rw [(balanced hp).2 v,one_div,← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply greatest hg
    intro i
    exact Finset.single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rintro c ⟨A,_,H,hh,hc⟩
  obtain ⟨j,hj⟩ := ceiling hp hh
  have hi := (hc _ _ (expert j).1 (axis j)).trans hj
  rw [(expert j).2,show axis j j = 1 by simp [axis],one_pow,mul_one] at hi
  exact hi

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
