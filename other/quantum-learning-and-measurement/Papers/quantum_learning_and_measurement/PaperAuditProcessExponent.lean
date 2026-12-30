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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessAll
public import Papers.quantum_learning_and_measurement.PaperAuditMExponentSupremum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact quota exponent for all finite process instruments
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

open PaperAudit.Quota Filter Topology
variable [DecidableEq L] {A F : L → Mat D} {q : ℝ}

/-- `successes` is given by `{x | ∃ H : Sheet D L n, valid V H ∧ x = pass A H ⌊(n:ℝ)*q⌋₊}`. -/
def successes (V : Submodule ℝ (Mat D)) (A : L → Mat D) (q : ℝ)
    (n : ℕ) : Set ℝ :=
  {x | ∃ H : Sheet D L n, valid V H ∧ x = pass A H ⌊(n:ℝ)*q⌋₊}

variable [Nonempty D] [Nonempty L]

/-- The error exponent of the best joint measurement agrees with the
one fixed local design for every strictly subcritical proportion. -/
theorem exponents (hv : traceless V) (ha : source V A) (hf : test V F)
    (hp : 0 < score A F) (hu : score A F ∈ upperBounds (values V A))
    (hq : q ∈ Set.Ico (0 : ℝ) (1 - score A F)) :
    Tendsto (fun n : ℕ => -Real.log (pass A (copies (n:=n) F) ⌊(n:ℝ)*q⌋₊) / n)
        atTop (𝓝 (binaryDivergence q (1-score A F))) ∧
      Tendsto (fun n : ℕ => -Real.log (sSup (successes V A q n)) / n)
        atTop (𝓝 (binaryDivergence q (1-score A F))) := by
  have he : 1-score A F ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨hq.1.trans_lt hq.2,sub_lt_self _ hp⟩
  constructor
  · exact floor_exponent (P := fun n => pass A (copies (n:=n) F) ⌊(n:ℝ)*q⌋₊) he hq
      (fun _ _ _ hj => copies_ge_mass ha hf hj)
      (fun n v ht => quota_discount hv ha (separate hf n) hu _ v ⟨ht.1.le,ht.2⟩)
  · refine supremum_exponent he hq ?_ ?_
    · intro n j _ hj
      exact ⟨_,⟨copies F,separate hf n,rfl⟩,copies_ge_mass ha hf hj⟩
    · rintro n _ ⟨H,hH,rfl⟩ v ht
      exact quota_discount hv ha hH hu _ v ⟨ht.1.le,ht.2⟩

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
