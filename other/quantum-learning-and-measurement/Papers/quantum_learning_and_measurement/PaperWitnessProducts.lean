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

public import Papers.quantum_learning_and_measurement.LearnBridgeProductSharp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! A finite signed-translation chain with two factors, and a violation of a
linear bound on the same family. -/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section
namespace QuantumLearning.PaperWitness.Products

open ProductTest ProductTest.Sharp

/-- Abbreviation for `Fin 2`. -/
abbrev I := Fin 2

theorem bounded :
    0 < oneNorm (law I 2) (table I 2) ∧
    oneNorm (law I 2) (table I 2) ≤ Real.sqrt (squareMean (law I 2) (table I 2)) ∧
    Real.sqrt (squareMean (law I 2) (table I 2)) ≤ rate 2 (iota (law I 2) (table I 2)) := by
  have h : Contracts (chain I 2) := fun _ x => shift_bound x
  have m : pointwise (chain I 2) := fun _ _ => (measurable_of_countable _).stronglyMeasurable
  have hp : ∀ i, IsProbabilityMeasure (law I 2 i) := by intro i; unfold law; infer_instance
  refine ⟨?_,ProductTest.product (law I 2) (by decide) h m final_one.le initial_one.le⟩
  rw [table_one]
  exact level_pos

theorem sharp :
    ∃ k : ℕ, let J := Fin (k+1);
      2 * iota (law J 2) (table J 2) < oneNorm (law J 2) (table J 2) ∧
      Real.sqrt (squareMean (law J 2) (table J 2)) ≤ rate 2 (iota (law J 2) (table J 2)) := by
  obtain ⟨k,h,m,v,w,hx⟩ := Sharp.sharp (n := 2) (α := 1) (C := 2)
    (by decide) (by norm_num) (by norm_num)
  have hp : ∀ i, IsProbabilityMeasure (law (Fin (k+1)) 2 i) := by
    intro i
    unfold law
    infer_instance
  rw [Real.rpow_one] at hx
  exact ⟨k,hx,(ProductTest.product (law (Fin (k+1)) 2) (by decide) h m v.le w.le).2⟩


end QuantumLearning.PaperWitness.Products
end

end Papers.quantum_learning_and_measurement
