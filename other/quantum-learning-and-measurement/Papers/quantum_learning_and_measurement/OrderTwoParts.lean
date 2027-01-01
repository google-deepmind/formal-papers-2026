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

public import Papers.quantum_learning_and_measurement.OrderAllocate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Each part has an admissible final call and diagonal first marginal
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



/-- `Ready` is given by `Last F ∧ ∀ i j, i ≠ j → layers F i j = 0`. -/
def Ready (F : CM) : Prop := Last F ∧ ∀ i j, i ≠ j → layers F i j = 0

theorem ready_across (a b c d : ℝ) (x y z : ℂ) (s : Ix → ℝ) :
    Ready (rotate (across (plate a b c d x y z) s)) := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [rotate,turn,across,plate,low] at *
  · intro i j h
    rw [layers,Fin.sum_univ_two]
    simp only [Matrix.add_apply,layer,Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [place,rotate,turn,across,plate,low] at *

theorem ready_within (a b c d : ℝ) (x y z : ℂ) (s : Ix → ℝ) :
    Ready (plate a b c d x y z - across (plate a b c d x y z) s) := by
  constructor
  · intro i j h
    have e : i ≠ j := fun he => h (congrArg low he)
    simp [across,h,e]
  · intro i j h
    rw [layers,Fin.sum_univ_two]
    simp only [Matrix.add_apply,layer,Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [place,across,plate,low] at *

theorem two_parts {F : CM} (p : F.PosSemidef) (q : Normal F) (r : Reflects F) :
    ∃ A B : CM, A.PosSemidef ∧ B.PosSemidef ∧ Ready A ∧ Ready (rotate B) ∧ A + B = F := by
  obtain ⟨s,hs,k⟩ := budget_plate ((normalized_plate p q r) ▸ p :
    (plate (F 0 0).re (F 1 1).re (F 2 2).re (F 3 3).re (F 1 0) (F 2 0) (F 4 0)).PosSemidef)
  rw [← normalized_plate p q r] at k
  obtain ⟨u,v⟩ := allocate p hs k
  refine ⟨_,_,u,v,?_,?_,sub_add_cancel _ _⟩
  · rw [normalized_plate p q r]
    exact ready_within _ _ _ _ _ _ _ _
  · rw [normalized_plate p q r]
    exact ready_across _ _ _ _ _ _ _ _

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
