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

public import Papers.quantum_learning_and_measurement.OrderMirror

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The population constraints for a fixed and a coherently chosen last slot
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {F : CM}

theorem half_sum (n : Normal F) (h : Reflects F) :
    (F 0 0).re + (F 1 1).re + (F 2 2).re + (F 3 3).re = 1/2 := by
  have d₄ : F 4 4 = F 3 3 := h 4 4
  have d₅ : F 5 5 = F 2 2 := h 5 5
  have d₆ : F 6 6 = F 1 1 := h 6 6
  have d₇ : F 7 7 = F 0 0 := h 7 7
  have e := congrArg Complex.re (mask000 n)
  simp only [Complex.add_re,Complex.one_re,d₄,d₅,d₆,d₇] at e
  linarith

theorem full_plate (p : F.PosSemidef) (n : Normal F) (h : Reflects F)
    (cy : Cyclic F) :
    F = shape true (F 0 0).re (F 1 1).re (F 1 1).re (F 1 0) ∧
    (F 0 0).re + 3*(F 1 1).re = 1/2 := by
  have d₂ : F 2 2 = F 1 1 := (cy 1 1).symm
  have d₃ : F 3 3 = F 1 1 := (h 3 3).trans (cy 4 4)
  have t₂ : F 2 0 = F 1 0 := (cy 1 0).symm
  have t₄ : F 4 0 = F 1 0 := cy 4 0
  have ht := half_sum n h
  have he := normalized_plate p n h
  rw [d₂,d₃,t₂,t₄,plate_full] at he
  rw [d₂,d₃] at ht
  exact ⟨he,by linarith⟩

theorem final_plate (p : F.PosSemidef) (n : Normal F) (h : Reflects F)
    (sw : Exchanged F) (l : Last F) :
    F = shape false (F 0 0).re (F 1 1).re (F 2 2).re (F 2 0) ∧
    (F 0 0).re + (F 1 1).re + 2*(F 2 2).re = 1/2 := by
  have d₃ : F 3 3 = F 2 2 := (h 3 3).trans (sw 4 4)
  have t₁ := l 1 0 (by decide +kernel)
  have t₄ : F 4 0 = F 2 0 := sw 4 0
  have ht := half_sum n h
  have he := normalized_plate p n h
  rw [d₃,t₁,t₄,plate_last] at he
  rw [d₃] at ht
  exact ⟨he,by linarith⟩

theorem par_plate (p : F.PosSemidef) (n : Normal F) (h : Reflects F)
    (cy : Cyclic F) (d : Diag F) : F ∈ parSet := by
  have ⟨e,ht⟩ := full_plate p n h cy
  rw [d 1 0 (by decide)] at e
  have ha : 0 ≤ (F 0 0).re := (Complex.nonneg_iff.mp p.diag_nonneg).1
  have hb : 0 ≤ (F 1 1).re := (Complex.nonneg_iff.mp p.diag_nonneg).1
  exact ⟨_,_,⟨ha,hb,le_rfl,ht,by simpa using mul_nonneg ha hb⟩,e⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
