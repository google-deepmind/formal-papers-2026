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

public import Papers.quantum_learning_and_measurement.OrderPlate
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Complementary pairs force the signed cube pattern
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {F : CM}

theorem equal_zero {x y : ℂ} (h : x + y = 0) (e : x = y) : x = 0 ∧ y = 0 := by
  rw [← e] at h ⊢
  have hx : x = 0 := by linear_combination h/2
  exact ⟨hx,hx⟩

theorem alternating {x y z w : ℂ} (h : x + y + z + w = 0) (e : x = w) (f : y = z) :
    y = -x ∧ z = -x ∧ w = x := by
  rw [← e, ← f] at h ⊢
  have hy : y = -x := by linear_combination h/2
  exact ⟨hy,hy,rfl⟩

theorem diag_real (p : F.PosSemidef) (i : Ix) :
    F i i = ((F i i).re : ℂ) := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp p.diag_nonneg).2.symm

theorem normalized_plate (p : F.PosSemidef) (n : Normal F) (h : Reflects F) :
    F = plate (F 0 0).re (F 1 1).re (F 2 2).re (F 3 3).re (F 1 0) (F 2 0) (F 4 0) := by
  obtain ⟨h51,h62,h73⟩ := alternating (mask200 n) (h 4 0) (h 5 1)
  obtain ⟨h41,h63⟩ := equal_zero (mask201 n) (h 4 1)
  obtain ⟨h50,h72⟩ := equal_zero (mask202 n) (h 5 0)
  obtain ⟨h42,h53⟩ := equal_zero (mask210 n) (h 4 2)
  have h43 := mask211 n
  have h52 := mask212 n
  obtain ⟨h60,h71⟩ := equal_zero (mask220 n) (h 6 0)
  have h61 := mask221 n
  have h70 := mask222 n
  obtain ⟨h32,h54,h76⟩ := alternating (mask002 n) (h 1 0) (h 3 2)
  obtain ⟨h31,h64,h75⟩ := alternating (mask020 n) (h 2 0) (h 3 1)
  obtain ⟨h21,h65⟩ := equal_zero (mask021 n) (h 2 1)
  obtain ⟨h30,h74⟩ := equal_zero (mask022 n) (h 3 0)
  ext i j
  fin_cases i <;> fin_cases j
  · exact diag_real p 0
  · exact (p.isHermitian.apply 0 1).symm
  · exact (p.isHermitian.apply 0 2).symm
  · simpa [plate,h30] using (p.isHermitian.apply 0 3).symm
  · exact (p.isHermitian.apply 0 4).symm
  · simpa [plate,h50] using (p.isHermitian.apply 0 5).symm
  · simpa [plate,h60] using (p.isHermitian.apply 0 6).symm
  · simpa [plate,h70] using (p.isHermitian.apply 0 7).symm
  · rfl
  · exact diag_real p 1
  · simpa [plate,h21] using (p.isHermitian.apply 1 2).symm
  · simpa [plate,h31] using (p.isHermitian.apply 1 3).symm
  · simpa [plate,h41] using (p.isHermitian.apply 1 4).symm
  · simpa [plate,h51] using (p.isHermitian.apply 1 5).symm
  · simpa [plate,h61] using (p.isHermitian.apply 1 6).symm
  · simpa [plate,h71] using (p.isHermitian.apply 1 7).symm
  · rfl
  · exact h21
  · exact diag_real p 2
  · simpa [plate,h32] using (p.isHermitian.apply 2 3).symm
  · simpa [plate,h42] using (p.isHermitian.apply 2 4).symm
  · simpa [plate,h52] using (p.isHermitian.apply 2 5).symm
  · simpa [plate,h62] using (p.isHermitian.apply 2 6).symm
  · simpa [plate,h72] using (p.isHermitian.apply 2 7).symm
  · exact h30
  · exact h31
  · exact h32
  · exact diag_real p 3
  · simpa [plate,h43] using (p.isHermitian.apply 3 4).symm
  · simpa [plate,h53] using (p.isHermitian.apply 3 5).symm
  · simpa [plate,h63] using (p.isHermitian.apply 3 6).symm
  · simpa [plate,h73] using (p.isHermitian.apply 3 7).symm
  · rfl
  · exact h41
  · exact h42
  · exact h43
  · exact (h 4 4).trans (diag_real p 3)
  · simpa [plate,h54] using (p.isHermitian.apply 4 5).symm
  · simpa [plate,h64] using (p.isHermitian.apply 4 6).symm
  · simpa [plate,h74] using (p.isHermitian.apply 4 7).symm
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact (h 5 5).trans (diag_real p 2)
  · simpa [plate,h65] using (p.isHermitian.apply 5 6).symm
  · simpa [plate,h75] using (p.isHermitian.apply 5 7).symm
  · exact h60
  · exact h61
  · exact h62
  · exact h63
  · exact h64
  · exact h65
  · exact (h 6 6).trans (diag_real p 1)
  · simpa [plate,h76] using (p.isHermitian.apply 6 7).symm
  · exact h70
  · exact h71
  · exact h72
  · exact h73
  · exact h74
  · exact h75
  · exact h76
  · exact (h 7 7).trans (diag_real p 0)

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
