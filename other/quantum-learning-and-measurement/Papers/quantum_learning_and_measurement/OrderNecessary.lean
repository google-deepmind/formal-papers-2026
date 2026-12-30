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

public import Papers.quantum_learning_and_measurement.OrderQuadratic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two positivity constraints, including singular totals
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {a b c r : ℝ} {t : ℂ} {F : CM}

theorem cube_necessary (p : (plate a b b b r r r).PosSemidef)
    (ha : 0 ≤ a) : 3*r^2 ≤ a*(b-2*r) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    have h₁ : (r : ℂ) = 0 := zero_diagonal p 0 1 (by simp [plate])
    have h₂ : r = 0 := by exact_mod_cast h₁
    simp [h₂]
  · apply le_of_mul_le_mul_left _ (show 0 < 6*a by positivity)
    nlinarith only [cube_quad p (3*r) (-a)]

theorem slice_faces (p : (plate a b c c 0 r r).PosSemidef)
    (h : a = 0 ∨ b = 0) : r = 0 := by
  have g : (r : ℂ) = 0 := by
    rcases h with h|h
    · exact zero_diagonal p 0 2 (by simp [plate,h])
    · have v := zero_diagonal p 6 2 (by simp [plate,h])
      simpa [plate] using v
  exact_mod_cast g

theorem slice_necessary (p : (plate a b c c 0 r r).PosSemidef)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*(a+b)*r^2 ≤ a*b*c := by
  rcases (mul_nonneg ha hb).eq_or_lt with h|h
  · rw [slice_faces p (mul_eq_zero.mp h.symm), ← h]
    simp
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(a*b) by linarith)
    nlinarith only [slice_quad p (-2*r*b) (2*r*a) (a*b)]

theorem full_member (p : F.PosSemidef) (n : Normal F) (h : Reflects F)
    (cy : Cyclic F) : F ∈ jointSet := by
  have ⟨e,ht⟩ := full_plate p n h cy
  have ha : 0 ≤ (F 0 0).re := (Complex.nonneg_iff.mp p.diag_nonneg).1
  have hb : 0 ≤ (F 1 1).re := (Complex.nonneg_iff.mp p.diag_nonneg).1
  refine ⟨_,_,_,⟨ha,hb,norm_nonneg _,ht,?_⟩,e⟩
  obtain ⟨w,hw,ht'⟩ := polar (F 1 0)
  have he := p
  rw [e,← plate_full, ht'] at he
  exact cube_necessary (unsigned hw he) ha

theorem last_member (p : F.PosSemidef) (n : Normal F) (h : Reflects F)
    (sw : Exchanged F) (l : Last F) : F ∈ fixSet := by
  have ⟨e,ht⟩ := final_plate p n h sw l
  have ha : 0 ≤ (F 0 0).re := (Complex.nonneg_iff.mp p.diag_nonneg).1
  have hb : 0 ≤ (F 1 1).re := (Complex.nonneg_iff.mp p.diag_nonneg).1
  have hc : 0 ≤ (F 2 2).re := (Complex.nonneg_iff.mp p.diag_nonneg).1
  obtain ⟨w,hw,ht'⟩ := polar (F 2 0)
  have he := p
  rw [e,← plate_last,ht', ← mul_zero w] at he
  have hp := unsigned hw he
  exact ⟨_,_,_,_,⟨ha,hb,hc,norm_nonneg _,ht,slice_necessary hp ha hb,
    fun v => slice_faces hp (Or.inl (by linarith))⟩,e⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
