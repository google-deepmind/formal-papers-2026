/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Existence of interior overlaps above the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207

/-- Above the detection threshold, the two overlap equations in Appendix A.1 have
a solution with both coordinates strictly between zero and one. -/
theorem exists_informative_overlaps (γx γy r : ℝ) (hx : 0 < γx) (hy : 0 < γy)
    (hr : 0 < r) (hr₁ : r < 1) (hthr : γx * γy < r^2) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      γx*x/(1-x) = r*y/(1-r*x*y) ∧ γy*y/(1-y) = r*x/(1-r*x*y) := by
  -- Solving the first equation for y gives γx*x/d(x). Substituting in the
  -- second equation gives a polynomial whose endpoint values have opposite signs.
  let d (x : ℝ) := r * (1 - x + γx*x^2)
  let F (x : ℝ) := γx*γy*(1-x) - (d x - γx*x) * d x
  have h₀ : F 0 < 0 := by simpa [F, d, sq] using sub_neg.mpr hthr
  have h₁ : 0 < F 1 := by
    have hlt := mul_lt_of_lt_one_left hx hr₁
    simpa [F, d] using mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (mul_pos hr hx)
  have hc : Continuous F := by dsimp [F, d]; fun_prop
  obtain ⟨x, ⟨hx₀, hx₁⟩, hz⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn ⟨h₀,h₁⟩
  have h1x := sub_pos.mpr hx₁
  have hd : 0 < d x := mul_pos hr (add_pos_of_pos_of_nonneg h1x (by positivity))
  have hprod : (d x - γx*x) * d x = γx*γy*(1-x) := (sub_eq_zero.mp hz).symm
  have hgap : 0 < d x - γx*x := by
    apply pos_of_mul_pos_left _ hd.le
    rw [hprod]
    positivity
  let y := γx*x/d x
  have hy₀ : 0 < y := div_pos (mul_pos hx hx₀) hd
  have hy₁ : y < 1 := (div_lt_one hd).mpr (sub_pos.mp hgap)
  have hdy : 1 - y = (d x - γx*x) / d x := by
    simp only [y, sub_div, div_self hd.ne']
  have hδ : 1 - r*x*y = r*(1-x)/d x := by
    dsimp only [y]
    field_simp [hd.ne']
    dsimp [d]
    ring
  refine ⟨x, y, hx₀, hx₁, hy₀, hy₁, ?_, ?_⟩
  · rw [hδ]
    dsimp only [y]
    field_simp
  · calc
      γy*y/(1-y) = γy*(γx*x)/(d x - γx*x) := by
        rw [hdy]
        dsimp only [y]
        field_simp
      _ = x*d x/(1-x) := by
        apply (div_eq_div_iff hgap.ne' h1x.ne').mpr
        linear_combination -x * hprod
      _ = r*x/(1-r*x*y) := by
        rw [hδ]
        field_simp

end Papers.arxiv_2612_50207
