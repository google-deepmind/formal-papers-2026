module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Control.FilterReverse

/-! An energy estimate controls the paper's actual Rayleigh supremum,
including its prescribed value zero for the zero terminal space. -/
public noncomputable section

namespace Papers.arxiv_2610_02983.Physical
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem filterRayleigh_le_of_energy_bound (A : X →L[ℝ] X) (F : Submodule ℝ X)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x ∈ F, inner ℝ (A x) x ≤ C * ‖x‖ ^ 2) :
    filterRayleigh A F ≤ C := by
  classical
  by_cases hF : F=⊥
  · rw [hF,filterRayleigh_bot]
    exact hC
  rw [filterRayleigh,ite_eq_right hF]
  apply csSup_le
  · obtain ⟨x,hx,hx0⟩ := F.ne_bot_iff.mp hF
    exact ⟨rayleigh A.toLinearMap x,x,hx,hx0,rfl⟩
  · rintro r ⟨x,hx,hx0,rfl⟩
    exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx0))).mpr (hb x hx)

end Papers.arxiv_2610_02983.Physical
