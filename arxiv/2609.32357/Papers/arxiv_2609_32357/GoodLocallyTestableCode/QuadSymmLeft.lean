/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/quad_symm_left.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

/-- The left-averaging quadratic form `(u,v) ↦ ∑_a ∑_x u (α_a · x) v x` is symmetric when the list
`α` is closed under inversion through the permutation `η`. -/
theorem quad_symm_left {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι]
    (α : ι → G) (η : ι ≃ ι) (hη : ∀ a, α (η a) = (α a)⁻¹) (u v : G → ℝ) :
    (∑ a, ∑ x, u (α a * x) * v x) = ∑ a, ∑ x, v (α a * x) * u x := by
  calc ∑ a, ∑ x, u (α a * x) * v x
      = ∑ a, ∑ x, u ((α a)⁻¹ * x) * v x := by
        rw [← Equiv.sum_comp η (fun a => ∑ x, u (α a * x) * v x)]
        exact Finset.sum_congr rfl (fun a _ => by rw [hη])
    _ = ∑ a, ∑ x, v (α a * x) * u x := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Equiv.sum_comp (Equiv.mulLeft (α a)) (fun x => u ((α a)⁻¹ * x) * v x)]
        apply Finset.sum_congr rfl
        intro x _
        simp [Equiv.mulLeft, Units.mulLeft_apply, inv_mul_cancel_left, mul_comm]

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
