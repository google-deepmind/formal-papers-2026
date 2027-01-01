/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/gb_matExt_agree.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.GbExtDefs

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

/-- `matExt A B (opVec T₁) (opVec T₂)` agrees with `x` on the rectangle `A × B`: on that
rectangle the extension operators act as the identity, so the double sum collapses onto the
single entry `x (i, j)`. -/
theorem gb_matExt_agree {D : ℕ} {CA CB : Submodule (ZMod 2) (Fin D → ZMod 2)}
    (A B : Finset (Fin D)) (T₁ : GB.ExtOp CA A) (T₂ : GB.ExtOp CB B)
    (x : Fin D × Fin D → ZMod 2) {i j : Fin D} (hi : i ∈ A) (hj : j ∈ B) :
    GB.matExt A B (GB.opVec T₁) (GB.opVec T₂) x (i, j) = x (i, j) := by
  rw [GB.matExt_apply]
  -- On the rectangle the extension operators act as the identity:
  -- `opVec T₁ i' i = if i = i' then 1 else 0` for `i ∈ A`, and similarly for `T₂`.
  have h1 : ∀ i' : Fin D, GB.opVec T₁ i' i = (if i = i' then (1 : ZMod 2) else 0) :=
    fun i' => T₁.opVec_agree hi
  have h2 : ∀ j' : Fin D, GB.opVec T₂ j' j = (if j = j' then (1 : ZMod 2) else 0) :=
    fun j' => T₂.opVec_agree hj
  simp only [h1, h2]
  -- The double sum then collapses onto `(i, j) ∈ A × B`.
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd hj h
  · intro i' _ hne
    simp [Ne.symm hne]
  · intro h
    exact absurd hi h

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
