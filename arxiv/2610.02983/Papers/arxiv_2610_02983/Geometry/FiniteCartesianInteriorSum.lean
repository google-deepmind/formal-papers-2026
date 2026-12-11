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

public import Papers.arxiv_2610_02983.Geometry.CartesianInteriorNodes

/-! Removing the lower coordinate faces from an actual finite rectangular sum.
All omitted terms are zero; no positivity assumption on the grid sizes is needed. -/
public noncomputable section

open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- Embeds an interior Cartesian index into the box index set by adding one in each coordinate. -/
@[expose]
def cartesianInteriorToBox (N : Fin d → ℕ) (a : CartesianInteriorIndex N) :
    ∀ j, Fin (N j) := fun j => ⟨(a j).val+1,by have := (a j).isLt; omega⟩

theorem cartesianInteriorToBox_injective (N : Fin d → ℕ) :
    Function.Injective (cartesianInteriorToBox N) := by
  intro a b hab
  funext j
  apply Fin.ext
  have he := congrArg (fun z : ∀ j, Fin (N j) => (z j).val) hab
  change (a j).val+1=(b j).val+1 at he
  omega

theorem cartesian_sum_zero_faces_to_interior (N : Fin d → ℕ)
    (F : (Fin d → ℤ) → ℝ)
    (hF : ∀ z : ∀ j, Fin (N j), (∃ j, (z j).val = 0) → F (fun j => ((z j).val:ℤ)) = 0) :
    (∑ z : ∀ j, Fin (N j), F (fun j => ((z j).val:ℤ)))=
      ∑ a : CartesianInteriorIndex N, F (cartesianInteriorLatticeIndex N a) := by
  classical
  symm
  apply Fintype.sum_of_injective (cartesianInteriorToBox N) (cartesianInteriorToBox_injective N)
  · intro z hz
    apply hF z
    by_contra hn
    push Not at hn
    let a : CartesianInteriorIndex N := fun j => ⟨(z j).val - 1, by
      have hbound := (z j).isLt
      have hj := hn j
      omega⟩
    apply hz
    refine ⟨a,?_⟩
    funext j
    apply Fin.ext
    change (z j).val-1+1=(z j).val
    have := hn j
    omega
  · intro a
    congr 1

end Papers.arxiv_2610_02983
