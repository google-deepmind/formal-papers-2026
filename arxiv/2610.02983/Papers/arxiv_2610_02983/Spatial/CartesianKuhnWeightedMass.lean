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

public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnMassAssembly

/-! Exact assembly of the original weighted diagonal nodal mass. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem cartesianInteriorData_weight (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) (w : SpatialCoordinates d → ℝ)
    (x : SpatialCoordinates d) :
    cartesianInteriorData o δ N (fun a => w (cartesianInteriorPoint o δ N a)*f a) x=
      w x*cartesianInteriorData o δ N f x := by
  classical
  by_cases hx : ∃ a, cartesianInteriorPoint o δ N a=x
  · obtain ⟨a,rfl⟩ := hx
    rw [cartesianInteriorData_at_node o δ hδ N,cartesianInteriorData_at_node o δ hδ N]
  · have hn (a : CartesianInteriorIndex N) : cartesianInteriorPoint o δ N a ≠ x := fun h => hx ⟨a,h⟩
    simp only [cartesianInteriorData,ite_eq_right (hn _),Finset.sum_const_zero,mul_zero]

theorem cartesianKuhn_weighted_mass_assembly (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) (w : SpatialCoordinates d → ℝ) :
    (∑ i : CartesianCellIndex N,
      (volume.real (simplicialCell (cartesianFiniteSimplex o δ hδ N i).points)/(d+1:ℝ))*
      (∑ k, (w ((cartesianFiniteSimplex o δ hδ N i).points k)*
        cartesianInteriorData o δ N f ((cartesianFiniteSimplex o δ hδ N i).points k))^2))=
      (∏ j, δ j)*(∑ a, (w (cartesianInteriorPoint o δ N a)*f a)^2) := by
  have h := cartesianKuhn_vertex_mass_sq_assembly o δ hδ N
    (fun a => w (cartesianInteriorPoint o δ N a)*f a)
  simpa only [cartesianInteriorData_weight o δ hδ N] using h

end Papers.arxiv_2610_02983
