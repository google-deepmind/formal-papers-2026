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

public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnLoadLift

/-! The original reconstruction is the finite sum of actual interior-node
hats, with the exact local nodal interpolation formula. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The piecewise affine reconstruction formed from the interior nodal values and their Kuhn hat
functions. -/
@[expose] def cartesianKuhnReconstruction (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) (x : SpatialCoordinates d) : ℝ :=
  ∑ a, f a*cartesianKuhnHat o δ hδ N (cartesianInteriorLatticeIndex N a) x

theorem cartesianKuhnReconstruction_on_cell (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) (i : CartesianCellIndex N)
    {x : SpatialCoordinates d} (hx : x ∈ simplicialCell (cartesianFiniteSimplex o δ hδ N i).points)
      :
    cartesianKuhnReconstruction o δ hδ N f x=
      simplexNodalInterpolant (cartesianFiniteSimplex o δ hδ N i)
        (fun k => cartesianInteriorData o δ N f ((cartesianFiniteSimplex o δ hδ N i).points k)) x :=
            by
  classical
  simp only [cartesianKuhnReconstruction,cartesianKuhnHat_on_cell o δ hδ N _ i hx,
    simplexNodalInterpolant_apply,cartesianInteriorData]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  simp only [cartesianInteriorPoint,eq_comm]
  rfl

theorem cartesianKuhnReconstruction_continuous (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) :
    Continuous (cartesianKuhnReconstruction o δ hδ N f) := by
  apply continuous_finsetSum
  intro a _
  exact continuous_const.mul (cartesianKuhnHat_continuous o δ hδ N _
      (cartesianInteriorPoint_mem o δ hδ N a))

theorem cartesianKuhnReconstruction_compact (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) :
    HasCompactSupport (cartesianKuhnReconstruction o δ hδ N f) := by
  have h : HasCompactSupport (∑ a : CartesianInteriorIndex N,
      (fun x => f a*cartesianKuhnHat o δ hδ N (cartesianInteriorLatticeIndex N a) x)) := by
    apply HasCompactSupport.finset_sum
    intro a _
    exact (cartesianKuhnHat_compact o δ hδ N _).mul_left
  convert h using 1
  funext x
  simp only [cartesianKuhnReconstruction,Finset.sum_apply]

theorem cartesianKuhnReconstruction_memLp (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) :
    MemLp (cartesianKuhnReconstruction o δ hδ N f) 2 volume :=
  (cartesianKuhnReconstruction_continuous o δ hδ N f).memLp_of_hasCompactSupport
    (cartesianKuhnReconstruction_compact o δ hδ N f)

theorem cartesianKuhnReconstruction_sq_integrable (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) :
    Integrable (fun x => (cartesianKuhnReconstruction o δ hδ N f x)^2) volume := by
  convert (cartesianKuhnReconstruction_memLp o δ hδ N f).integrable_mul
    (cartesianKuhnReconstruction_memLp o δ hδ N f) using 1
  funext x
  exact sq _

end Papers.arxiv_2610_02983
