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

public import Papers.arxiv_2610_02983.Spatial.SimplexLoadPolynomial
public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnAffineMoment

/-! The actual piecewise affine load uses only interior vertex data.
Shared faces are immaterial for its L² class; the cell formula holds a.e. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The nodal load coefficient at a simplex vertex, equal to the prescribed value in the open
box and zero elsewhere. -/
@[expose] def cartesianKuhnLoadCoefficients (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : SpatialCoordinates d →
      ℝ) (i : CartesianCellIndex N) (k : Fin (d + 1)) : ℝ := by
  classical
  exact if (cartesianFiniteSimplex o δ hδ N i).points k ∈ openCoordinateBox o (fun j
      => o j+(N j:ℝ)*δ j)
  then f ((cartesianFiniteSimplex o δ hδ N i).points k) else 0

/-- The sum of the simplex load polynomials restricted to their respective cells in the
Cartesian triangulation. -/
@[expose]
def cartesianKuhnLoad (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : SpatialCoordinates d → ℝ) (x : SpatialCoordinates d) : ℝ :=
  ∑ i : CartesianCellIndex N, (simplicialCell (cartesianFiniteSimplex o δ hδ N i).points).indicator
    (simplexLoadPolynomial (cartesianFiniteSimplex o δ hδ N i)
      (cartesianKuhnLoadCoefficients o δ hδ N f i)) x

theorem cartesianKuhnLoad_on_cell (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : SpatialCoordinates d → ℝ) (i : CartesianCellIndex N) :
    cartesianKuhnLoad o δ hδ N f =ᵐ[volume.restrict (simplicialCell
        (cartesianFiniteSimplex o δ hδ N i).points)]
      simplexLoadPolynomial (cartesianFiniteSimplex o δ hδ N i)
        (cartesianKuhnLoadCoefficients o δ hδ N f i) := by
  let M := cartesianKuhnPartition o δ hδ N
  filter_upwards [(M.ae_partition (openCoordinateBox_isOpen _ _).measurableSet).filter_mono
    (ae_mono (M.cell_measure_le_domain (openCoordinateBox_isOpen _ _)
      (openCoordinateBox_convex _ _) i)),
    ae_restrict_mem (simplicialCell_measurable (cartesianFiniteSimplex o δ hδ N i).points)]
        with x hx hi
  obtain ⟨j,_,hu⟩ := hx
  have hij := hu i hi
  subst j
  unfold cartesianKuhnLoad
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj => hji (hu j hj)) _
  · simp

theorem cartesianKuhnLoad_memLp (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : SpatialCoordinates d → ℝ) :
    MemLp (cartesianKuhnLoad o δ hδ N f) 2 volume := by
  apply memLp_finsetSum
  intro i _
  rw [memLp_indicator_iff_restrict (simplicialCell_measurable _).nullMeasurableSet]
  let T := cartesianFiniteSimplex o δ hδ N i
  let c := cartesianKuhnLoadCoefficients o δ hδ N f i
  have hc := simplexLoadPolynomial_continuous T c
  obtain ⟨B,hB⟩ := (simplicialCell_compact T.points).exists_bound_of_continuousOn hc.continuousOn
  let : IsFiniteMeasure (volume.restrict (simplicialCell T.points)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
        (simplicialCell_compact T.points).measure_lt_top⟩
  apply MemLp.of_bound hc.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem (simplicialCell_measurable T.points)] with x hx
  exact hB x hx

theorem cartesianKuhnLoad_integrable (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : SpatialCoordinates d → ℝ) :
    Integrable (cartesianKuhnLoad o δ hδ N f) volume := by
  apply integrable_finsetSum
  intro i _
  exact ((simplexLoadPolynomial_continuous _ _).continuousOn.integrableOn_compact
    (simplicialCell_compact _)).integrable_indicator (simplicialCell_measurable _)

theorem cartesianKuhnLoad_mul_hat_integrable (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : SpatialCoordinates d → ℝ) (a : Fin d → ℤ)
    (ha : cartesianGridPoint o δ a ∈ openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j)) :
    Integrable (fun x => cartesianKuhnLoad o δ hδ N f x*cartesianKuhnHat o δ hδ N a x) volume := by
  have he : (fun x => cartesianKuhnLoad o δ hδ N f x*cartesianKuhnHat o δ hδ N a x)=
      (fun x => ∑ i : CartesianCellIndex N,
        (simplicialCell (cartesianFiniteSimplex o δ hδ N i).points).indicator
        (fun x => simplexLoadPolynomial (cartesianFiniteSimplex o δ hδ N i)
          (cartesianKuhnLoadCoefficients o δ hδ N f i) x*cartesianKuhnHat o δ hδ N a x) x) := by
    funext x
    simp only [cartesianKuhnLoad,Finset.sum_mul,Set.indicator_mul_left]
  rw [he]
  apply integrable_finsetSum
  intro i _
  exact (((simplexLoadPolynomial_continuous _ _).mul
    (cartesianKuhnHat_continuous o δ hδ N a ha)).continuousOn.integrableOn_compact
      (simplicialCell_compact _)).integrable_indicator (simplicialCell_measurable _)

end Papers.arxiv_2610_02983
