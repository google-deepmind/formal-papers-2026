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

public import Papers.arxiv_2610_02983.Spatial.FixedSpacetimeCellStrongConvergence

/-! The original a.e. bounded potential, its true averaged reconstruction,
   and strong L² consistency. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Papers.arxiv_2610_02983
namespace BoundedMultiplier
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

/-- The L² class of the scalar function represented by a bounded multiplier on a finite measure
space. -/
@[expose]
def toL2 (b : BoundedMultiplier ν) : Lp ℝ 2 ν :=
  (MemLp.of_bound b.measurable b.bound (by
    simpa only [Real.norm_eq_abs] using b.bounded)).toLp b.value

theorem toL2_ae (b : BoundedMultiplier ν) : b.toL2 =ᵐ[ν] b.value := MemLp.coeFn_toLp _

end BoundedMultiplier
variable {d : ℕ}

theorem cartesianSpacetimePotential_eq_projection (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (g : TimeGrid)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod
      (volume.restrict (openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j))))) :
    (cartesianSpacetimePotential o δ hδ N g b).toL2=
      cartesianSpacetimeCellIsometry o δ hδ N g
        ((cartesianSpacetimeCellIsometry o δ hδ N g).toContinuousLinearMap.adjoint b.toL2) := by
  let E := cartesianSpacetimeCellIsometry o δ hδ N g
  have hcoeff a : (E.toContinuousLinearMap.adjoint b.toL2) a=cartesianAveragedPotential o δ N g b
      a.1 a.2 := by
    rw [cartesianSpacetimeCellIsometry_adjoint_average,
        cartesianAveragedPotential_product_formula o δ hδ N g b a]
    apply congrArg ((g.dt*(∏ j, δ j))⁻¹ * ·)
    exact integral_congr_ae (ae_restrict_of_ae b.toL2_ae)
  apply Lp.ext
  filter_upwards [(cartesianSpacetimePotential o δ hδ N g b).toL2_ae,
    finiteCellLinear_ae (cartesianSpacetimeCell o δ N g) (cartesianSpacetimeCell_measurable o δ N g)
      (mul_pos g.dt_pos (Finset.prod_pos (fun j _ => hδ j)))
        (E.toContinuousLinearMap.adjoint b.toL2)] with x hb hE
  rw [hb]
  change finiteCellFunction (cartesianSpacetimeCell o δ N g)
    (fun a => cartesianAveragedPotential o δ N g b a.1 a.2) x=
      (finiteCellLinear (cartesianSpacetimeCell o δ N g) (cartesianSpacetimeCell_measurable o δ N g)
        (mul_pos g.dt_pos (Finset.prod_pos (fun j _ => hδ j)))
        (E.toContinuousLinearMap.adjoint b.toL2)) x
  rw [hE]
  simp only [finiteCellFunction,hcoeff]

/-- The piecewise constant potential reconstructed from Cartesian spacetime cell averages on the
fixed cylinder. -/
@[expose]
def fixedSpacetimePotential (T : ℝ) (lo hi δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (hbox : ∀ j, lo j + (N j : ℝ) * δ j = hi j) (g : TimeGrid) (hT : g.period = T)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict
        (openCoordinateBox lo hi)))) :
    BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict (openCoordinateBox lo hi)))
      := by
  have he := funext hbox
  subst hi
  subst T
  exact cartesianSpacetimePotential lo δ hδ N g b

theorem fixedSpacetimePotential_bound (T : ℝ) (lo hi δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (hbox : ∀ j, lo j + (N j : ℝ) * δ j = hi j) (g : TimeGrid) (hT : g.period = T)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict
        (openCoordinateBox lo hi)))) :
    (fixedSpacetimePotential T lo hi δ hδ N hbox g hT b).bound=b.bound := by
  have he := funext hbox
  subst hi
  subst T
  exact cartesianSpacetimePotential_bound lo δ hδ N g b

theorem fixedSpacetimePotential_eq_projection (T : ℝ) (lo hi δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (hbox : ∀ j, lo j + (N j : ℝ) * δ j = hi j) (g : TimeGrid) (hT : g.period = T)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict
        (openCoordinateBox lo hi)))) :
    (fixedSpacetimePotential T lo hi δ hδ N hbox g hT b).toL2=
      fixedSpacetimeCellIsometry T lo hi δ hδ N hbox g hT
        ((fixedSpacetimeCellIsometry T lo hi δ hδ N hbox g hT).toContinuousLinearMap.adjoint b.toL2)
          := by
  have he := funext hbox
  subst hi
  subst T
  exact cartesianSpacetimePotential_eq_projection lo δ hδ N g b

theorem cartesianAveragedPotential_strong_convergence (T : ℝ) (hTpos : 0 ≤ T) (lo hi : Fin d → ℝ)
    (δ : ℕ → Fin d → ℝ) (hδ : ∀ n j, 0 < δ n j) (N : ℕ → Fin d → ℕ)
    (hN : ∀ n j, 0 < N n j) (hbox : ∀ n j, lo j + (N n j : ℝ) * δ n j = hi j)
    (g : ℕ → TimeGrid) (hT : ∀ n, (g n).period = T)
    (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (hstep : ∀ n j, δ n j ≤ h n)
    (hlim : Tendsto h atTop (𝓝 0)) (htlim : Tendsto (fun n => (g n).dt) atTop (𝓝 0))
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict
        (openCoordinateBox lo hi)))) :
    Tendsto (fun n => (fixedSpacetimePotential T lo hi (δ n) (hδ n) (N n) (hbox n) (g n)
        (hT n) b).toL2)
      atTop (𝓝 b.toL2) := by
  simp_rw [fixedSpacetimePotential_eq_projection]
  exact fixedSpacetimeCell_average_strong_convergence T hTpos lo hi δ hδ N hN hbox g hT h hh hstep
      hlim htlim b.toL2

end Papers.arxiv_2610_02983
