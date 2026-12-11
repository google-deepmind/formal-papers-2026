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
public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnLoadMoment

/-! A genuine L² load lift on the original full finite interior-node
space, with its exact normalized-moment right inverse. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The Cartesian Kuhn load reconstructed from nodal values on interior indices and zero
boundary data. -/
@[expose]
def cartesianKuhnLoadLift (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) : SpatialCoordinates d → ℝ :=
  cartesianKuhnLoad o δ hδ N (cartesianInteriorData o δ N f)

theorem cartesianKuhnLoadLift_memLp (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) :
    MemLp (cartesianKuhnLoadLift o δ hδ N f) 2
      (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j))) :=
  (cartesianKuhnLoad_memLp o δ hδ N _).mono_measure Measure.restrict_le_self

/-- The L² class of the Cartesian Kuhn load reconstructed from interior nodal data. -/
@[expose]
def cartesianKuhnLoadLiftLp (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) :
    Lp ℝ 2 (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j))) :=
  (cartesianKuhnLoadLift_memLp o δ hδ N f).toLp (cartesianKuhnLoadLift o δ hδ N f)

theorem cartesianKuhnLoadLiftLp_ae (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) :
    cartesianKuhnLoadLiftLp o δ hδ N f =ᵐ[volume.restrict (openCoordinateBox o (fun j
        => o j+(N j:ℝ)*δ j))]
      cartesianKuhnLoadLift o δ hδ N f :=
  (cartesianKuhnLoadLift_memLp o δ hδ N f).coeFn_toLp

/-- The moments against interior Kuhn hat functions, normalized by the volume of a Cartesian
grid cell. -/
@[expose] def cartesianKuhnMoment (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ)
    (u : Lp ℝ 2 (volume.restrict (openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j)))) :
    CartesianInteriorIndex N → ℝ := fun a =>
  (∏ j, δ j)⁻¹*(∫ x in openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j),
    u x*cartesianKuhnHat o δ hδ N (cartesianInteriorLatticeIndex N a) x)

theorem cartesianKuhnMoment_integrable (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ)
    (u : Lp ℝ 2 (volume.restrict (openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j))))
    (a : CartesianInteriorIndex N) :
    Integrable (fun x => u x*cartesianKuhnHat o δ hδ N (cartesianInteriorLatticeIndex N a) x)
      (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j))) :=
  (Lp.memLp u).integrable_mul ((Lp.memLp (cartesianKuhnHatLp o δ hδ N _)).ae_eq
    (cartesianKuhnHatLp_ae o δ hδ N _))

theorem cartesianKuhnLoadLiftLp_right_inverse (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (f : CartesianInteriorIndex N → ℝ) :
    cartesianKuhnMoment o δ hδ N (cartesianKuhnLoadLiftLp o δ hδ N f)=f := by
  funext a
  change (∏ j, δ j)⁻¹*(∫ x in openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j),
    cartesianKuhnLoadLiftLp o δ hδ N f x*cartesianKuhnHat o δ hδ N
        (cartesianInteriorLatticeIndex N a) x)=f a
  have he := integral_congr_ae ((cartesianKuhnLoadLiftLp_ae o δ hδ N f).mono
    (fun x hx => congrArg (fun v => v*cartesianKuhnHat o δ hδ N
        (cartesianInteriorLatticeIndex N a) x) hx))
  rw [he]
  change (∏ j, δ j)⁻¹*(∫ x in openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j),
    cartesianKuhnLoad o δ hδ N (cartesianInteriorData o δ N f) x*
      cartesianKuhnHat o δ hδ N (cartesianInteriorLatticeIndex N a) x)=f a
  rw [cartesianKuhnLoad_moment_right_inverse o δ hδ N _ _ (cartesianInteriorPoint_mem o δ hδ N a)]
  exact cartesianInteriorData_at_node o δ hδ N f a

theorem cartesianKuhnMoment_surjective (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) : Function.Surjective (cartesianKuhnMoment o δ hδ N) := by
  intro f
  exact ⟨cartesianKuhnLoadLiftLp o δ hδ N f,cartesianKuhnLoadLiftLp_right_inverse o δ hδ N f⟩

end Papers.arxiv_2610_02983
