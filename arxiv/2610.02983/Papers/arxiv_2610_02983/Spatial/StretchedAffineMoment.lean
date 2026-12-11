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

public import Papers.arxiv_2610_02983.Spatial.StretchedFirstMoment
public import Papers.arxiv_2610_02983.Spatial.StretchedLoadLift
public import Papers.arxiv_2610_02983.Spatial.BoundedAffineSobolev

/-! The actual mass-normalized moment tested on every affine function on the physical box. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}
namespace TensorGrid
variable (G : TensorGrid d)

/-- Evaluation of the exact normalized moment on every affine function, including the
zeroth-moment mass defect and the actual centered vector first moment. -/
theorem moment_affine_identity (i : CartesianInteriorIndex G.count)
    (p : SpatialCoordinates d →ᵃ[ℝ] ℝ) :
    let m := G.mass (cartesianInteriorLatticeIndex G.count i)
    let xᵢ := G.node (cartesianInteriorLatticeIndex G.count i)
    m * (G.moment (boundedAffineLp (openCoordinateBox_isBounded _ _) p) i - p xᵢ) =
      (G.hatMass i-m)*p xᵢ + p.linear.toContinuousLinearMap (G.hatVectorMoment i) := by
  intro m xᵢ
  let u : Lp ℝ 2 (volume.restrict G.domain) :=
    boundedAffineLp (openCoordinateBox_isBounded _ _ : Bornology.IsBounded G.domain) p
  let φ := G.reconstruction (fun j => if i = j then 1 else 0)
  let L := p.linear.toContinuousLinearMap
  have hu := boundedAffineLp_ae (openCoordinateBox_isBounded _ _ : Bornology.IsBounded G.domain) p
  have hlin (x : SpatialCoordinates d) : L (x-xᵢ) = p x-p xᵢ := p.linear_apply_vsub x xᵢ
  have hrepr : inner ℝ u φ =
      ∫ x in G.domain, φ x*p xᵢ+L (φ x • (x-xᵢ)) := by
    change (∫ x in G.domain, inner ℝ (u x) (φ x)) = _
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [show u x = p x from hx, RCLike.inner_apply, conj_trivial, map_smul]
    change φ x * p x = φ x * p xᵢ + φ x * L (x-xᵢ)
    rw [hlin]
    ring
  have h1 : Integrable φ (volume.restrict G.domain) := (Lp.memLp φ).integrable (by norm_num)
  have h2 := G.hatVectorMoment_integrable i
  rw [integral_add (h1.mul_const _) (L.integrable_comp h2), integral_mul_const,
    L.integral_comp_comm h2] at hrepr
  change inner ℝ u φ = G.hatMass i * p xᵢ + L (G.hatVectorMoment i) at hrepr
  change m*(m⁻¹*inner ℝ u φ - p xᵢ) = _
  rw [hrepr]
  have hm : m ≠ 0 := (G.mass_pos i).ne'
  field_simp [hm]
  ring

end TensorGrid
namespace ChartFamily
variable (F : ChartFamily d)

/-- The actual mass-normalized affine-moment error is quadratic, with its correct
dependence on the nodal value and slope, uniformly at all interior nodes. -/
theorem physical_affine_moment_estimate :
    ∃ C ≥ (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 ≤ h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      ∀ (i : CartesianInteriorIndex N) (p : SpatialCoordinates d →ᵃ[ℝ] ℝ),
        let G := F.grid N
        let xᵢ := G.node (cartesianInteriorLatticeIndex N i)
        |G.moment (boundedAffineLp (openCoordinateBox_isBounded _ _) p) i - p xᵢ| ≤
          C*h^2*(|p xᵢ| + ‖p.linear.toContinuousLinearMap‖) := by
  obtain ⟨A,hA,HA⟩ := F.physical_hat_mass_defect
  obtain ⟨B,hB,HB⟩ := F.physical_hat_vector_moment
  let C := max A B
  refine ⟨C, hA.trans (le_max_left _ _), ?_⟩
  intro N h hh hmesh i p G xᵢ
  let m := G.mass (cartesianInteriorLatticeIndex N i)
  have hm : 0 < m := G.mass_pos i
  let L := p.linear.toContinuousLinearMap
  let e := G.moment (boundedAffineLp (openCoordinateBox_isBounded _ _) p) i - p xᵢ
  have he : m*e = (G.hatMass i-m)*p xᵢ + L (G.hatVectorMoment i) := G.moment_affine_identity i p
  have hm' : |G.hatMass i-m| ≤ C*h^2*m :=
    (HA N h hh hmesh i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hm.le)
  have hv : ‖G.hatVectorMoment i‖ ≤ C*h^2*m :=
    (HB N h hh hmesh i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hm.le)
  change |e| ≤ _
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    m*|e| = |m*e| := by rw [abs_mul, abs_of_pos hm]
    _ ≤ |G.hatMass i-m| * |p xᵢ| + ‖L‖ * ‖G.hatVectorMoment i‖ := by
      rw [he]
      apply (abs_add_le _ _).trans
      exact add_le_add (abs_mul _ _).le (L.le_opNorm _)
    _ ≤ (C*h^2*m) * |p xᵢ| + ‖L‖ * (C*h^2*m) := add_le_add
      (mul_le_mul_of_nonneg_right hm' (abs_nonneg _)) (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    _ = _ := by ring

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
