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

public import Papers.arxiv_2610_02983.Weights.ScaledNodalResidual

/-! All three original nodal residual estimates hold for the same genuine
weak residual and nodal test, including the inverse mesh-size weight. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

private theorem nodal_residual_squared_map
    {S : Set (SpatialCoordinates d)} (hS : IsOpen S) [IsFiniteMeasure (volume.restrict S)]
    {ι : Type*} [Fintype ι] (M : SimplicialPartition S ι) (hM : M.FaceMatching)
    (ρ : SpatialProfile (volume.restrict S)) (w : TimeWeight) (τ t η : ℝ)
    (f : SpatialCoordinates d → ℝ) (u e : Lp ℝ 2 (volume.restrict S))
    (hval : u = M.nodalLp hS.measurableSet hM f)
    (he : e =ᵐ[volume.restrict S]
      M.nodalProductResidual (allowedSquaredWeight ρ.value (w.q t) τ η) f) :
    let σ := (ρ.scaled η).multiplier w τ t
    e = (σ.mul σ).map u -
      M.nodalLp hS.measurableSet hM
        (fun x => allowedSquaredWeight ρ.value (w.q t) τ η x * f x) := by
  let σ := (ρ.scaled η).multiplier w τ t
  have hw : allowedSquaredWeight ρ.value (w.q t) τ η = (σ.mul σ).value := by
    funext x
    rw [allowedSquaredWeight_multiplier_value]
    change (σ.value x)^2 = σ.value x * σ.value x
    exact sq _
  rw [hw] at he ⊢
  exact M.nodalProductResidual_lp hS.measurableSet hM (σ.mul σ) f u e hval he

private theorem nodal_weighted_integrals
    {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hc : Convex ℝ S)
    [IsFiniteMeasure (volume.restrict S)] {ι : Type*} [Fintype ι]
    (M : SimplicialPartition S ι) (hM : M.FaceMatching)
    (ρ : SpatialProfile (volume.restrict S)) (w : TimeWeight) (τ t η : ℝ)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (f : SpatialCoordinates d → ℝ)
    (hval : WeakSobolevJet.value u = M.nodalLp hS.measurableSet hM f) :
    let W := allowedSquaredWeight ρ.value (w.q t) τ η
    let σ := (ρ.scaled η).multiplier w τ t
    (∫ x in S, W x * (M.nodalFunction f x)^2) = (σ.seminorm (WeakSobolevJet.value u))^2 ∧
      (∫ x in S, W x * ‖derivativeOneFiber (fderiv ℝ (M.nodalFunction f) x)‖^2) =
        (σ.seminorm (WeakSobolevJet.field 1 u))^2 := by
  constructor
  · rw [allowed_weight_sq_integral,hval]
    apply integral_congr_ae
    filter_upwards [M.nodalLp_ae hS.measurableSet hM f] with x hx
    rw [hx,Real.norm_eq_abs,sq_abs]
  · rw [allowed_weight_sq_integral]
    apply integral_congr_ae
    filter_upwards [M.nodal_representation_weak_gradient hS hc hM u f hval] with x hx
    rw [hx]

theorem allowed_full_nodal_scaled_norms
    {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hc : Convex ℝ S)
    (hcompact : IsCompact (closure S)) (ρ : SpatialProfile (volume.restrict S))
    (hρ : ContDiffOn ℝ 2 ρ.value (closure S)) {κ c : ℝ} (hκ : 0 ≤ κ) (hcpos : 0 < c)
    [IsFiniteMeasure (volume.restrict S)] :
    ∃ C > (0:ℝ), ∀ {ι : Type*} [Fintype ι] (M : SimplicialPartition S ι),
    M.FaceMatching → M.BoundaryFitted →
    ∀ (w : TimeWeight) (τ t η : ℝ), 1 ≤ w.q t → |η|=1 → M.maxDiameter*w.q t ≤ 1 →
    ∀ (a : ι → SpatialCoordinates d) (r ℓ : ι → ℝ),
      (∀ i, 0 < r i) → (∀ i, Metric.ball (a i) (r i) ⊆ M.cell i) →
      (∀ i, M.cellDiameter i ≤ κ*r i) →
      (∀ i, 0 < ℓ i) → (∀ i, c*M.cellDiameter i ≤ ℓ i) →
    ∀ u : WeakSobolevJet d 1 (volume.restrict S) S,
      WeakSobolevJet.value u ∈ M.conformingSpace (dirichletSubspace S) →
    ∃ (I : Lp ℝ 2 (volume.restrict S)) (e : WeakSobolevJet d 1 (volume.restrict S) S),
      I ∈ M.conformingSpace (dirichletSubspace S) ∧
      let σ := (ρ.scaled η).multiplier w τ t
      let ξ := (ρ.scaled (-η)).multiplier w (-τ) t
      let energy := (w.q t)^4*(σ.seminorm (WeakSobolevJet.value u))^2+
        (w.q t)^2*(σ.seminorm (WeakSobolevJet.field 1 u))^2
      WeakSobolevJet.value e=(σ.mul σ).map (WeakSobolevJet.value u)-I ∧
      (ξ.seminorm (WeakSobolevJet.value e))^2 ≤ C*M.maxDiameter^4*energy ∧
      (ξ.seminorm (WeakSobolevJet.field 1 e))^2 ≤ C*M.maxDiameter^2*energy ∧
      ((M.inverseWeight ℓ ξ).seminorm (WeakSobolevJet.value e))^2 ≤ C*M.maxDiameter^2*energy := by
  have hExistsC₁ := allowedSquaredWeight_full_weak_residual hS hc hcompact hρ hκ
  let C₁ := hExistsC₁.choose
  have hC₁ := hExistsC₁.choose_spec.1
  have hResidualBound := allowed_scaled_nodal_residual hS hc hcompact ρ hρ hκ hcpos
  let C₂ := hResidualBound.choose
  have hResidualBoundSpec := hResidualBound.choose_spec
  have hC₂ := hResidualBoundSpec.1
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro ι _ M hM hB w τ t η hq hη hsmall a r ℓ hr hball hshape hℓ hscale u hu
  have hNodalWitness :=
    hExistsC₁.choose_spec.2 M hM hB (w.q t) hq τ η hη hsmall a r hr hball hshape u hu
  let f := hNodalWitness.choose
  have hNodalWitnessSpec := hNodalWitness.choose_spec
  let e := hNodalWitnessSpec.choose
  have hNodalWitnessSpecSpec := hNodalWitnessSpec.choose_spec
  have hval := hNodalWitnessSpecSpec.2.1
  have he := hNodalWitnessSpecSpec.2.2.1
  have hI := hNodalWitnessSpecSpec.2.2.2.1
  have hvalue := hNodalWitnessSpecSpec.2.2.2.2.1
  have hgradient := hNodalWitnessSpecSpec.2.2.2.2.2
  let σ := (ρ.scaled η).multiplier w τ t
  let ξ := (ρ.scaled (-η)).multiplier w (-τ) t
  let I := M.nodalLp hS.measurableSet hM (fun x => allowedSquaredWeight ρ.value (w.q t) τ η x*f x)
  let energy := (w.q t)^4*(σ.seminorm (WeakSobolevJet.value u))^2+
    (w.q t)^2*(σ.seminorm (WeakSobolevJet.field 1 u))^2
  have henergy : 0 ≤ energy := by dsimp only [energy]; positivity
  have hmap := nodal_residual_squared_map hS M hM ρ w τ t η f
    (WeakSobolevJet.value u) (WeakSobolevJet.value e) hval he
  have hzero : (ξ.seminorm (WeakSobolevJet.value e))^2 ≤ C₁*M.maxDiameter^4*energy := by
    dsimp only [ξ,energy,σ]
    rw [allowed_inverse_weight_sq_integral,allowed_weight_sq_integral,allowed_weight_sq_integral]
    simpa only [Real.norm_eq_abs,sq_abs] using hvalue
  have hfirst : (ξ.seminorm (WeakSobolevJet.field 1 e))^2 ≤ C₁*M.maxDiameter^2*energy := by
    dsimp only [ξ,energy,σ]
    rw [allowed_inverse_weight_sq_integral,allowed_weight_sq_integral,allowed_weight_sq_integral]
    simpa only [Real.norm_eq_abs,sq_abs] using hgradient
  have hmesh : ((M.inverseWeight ℓ ξ).seminorm (WeakSobolevJet.value e))^2 ≤
    C₂*M.maxDiameter^2*energy := by
    have hb := hResidualBoundSpec.2 M hM w τ t η hq hη hsmall a r ℓ hr hball hshape hℓ hscale f
        (WeakSobolevJet.value e) he
    have henergy_eq := nodal_weighted_integrals hS hc M hM ρ w τ t η u f hval
    dsimp only at hb
    rw [henergy_eq.1,henergy_eq.2] at hb
    exact hb
  refine ⟨I,e,hI,hmap,?_,?_,?_⟩
  · exact hzero.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le)
        (pow_nonneg M.maxDiameter_nonneg 4)) henergy)
  · exact hfirst.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (sq_nonneg _)) henergy)
  · exact hmesh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (sq_nonneg _)) henergy)

end Papers.arxiv_2610_02983
