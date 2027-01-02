/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedSphereCoordinates
import Mathlib.Tactic

/-! # Weighted posterior second moments in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory

variable {p q : ℕ}
local notation "I" => Fin (p+1)
local notation "J" => Fin (q+1)
local notation "E" => EuclideanSpace ℝ I
local notation "F" => EuclideanSpace ℝ J
local notation "Θ" => SphericalParameters p q
local notation "A" => Matrix (I ⊕ J) (I ⊕ J) ℝ
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "W" => (fun θ : Θ ↦ posteriorJoined (U θ) (V θ))

/-- The entries of the weighted second moment of the stacked directions. -/
noncomputable def posteriorWeightedSecondMoment (μ : Measure Θ) (g : E × F → ℝ) : A :=
  fun i j ↦ ∫ θ, g (U θ, V θ) * W θ i * W θ j ∂μ

/-- The posterior expectation of the tangential gradient of the weight times the
transpose of the stacked directions. -/
noncomputable def posteriorTangentMoment (μ : Measure Θ) (g : E × F → ℝ) : A :=
  fun i j ↦ ∫ θ, posteriorWeightTangent g (U θ) (V θ) i * W θ j ∂μ

/-- The radial score in each row is multiplied by the weight and the second moment integrand. -/
noncomputable def posteriorWeightedRadialMoment (μ : Measure Θ) (S : A)
    (ρ : ℝ) (g : E × F → ℝ) : A :=
  fun i j ↦ ∫ θ, g (U θ, V θ) * posteriorViewRadial S ρ (U θ) (V θ) i * W θ i * W θ j ∂μ

/-- The weighted posterior identity in Appendix A.1. The diagonal blocks use the
mean weight, and the off-diagonal blocks use the weighted cross moments. -/
def PosteriorWeightedMatrixIdentity (μ : Measure Θ) (S : A)
    (ρ : ℝ) (n : ℕ) (g : E × F → ℝ) : Prop :=
  let C := posteriorWeightedSecondMoment μ g
  let a := ∫ θ, g (U θ,V θ) ∂μ
  posteriorOracleMatrix S (((p+1 : ℕ) : ℝ)/n) (((q+1 : ℕ) : ℝ)/n) ρ * C =
    (n : ℝ)⁻¹ • fromBlocks (a • (1 : Matrix I I ℝ)) C.toBlocks₁₂ C.toBlocks₂₁
      (a • (1 : Matrix J J ℝ)) + (n : ℝ)⁻¹ • posteriorTangentMoment μ g -
      posteriorWeightedRadialMoment μ S ρ g

section Entries

variable (μ : Measure (SphericalParameters p q)) [IsProbabilityMeasure μ]
  (S : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) (ρ : ℝ)
  (g : EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (q+1)) → ℝ)
local notation "C" => posteriorWeightedSecondMoment μ g
local notation "B" => posteriorInteractionMatrix S ρ
local notation "L" => (fun θ : Θ ↦ g (U θ,V θ))
local notation "H" => (fun θ : Θ ↦ posteriorViewRadial S ρ (U θ) (V θ))
local notation "a₀" => (∫ θ, L θ ∂μ)
local notation "D" => fromBlocks (a₀ • (1 : Matrix I I ℝ)) (toBlocks₁₂ C) (toBlocks₂₁ C)
  (a₀ • (1 : Matrix J J ℝ))

private theorem continuous_stacked (i : I ⊕ J) : Continuous (fun θ : Θ ↦ W θ i) :=
  (posteriorJoined_coordinate_contDiff i).continuous.comp
    (show Continuous (fun θ : Θ ↦ (U θ,V θ)) by fun_prop)

private theorem on_spheres_integrable (f : Θ → ℝ) (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem weighted_coordinate_integrable (hg : Continuous g) (i j : I ⊕ J) :
    Integrable (fun θ : Θ ↦ L θ * W θ i * W θ j) μ := by
  have hpair : Continuous (fun θ : Θ ↦ (U θ,V θ)) := by fun_prop
  exact on_spheres_integrable μ _
    (((hg.comp hpair).mul (continuous_stacked i)).mul (continuous_stacked j))

private theorem weighted_score_moment (hg : Continuous g) (i j : I ⊕ J) :
    (∫ θ, L θ * (B *ᵥ W θ) i * W θ j ∂μ) = (B*C) i j := by
  have he (θ : Θ) : L θ * (B *ᵥ W θ) i * W θ j =
      ∑ k, B i k * (L θ * W θ k * W θ j) := by
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [he]
  rw [integral_finsetSum _ fun k _ ↦ (weighted_coordinate_integrable μ g hg k j).const_mul (B i k)]
  simp only [integral_const_mul]
  rfl

private theorem weighted_coordinate_correction (hg : Continuous g) (i j : I ⊕ J) :
    (∫ θ, L θ * posteriorCoordinateTest (U θ) (V θ) i j ∂μ) = D i j - C i j := by
  have hpair : Continuous (fun θ : Θ ↦ (U θ,V θ)) := by fun_prop
  have hL := on_spheres_integrable μ L (hg.comp hpair)
  have hdiag (k : ℝ) (b c : I ⊕ J) : (∫ θ, L θ * (k - W θ b * W θ c) ∂μ) =
      a₀ * k - C b c := by
    simp_rw [mul_sub, ← mul_assoc]
    rw [integral_sub (hL.mul_const k) (weighted_coordinate_integrable μ g hg b c), integral_mul_const]
    rfl
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hdiag ((1 : Matrix I I ℝ) i j) (.inl i) (.inl j)
    | inr j => simp [posteriorCoordinateTest, toBlocks₁₂]
  | inr i =>
    cases j with
    | inl j => simp [posteriorCoordinateTest, toBlocks₂₁]
    | inr j => exact hdiag ((1 : Matrix J J ℝ) i j) (.inr i) (.inr j)

end Entries

/-- Testing sphere integration by parts against a coordinate times the weight yields the
weighted posterior matrix identity at each fixed symmetric sample matrix. -/
theorem sphericalPosterior_weighted_matrix_identity (n p q : ℕ)
    (S : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) (ρ : ℝ)
    (hn : 0 < n) (hS : S.IsHermitian)
    (g : EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (q+1)) → ℝ)
    (hg : ContDiff ℝ 1 g) :
    PosteriorWeightedMatrixIdentity (sphericalQuadraticPosterior n p q S ρ) S ρ n g := by
  let μ := sphericalQuadraticPosterior n p q S ρ
  let C := posteriorWeightedSecondMoment μ g
  let L := fun θ : SphericalParameters p q ↦ g (θ.1.val, θ.2.val)
  let w := fun θ : SphericalParameters p q ↦ posteriorJoined θ.1.val θ.2.val
  let H := fun θ : SphericalParameters p q ↦ posteriorViewRadial S ρ θ.1.val θ.2.val
  let B := posteriorInteractionMatrix S ρ
  let D := fromBlocks ((∫ θ, L θ ∂μ) • (1 : Matrix (Fin (p+1)) (Fin (p+1)) ℝ))
    (toBlocks₁₂ C) (toBlocks₂₁ C) ((∫ θ, L θ ∂μ) • (1 : Matrix (Fin (q+1)) (Fin (q+1)) ℝ))
  change (diagonal (Sum.elim (fun _ ↦ ((p+1 : ℕ) : ℝ)/n) (fun _ ↦ ((q+1 : ℕ) : ℝ)/n)) - B) * C =
    (n : ℝ)⁻¹ • D + (n : ℝ)⁻¹ • posteriorTangentMoment μ g - posteriorWeightedRadialMoment μ S ρ g
  rw [sub_mul]
  ext i j
  have hdim : (Sum.elim (fun _ ↦ ((p+1 : ℕ) : ℝ)/n) (fun _ ↦ ((q+1 : ℕ) : ℝ)/n)) i =
      posteriorViewDimension i / n := by cases i <;> simp [posteriorViewDimension]
  simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_mul, hdim, Matrix.smul_apply, smul_eq_mul]
  have hpair : Continuous (fun θ : SphericalParameters p q ↦ (θ.1.val, θ.2.val)) := by fun_prop
  have hL : Continuous L := hg.continuous.comp hpair
  have ht : Integrable (fun θ ↦ L θ * posteriorCoordinateTest θ.1.val θ.2.val i j) μ := by
    apply on_spheres_integrable μ _ (hL.mul ?_)
    cases i <;> cases j <;> dsimp [posteriorCoordinateTest] <;> fun_prop
  have hj : Integrable (fun θ ↦ posteriorWeightTangent g θ.1.val θ.2.val i * w θ j) μ :=
    on_spheres_integrable μ _
      (((continuous_posteriorWeightTangent g hg i).comp hpair).mul (continuous_stacked j))
  have hs : Integrable (fun θ ↦ L θ * (B *ᵥ w θ) i * w θ j) μ := by
    apply on_spheres_integrable μ _ ((hL.mul ?_).mul (continuous_stacked j))
    change Continuous (fun θ : SphericalParameters p q ↦ ∑ k, B i k * w θ k)
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul (continuous_stacked k)
  have hr : Integrable (fun θ ↦ L θ * H θ i * w θ i * w θ j) μ := by
    apply on_spheres_integrable μ _ (((hL.mul ?_).mul (continuous_stacked i)).mul (continuous_stacked j))
    cases i <;> dsimp [H, posteriorViewRadial, posteriorRadialX, posteriorRadialY] <;> fun_prop
  have he (θ : SphericalParameters p q) : (n : ℝ) * (L θ * w θ j) *
      ((B *ᵥ w θ) i - H θ i * w θ i) =
      n * (L θ * (B *ᵥ w θ) i * w θ j - L θ * H θ i * w θ i * w θ j) := by ring
  have h := sphericalPosterior_weighted_coordinate_equations n p q S ρ hS g hg i j
  change (posteriorViewDimension i - 1) * C i j =
    ∫ θ, L θ * posteriorCoordinateTest θ.1.val θ.2.val i j +
      posteriorWeightTangent g θ.1.val θ.2.val i * w θ j +
      (n : ℝ) * (L θ * w θ j) * ((B *ᵥ w θ) i - H θ i * w θ i) ∂μ at h
  simp_rw [he] at h
  have htj : Integrable (fun θ ↦ L θ * posteriorCoordinateTest θ.1.val θ.2.val i j +
      posteriorWeightTangent g θ.1.val θ.2.val i * w θ j) μ := ht.add hj
  have hsr : Integrable (fun θ ↦ (n : ℝ) *
      (L θ * (B *ᵥ w θ) i * w θ j - L θ * H θ i * w θ i * w θ j)) μ := (hs.sub hr).const_mul _
  rw [integral_add htj hsr, integral_add ht hj,
    integral_const_mul, integral_sub hs hr, weighted_score_moment μ S ρ g hg.continuous,
    weighted_coordinate_correction μ g hg.continuous] at h
  change (posteriorViewDimension i - 1) * C i j = D i j - C i j +
    posteriorTangentMoment μ g i j + n * ((B * C) i j - posteriorWeightedRadialMoment μ S ρ g i j) at h
  have hn' := (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne'
  field_simp [hn']
  linarith only [h]

/-- The constant weight one recovers the unweighted matrix identity (A.2). -/
theorem posteriorWeightedMatrixIdentity_one_iff (μ : Measure Θ) [IsProbabilityMeasure μ]
    (S : A) (ρ : ℝ) (n : ℕ) :
    PosteriorWeightedMatrixIdentity μ S ρ n (fun _ ↦ 1) ↔ PosteriorMatrixIdentity μ U V S ρ n := by
  have hC : posteriorWeightedSecondMoment μ (fun _ ↦ 1) = posteriorSecondMoment μ U V := by
    ext i j
    simp only [posteriorWeightedSecondMoment, one_mul, posteriorSecondMoment, posteriorJoined]
  have hJ : posteriorTangentMoment μ (fun _ ↦ 1) = 0 := by
    ext i j
    simp [posteriorTangentMoment]
  have hR : posteriorWeightedRadialMoment μ S ρ (fun _ ↦ 1) =
      posteriorRadialMoment μ U V (fun θ ↦ posteriorRadialX S ρ (U θ) (V θ))
        (fun θ ↦ posteriorRadialY S ρ (U θ) (V θ)) := by
    ext i j
    cases i <;> simp [posteriorWeightedRadialMoment, posteriorRadialMoment, posteriorJoined,
      posteriorViewRadial]
  simp [PosteriorWeightedMatrixIdentity, PosteriorMatrixIdentity, hC, hJ, hR]

end Papers.arxiv_2612_50207
