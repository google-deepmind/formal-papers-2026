/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalEmpiricalSchur
public import Papers.arxiv_2612_50207.PosteriorGaussianInnovations
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-! # Gaussian rows in the two reduced views -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp MeasureTheory ProbabilityTheory

variable {p q n : ℕ} {Ω : Type*}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "I" => X ⊕ Y
local notation "K" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I

/-- The concatenated nonsignal coordinates of a population-mean residual after rotation. -/
noncomputable def reducedBulkRow (R : Fin n → Ω → E) (μ : E)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (i : Fin n) (ω : Ω) : EuclideanSpace ℝ K :=
  toLp 2 (bulkRows (rowData (fun k w ↦ R k w - μ) ω * frame A B) i)

/-- Subtract the population mean, rotate both views and take the nonsignal X coordinates. -/
noncomputable def reducedBulkXRow (R : Fin n → Ω → E) (μ : E)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (i : Fin n) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  toLp 2 ((bulkRows (rowData (fun k w ↦ R k w - μ) ω * frame A B)).toCols₁ i)

/-- The nonsignal Y coordinates from the same population-mean residuals and rotations. -/
noncomputable def reducedBulkYRow (R : Fin n → Ω → E) (μ : E)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (i : Fin n) (ω : Ω) : EuclideanSpace ℝ (Fin q) :=
  toLp 2 ((bulkRows (rowData (fun k w ↦ R k w - μ) ω * frame A B)).toCols₂ i)

/-- A pair of deterministic orthogonal rotations sends the two unit signal directions
to the first coordinate of their respective views. -/
theorem exists_aligned_view_frames (u : EuclideanSpace ℝ X) (v : EuclideanSpace ℝ Y)
    (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ∃ (A : Matrix X X ℝ) (B : Matrix Y Y ℝ),
      Aᵀ*A=1 ∧ Bᵀ*B=1 ∧ Aᵀ *ᵥ u = Pi.single 0 1 ∧ Bᵀ *ᵥ v = Pi.single 0 1 := by
  obtain ⟨A,hA,ha⟩ := exists_frame u hu
  obtain ⟨B,hB,hb⟩ := exists_frame v hv
  exact ⟨A,B,hA,hB,ha,hb⟩

/-- Both nonsignal blocks taken together form independent standard Gaussian row vectors. -/
theorem reducedBulkRow_gaussian [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (μ : E) (u : EuclideanSpace ℝ X) (v : EuclideanSpace ℝ Y)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (ρ : ℝ) (hρ : |ρ| < 1) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ (covariance ρ u v)) P)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (ha : Aᵀ *ᵥ u = Pi.single 0 1) (hb : Bᵀ *ᵥ v = Pi.single 0 1) :
    iIndepFun (reducedBulkRow R μ A B) P ∧
      ∀ i, HasLaw (reducedBulkRow R μ A B i) (multivariateGaussian 0 1) P := by
  let Z := fun i ω ↦ R i ω - μ
  have hZi := hi.comp (fun _ x ↦ x - μ) (fun _ ↦ by fun_prop)
  have hZl (i) : HasLaw (Z i) (multivariateGaussian 0 (covariance ρ u v)) P :=
    (gaussian_shift_to_zero μ _).fun_comp_hasLaw (hl i)
  have hS := posterior_spherical_covariance_posSemidef u v ρ hu hv hρ.le
  let N := fun ω ↦ bulkRows (rowData Z ω * frame A B)
  let γ := gaussianReal 0 1
  have hflat : HasLaw (fun ω (a : Fin n × K) ↦ N ω a.1 a.2) (Measure.pi fun _ ↦ γ) P :=
    (rotated_column_law Z u v ρ hρ hS hZi hZl A B hA hB ha hb).2.1
  have hcur : MeasurePreserving (MeasurableEquiv.curry (Fin n) K ℝ)
      (Measure.pi fun _ : Fin n × K ↦ γ) (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : K ↦ γ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun _ : Fin n ↦ fun _ : K ↦ γ)
  have hvec : MeasurePreserving (toLp 2 : (K → ℝ) → _) (Measure.pi fun _ : K ↦ γ)
      (stdGaussian (EuclideanSpace ℝ K)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  let W := fun (i : Fin n) ω ↦ toLp 2 (N ω i)
  have hj : HasLaw (fun ω i ↦ W i ω) (Measure.pi fun _ : Fin n ↦ stdGaussian _) P :=
    (measurePreserving_pi _ _ (fun _ : Fin n ↦ hvec)).fun_comp_hasLaw (hcur.fun_comp_hasLaw hflat)
  have hw (i) : HasLaw (W i) (stdGaussian _) P :=
    (measurePreserving_eval (fun _ : Fin n ↦ stdGaussian _) i).fun_comp_hasLaw hj
  change iIndepFun W P ∧ ∀ i, HasLaw (W i) (multivariateGaussian 0 1) P
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hw).2 hj,
    fun i ↦ by simpa only [multivariateGaussian_zero_one] using hw i⟩

/-- In each reduced view the population-mean residuals consist of independent standard
Gaussian rows. These are the raw reduced rows to which either centering convention applies. -/
theorem reducedBulkRows_gaussian [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (μ : E) (u : EuclideanSpace ℝ X) (v : EuclideanSpace ℝ Y)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (ρ : ℝ) (hρ : |ρ| < 1) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ (covariance ρ u v)) P)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (ha : Aᵀ *ᵥ u = Pi.single 0 1) (hb : Bᵀ *ᵥ v = Pi.single 0 1) :
    (iIndepFun (reducedBulkXRow R μ A B) P ∧ ∀ i,
      HasLaw (reducedBulkXRow R μ A B i) (multivariateGaussian 0 1) P) ∧
    (iIndepFun (reducedBulkYRow R μ A B) P ∧ ∀ i,
      HasLaw (reducedBulkYRow R μ A B i) (multivariateGaussian 0 1) P) := by
  let W := reducedBulkRow R μ A B
  obtain ⟨hwi,hw⟩ := reducedBulkRow_gaussian R μ u v hu hv ρ hρ hi hl A B hA hB ha hb
  have projected {m : ℕ} (f : Fin m ↪ K) :
      iIndepFun (fun i ω ↦ selectCoords f (W i ω)) P ∧
      ∀ i, HasLaw (fun ω ↦ selectCoords f (W i ω)) (multivariateGaussian 0 1) P := by
    have hmap := gaussian_coordinate_law f 0 1 PosSemidef.one
    rw [map_zero,submatrix_one_embedding] at hmap
    exact ⟨hwi.comp (fun _ ↦ selectCoords f) (fun _ ↦ (selectCoords f).continuous.measurable),
      fun i ↦ hmap.fun_comp_hasLaw (hw i)⟩
  exact ⟨projected Function.Embedding.inl,projected Function.Embedding.inr⟩

end Papers.arxiv_2612_50207.SphericalDesign
