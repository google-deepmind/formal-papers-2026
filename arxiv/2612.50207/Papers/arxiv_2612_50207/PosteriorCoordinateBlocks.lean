/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorCoordinateScore
import Mathlib.Tactic

/-! # The four blocks of the posterior matrix identity in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "E" => EuclideanSpace ℝ ι
local notation "G" => EuclideanSpace ℝ κ

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)
  (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (ρ : ℝ)

/-- Dimension of the view that contains the given coordinate. -/
abbrev posteriorViewDimension : ι ⊕ κ → ℝ :=
  Sum.elim (fun _ ↦ (Fintype.card ι : ℝ)) (fun _ ↦ (Fintype.card κ : ℝ))

/-- Radial score in the view that contains the given coordinate. -/
noncomputable abbrev posteriorViewRadial (u : E) (v : G) : ι ⊕ κ → ℝ :=
  Sum.elim (fun _ ↦ posteriorRadialX S ρ u v) (fun _ ↦ posteriorRadialY S ρ u v)

/-- Coordinate integration by parts, tested at each coordinate in the two views. -/
def PosteriorCoordinateEquations (n : ℕ) : Prop :=
  ∀ i j, (posteriorViewDimension i - 1) * posteriorSecondMoment μ U V i j =
    ∫ ω, posteriorCoordinateTest (U ω) (V ω) i j +
      (n : ℝ) * posteriorJoined (U ω) (V ω) j *
        ((posteriorInteractionMatrix S ρ *ᵥ posteriorJoined (U ω) (V ω)) i -
          posteriorViewRadial S ρ (U ω) (V ω) i * posteriorJoined (U ω) (V ω) i) ∂μ

variable [IsProbabilityMeasure μ] (hU : Measurable U) (hV : Measurable V)
  (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)

include hU hV hu hv in
omit [DecidableEq ι] [DecidableEq κ] in
private theorem sphere_pair_integrable (f : E × G → ℝ) (hf : Continuous f) :
    Integrable (fun ω ↦ f (U ω, V ω)) μ := by
  let K := Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : G) 1
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  obtain ⟨M,hM⟩ := hK.bddAbove_image hf.norm.continuousOn
  apply (integrable_const M).mono' (hf.measurable.comp (hU.prodMk hV)).aestronglyMeasurable
  filter_upwards [hu,hv] with ω hx hy
  exact hM (Set.mem_image_of_mem _ (show (U ω,V ω) ∈ K from
    ⟨mem_sphere_zero_iff_norm.mpr hx, mem_sphere_zero_iff_norm.mpr hy⟩))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem continuous_joined (i : ι ⊕ κ) :
    Continuous (fun z : E × G ↦ posteriorJoined z.1 z.2 i) := by
  cases i <;> dsimp [posteriorJoined] <;> fun_prop

omit [DecidableEq ι] [DecidableEq κ] in
private theorem continuous_radial (i : ι ⊕ κ) :
    Continuous (fun z : E × G ↦ posteriorViewRadial S ρ z.1 z.2 i) := by
  cases i <;> dsimp [posteriorViewRadial, posteriorRadialX, posteriorRadialY] <;> fun_prop

local notation "C" => posteriorSecondMoment μ U V
local notation "W" => (fun ω ↦ posteriorJoined (U ω) (V ω))
local notation "B" => posteriorInteractionMatrix S ρ
local notation "J" => fromBlocks (1 : Matrix ι ι ℝ) (toBlocks₁₂ C) (toBlocks₂₁ C) (1 : Matrix κ κ ℝ)

include hU hV hu hv in
omit [DecidableEq ι] [DecidableEq κ] in
private theorem score_moment (i j : ι ⊕ κ) :
    (∫ ω, (B *ᵥ W ω) i * W ω j ∂μ) = (B * C) i j := by
  have hij (a b : ι ⊕ κ) : Integrable (fun ω ↦ W ω a * W ω b) μ :=
    sphere_pair_integrable μ U V hU hV hu hv _ ((continuous_joined a).mul (continuous_joined b))
  simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun k _ ↦ (hij k j).const_mul (B i k)]
  simp only [integral_const_mul]
  rfl

include hU hV hu hv in
private theorem tangent_moment (i j : ι ⊕ κ) :
    (∫ ω, posteriorCoordinateTest (U ω) (V ω) i j ∂μ) = J i j - C i j := by
  have hij (a b : ι ⊕ κ) : Integrable (fun ω ↦ W ω a * W ω b) μ :=
    sphere_pair_integrable μ U V hU hV hu hv _ ((continuous_joined a).mul (continuous_joined b))
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (∫ ω, (1 : Matrix ι ι ℝ) i j - W ω (.inl i) * W ω (.inl j) ∂μ) = _
      rw [integral_sub (integrable_const _) (hij (.inl i) (.inl j)),integral_const,
        probReal_univ, one_smul]
      rfl
    | inr j => simp [posteriorCoordinateTest, toBlocks₁₂]
  | inr i =>
    cases j with
    | inr j =>
      change (∫ ω, (1 : Matrix κ κ ℝ) i j - W ω (.inr i) * W ω (.inr j) ∂μ) = _
      rw [integral_sub (integrable_const _) (hij (.inr i) (.inr j)),integral_const,
        probReal_univ, one_smul]
      rfl
    | inl j => simp [posteriorCoordinateTest, toBlocks₂₁]

local notation "H" => (fun ω ↦ posteriorViewRadial S ρ (U ω) (V ω))
local notation "R" => posteriorRadialMoment μ U V
  (fun ω ↦ posteriorRadialX S ρ (U ω) (V ω)) (fun ω ↦ posteriorRadialY S ρ (U ω) (V ω))

include hU hV hu hv in
/-- Applying coordinate integration by parts to both coordinate functions in both
views gives all four blocks of (A.2), with the empirical aspect ratios p/n and q/n. -/
theorem posterior_matrix_identity_of_coordinate_equations (n : ℕ) (hn : 0 < n)
    (hibp : PosteriorCoordinateEquations μ U V S ρ n) : PosteriorMatrixIdentity μ U V S ρ n := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  change (diagonal (Sum.elim (fun _ ↦ (Fintype.card ι : ℝ)/n)
    (fun _ ↦ (Fintype.card κ : ℝ)/n)) - B) * C = (n : ℝ)⁻¹ • J - R
  rw [sub_mul]
  ext i j
  have hdim : (Sum.elim (fun _ ↦ (Fintype.card ι : ℝ)/n)
      (fun _ ↦ (Fintype.card κ : ℝ)/n)) i = posteriorViewDimension i / n := by cases i <;> rfl
  simp only [Matrix.sub_apply, diagonal_mul, hdim, Matrix.smul_apply, smul_eq_mul]
  have ht : Integrable (fun ω ↦ posteriorCoordinateTest (U ω) (V ω) i j) μ := by
    apply sphere_pair_integrable μ U V hU hV hu hv (fun z ↦ posteriorCoordinateTest z.1 z.2 i j)
    cases i <;> cases j <;> dsimp [posteriorCoordinateTest] <;> fun_prop
  have hs : Integrable (fun ω ↦ (B *ᵥ W ω) i * W ω j) μ := by
    apply sphere_pair_integrable μ U V hU hV hu hv
      (fun z ↦ (B *ᵥ posteriorJoined z.1 z.2) i * posteriorJoined z.1 z.2 j)
    apply Continuous.mul _ (continuous_joined j)
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_joined k)
  have hr : Integrable (fun ω ↦ H ω i * W ω i * W ω j) μ :=
    sphere_pair_integrable μ U V hU hV hu hv _
      (((continuous_radial S ρ i).mul (continuous_joined i)).mul (continuous_joined j))
  have heq (ω : Ω) : (n : ℝ) * W ω j * ((B *ᵥ W ω) i - H ω i * W ω i) =
      n * ((B *ᵥ W ω) i * W ω j - H ω i * W ω i * W ω j) := by ring
  have h := hibp i j
  simp_rw [heq] at h
  have hterm : Integrable (fun ω ↦ (n : ℝ) *
      ((B *ᵥ W ω) i * W ω j - H ω i * W ω i * W ω j)) μ := (hs.sub hr).const_mul _
  rw [integral_add ht hterm,integral_const_mul,integral_sub hs hr,
    score_moment μ U V S ρ hU hV hu hv, tangent_moment μ U V hU hV hu hv] at h
  have hR : (∫ ω, H ω i * W ω i * W ω j ∂μ) = R i j := by cases i <;> rfl
  rw [hR] at h
  field_simp [hn']
  linarith only [h]

end Papers.arxiv_2612_50207
