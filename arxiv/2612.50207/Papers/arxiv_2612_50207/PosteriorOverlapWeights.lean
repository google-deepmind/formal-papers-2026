/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedTraceProjection
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic

/-! # Squared overlap weights in the two posterior trace identities -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open WithLp InnerProductSpace
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "H" => EuclideanSpace ℝ ι

private theorem tangent_sq_inner_apply (a u : H) (i : ι) :
    fderiv ℝ (fun x : H ↦ ⟪a,x⟫ ^ 2) u (EuclideanSpace.single i 1 - u i • u) =
      ((2 * ⟪a,u⟫) • (a - ⟪a,u⟫ • u)) i := by
  let L := toDual ℝ H a
  change fderiv ℝ (fun x : H ↦ (L x)^2) u _ = _
  rw [fderiv_fun_pow 2 L.differentiableAt, L.fderiv]
  simp only [Nat.reduceSub, pow_one, two_nsmul, _root_.smul_apply, smul_eq_mul]
  change (⟪a,u⟫ + ⟪a,u⟫) * ⟪a, EuclideanSpace.single i 1 - u i • u⟫ = _
  rw [inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
  change (⟪a,u⟫ + ⟪a,u⟫) * (1 * a i - u i * ⟪a,u⟫) =
    (2 * ⟪a,u⟫) * (a i - ⟪a,u⟫ * u i)
  ring

omit [DecidableEq ι] in
private theorem sq_inner_bounds (a u : H) (ha : ‖a‖ ≤ 1) (hu : ‖u‖ = 1) :
    |⟪a,u⟫ ^ 2| ≤ 1 ∧ ‖(2 * ⟪a,u⟫) • (a - ⟪a,u⟫ • u)‖ ≤ 2 := by
  have h := abs_real_inner_le_norm a u
  rw [hu, mul_one] at h
  have ht := h.trans ha
  have hproj : ‖a - ⟪a,u⟫ • u‖ ≤ 1 := by
    have hsq := norm_sub_sq_real a (⟪a,u⟫ • u)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs] at hsq
    nlinarith [sq_nonneg ⟪a,u⟫, norm_nonneg a, norm_nonneg (a - ⟪a,u⟫ • u)]
  constructor
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg ⟪a,u⟫]
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
      hproj (norm_nonneg _) (by norm_num)).trans_eq (by ring)

variable (p q : ℕ)
local notation "E" => EuclideanSpace ℝ (Fin (p+1))
local notation "F" => EuclideanSpace ℝ (Fin (q+1))
local notation "Θ" => SphericalParameters p q

private theorem joined_norm_sq (a : E) (b : F) :
    ‖toLp 2 (posteriorJoined a b)‖^2 = ‖a‖^2 + ‖b‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rfl

/-- The first squared overlap and its tangential gradient are bounded by one and two. -/
theorem posteriorOverlapWeightX_bounds (a : E) (ha : ‖a‖ ≤ 1) :
    ContDiff ℝ 1 (fun z : E × F ↦ ⟪a,z.1⟫^2) ∧
    (∀ θ : Θ, |⟪a,θ.1.val⟫^2| ≤ 1) ∧
    ∀ θ : Θ, ‖toLp 2 (posteriorWeightTangent (fun z : E × F ↦ ⟪a,z.1⟫^2)
      θ.1.val θ.2.val)‖ ≤ 2 := by
  refine ⟨((toDual ℝ E a).contDiff.comp contDiff_fst).pow 2, fun θ ↦
    (sq_inner_bounds a _ ha (mem_sphere_zero_iff_norm.mp θ.1.property)).1, ?_⟩
  intro θ
  let u := θ.1.val
  let t := (2 * ⟪a,u⟫) • (a - ⟪a,u⟫ • u)
  have ht := (sq_inner_bounds a u ha (mem_sphere_zero_iff_norm.mp θ.1.property)).2
  have he : posteriorWeightTangent (fun z : E × F ↦ ⟪a,z.1⟫^2) u θ.2.val =
      posteriorJoined t (0:F) := by
    funext i
    cases i with
    | inl i => exact tangent_sq_inner_apply a u i
    | inr j => simp [posteriorWeightTangent, posteriorJoined]
  change ‖toLp 2 (posteriorWeightTangent _ u _)‖ ≤ 2
  rw [he]
  have h := joined_norm_sq p q t (0:F)
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  change ‖t‖ ≤ 2 at ht
  nlinarith [norm_nonneg t, norm_nonneg (toLp 2 (posteriorJoined t (0:F)))]

/-- The second squared overlap has the same bounds, including when the fitted block is zero. -/
theorem posteriorOverlapWeightY_bounds (b : F) (hb : ‖b‖ ≤ 1) :
    ContDiff ℝ 1 (fun z : E × F ↦ ⟪b,z.2⟫^2) ∧
    (∀ θ : Θ, |⟪b,θ.2.val⟫^2| ≤ 1) ∧
    ∀ θ : Θ, ‖toLp 2 (posteriorWeightTangent (fun z : E × F ↦ ⟪b,z.2⟫^2)
      θ.1.val θ.2.val)‖ ≤ 2 := by
  refine ⟨((toDual ℝ F b).contDiff.comp contDiff_snd).pow 2, fun θ ↦
    (sq_inner_bounds b _ hb (mem_sphere_zero_iff_norm.mp θ.2.property)).1, ?_⟩
  intro θ
  let v := θ.2.val
  let t := (2 * ⟪b,v⟫) • (b - ⟪b,v⟫ • v)
  have ht := (sq_inner_bounds b v hb (mem_sphere_zero_iff_norm.mp θ.2.property)).2
  have he : posteriorWeightTangent (fun z : E × F ↦ ⟪b,z.2⟫^2) θ.1.val v =
      posteriorJoined (0:E) t := by
    funext i
    cases i with
    | inl i => simp [posteriorWeightTangent, posteriorJoined]
    | inr j => exact tangent_sq_inner_apply b v j
  change ‖toLp 2 (posteriorWeightTangent _ _ v)‖ ≤ 2
  rw [he]
  have h := joined_norm_sq p q (0:E) t
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  change ‖t‖ ≤ 2 at ht
  nlinarith [norm_nonneg t, norm_nonneg (toLp 2 (posteriorJoined (0:E) t))]

/-- The constant weight used for the first posterior moment has zero tangent gradient. -/
theorem posteriorOverlapWeightOne_bounds :
    ContDiff ℝ 1 (fun _ : E × F ↦ (1:ℝ)) ∧
    (∀ θ : Θ, |(fun _ : E × F ↦ (1:ℝ)) (θ.1.val,θ.2.val)| ≤ 1) ∧
    ∀ θ : Θ, ‖toLp 2 (posteriorWeightTangent (fun _ ↦ 1) θ.1.val θ.2.val)‖ ≤ 0 := by
  refine ⟨contDiff_const, fun _ ↦ by norm_num, fun θ ↦ ?_⟩
  rw [show posteriorWeightTangent (fun _ ↦ 1) θ.1.val θ.2.val = 0 from
    funext (posteriorWeightTangent_one _ _)]
  simp

end Papers.arxiv_2612_50207
