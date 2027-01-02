/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalCoordinates
import Mathlib.Tactic

/-! # Concentration of diagonal entries under simultaneous row rotations -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Real WithLp Set
open scoped RealInnerProductSpace

variable {n : ℕ} {J : Type*}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation:max "e" i:arg => EuclideanSpace.single i (1 : ℝ)

/-- Finite-sample bound for a difference of two diagonal entries of an equivariant,
symmetric random operator. Only its action on a fixed vector needs to be measurable. -/
theorem rotated_diagonal_difference_tail (P : Measure (J → E)) [IsProbabilityMeasure P]
    (hrot : ∀ O : E ≃ₗᵢ[ℝ] E, P.map (fun z j ↦ O (z j)) = P)
    (A : (J → E) → E →L[ℝ] E) (hm : ∀ u, Measurable (fun z ↦ A z u))
    (heq : ∀ O : E ≃ₗᵢ[ℝ] E, ∀ z u, A (fun j ↦ O (z j)) (O u) = O (A z u))
    (hsym : ∀ z u v, ⟪u,A z v⟫ = ⟪v,A z u⟫) {M : ℝ} (hM : 0 < M)
    (hnorm : ∀ z, ‖A z‖ ≤ M) (i j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    P.real {z | 4*M*t < √n * (⟪e i,A z (e i)⟫ - ⟪e j,A z (e j)⟫)} ≤
      2*exp (-t^2/2) := by
  by_cases hij : i = j
  · subst j
    have h : 0 ≤ 4*M*t := by positivity
    simp [not_lt_of_ge h, (exp_pos _).le]
  let u := e i + e j
  let d := e i - e j
  have he (k : Fin n) : ‖e k‖ = 1 := by simp [EuclideanSpace.single, PiLp.norm_single]
  have hd0 : d ≠ 0 := by
    intro h
    have hv := congrArg (fun v : E ↦ v i) h
    simp [d, EuclideanSpace.single, hij] at hv
  have hd := norm_pos_iff.mpr hd0
  have hd2 : ‖d‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [he, he]; norm_num)
  have hu : ‖u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [he, he]; norm_num)
  let X := fun z ↦ (2*M)⁻¹ • A z u
  have hX : Measurable X := by dsimp [X]; fun_prop
  let μ := P.map X
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hball : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 := by
    apply (ae_map_iff hX.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
    apply ae_of_all
    intro z
    change ‖(2*M)⁻¹ • A z u‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_inv_mul,
      div_le_iff₀ (by positivity), one_mul, mul_comm 2 M]
    exact ((A z).le_opNorm u).trans (mul_le_mul (hnorm _) hu (norm_nonneg _) hM.le)
  let v := (√n/‖d‖) • d
  have hv : ‖v‖ = √n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ √n/‖d‖)]
    field_simp
  have huv : ⟪u,v⟫ = 0 := by
    have hperp : ⟪u,d⟫ = 0 := by
      simp only [u, d, inner_sub_right, inner_add_left, real_inner_self_eq_norm_sq, he]
      rw [real_inner_comm (e j) (e i)]
      ring
    rw [real_inner_smul_right, hperp, mul_zero]
  have hinv (O : E ≃ₗᵢ[ℝ] E) (hO : O u = u) : μ.map O = μ := by
    let T := fun (z : J → E) j ↦ O (z j)
    have hmT : Measurable T := by dsimp [T]; fun_prop
    have hcomm : O ∘ X = X ∘ T := by
      funext z
      simp only [Function.comp_apply, X, map_smul]
      exact congrArg ((2*M)⁻¹ • ·) (by simpa only [hO] using (heq O z u).symm)
    change (P.map X).map O = P.map X
    calc
      _ = P.map (O ∘ X) := Measure.map_map O.continuous.measurable hX
      _ = (P.map T).map X := by rw [hcomm, Measure.map_map hX hmT]
      _ = _ := by rw [show P.map T = P from hrot O]
  have hp := stabilizer_projection_tail μ hij v hv hball ht huv hinv
  rw [show μ = P.map X from rfl, map_measureReal_apply hX
    (measurableSet_le measurable_const (by fun_prop))] at hp
  apply (measureReal_mono (μ := P) ?_).trans hp
  intro z h
  have hdiag : ⟪d,A z u⟫ = ⟪e i,A z (e i)⟫ - ⟪e j,A z (e j)⟫ := by
    simp only [u, d, map_add, inner_sub_left, inner_add_right, hsym z (e j) (e i)]
    ring
  change t ≤ ⟪v,X z⟫
  change 4*M*t < √n * _ at h
  rw [show ⟪v,X z⟫ = (√n * ⟪d,A z u⟫)/(‖d‖*(2*M)) by
    simp [v, X, real_inner_smul_left, real_inner_smul_right]; ring, hdiag,
    le_div_iff₀ (mul_pos hd (by positivity))]
  apply le_trans _ h.le
  calc
    _ ≤ t*(2*(2*M)) := by gcongr
    _ = _ := by ring

end Papers.arxiv_2612_50207
