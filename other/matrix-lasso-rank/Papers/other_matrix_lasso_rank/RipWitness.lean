/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, A Sharp Rank Bound for the Matrix LASSO (29 December 2026).
Manuscript at paper/main.pdf in the following revision:
https://github.com/SamPetkov/matrix-lasso-rank/tree/b1409641268527b05988c5a1c278e4d99e47a3d0
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Adapted from the author's Apache-2.0 Lean proofs in the lean directory of
https://github.com/SamPetkov/matrix-lasso-rank at the same revision.
Changes cover module declarations, namespaces, public imports and line wrapping.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Matching two-block examples for the restricted isometry bound

The two disjoint diagonal partial identities enter through their orthogonality
and squared Frobenius norms. The construction works in any real inner product
space. Its reflection normal belongs to the span of the two blocks, where
the lower isometry bound is attained.
-/

namespace Papers.other_matrix_lasso_rank

@[expose] public section

namespace RipWitness

open scoped InnerProductSpace

/-- Interpolate the squared distortion equation. At the threshold use the
zero endpoint, above it the second block has a strictly positive coefficient. -/
theorem matching_scale {r j a b C w δ : ℝ}
    (hr : 0 < r) (hj : 0 < j) (ha : 0 < a) (hb : 0 < b)
    (hC : C = r * a ^ 2 + j * b ^ 2) (hw : r * a * w = C)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hth : j * b ^ 2 ≤ δ ^ 2 * C) :
    ∃ s : ℝ, 0 ≤ s ∧ (s = 0 ↔ j * b ^ 2 = δ ^ 2 * C) ∧
      (1 - δ ^ 2) * (r * w ^ 2 + j * s ^ 2) + 2 * j * b * s = C := by
  have hCp : 0 < C := by
    rw [hC]
    exact add_pos (mul_pos hr (sq_pos_of_pos ha)) (mul_pos hj (sq_pos_of_pos hb))
  have hrw : 0 < r * a * w := by rw [hw]; exact hCp
  have hwp : 0 < w := pos_of_mul_pos_right hrw (mul_pos hr ha).le
  let g (s : ℝ) := (1 - δ ^ 2) * (r * w ^ 2 + j * s ^ 2) + 2 * j * b * s
  have hrel : a * (g 0 - C) = w * (j * b ^ 2 - δ ^ 2 * C) := by
    calc
      _ = w * ((1 - δ ^ 2) * (r * a * w) - r * a ^ 2) := by
        unfold g
        rw [← hw]
        ring
      _ = _ := by rw [hw, hC]; ring
  have hzero : g 0 = C ↔ j * b ^ 2 = δ ^ 2 * C := by
    constructor
    · intro he
      rw [he, sub_self, mul_zero] at hrel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_left hwp.ne')
    · intro he
      rw [he, sub_self, mul_zero] at hrel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left ha.ne')
  by_cases he : j * b ^ 2 = δ ^ 2 * C
  · exact ⟨0, le_rfl, iff_of_true rfl he, hzero.mpr he⟩
  have hlo : g 0 ≤ C := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hrel, mul_nonpos_of_nonneg_of_nonpos hwp.le (sub_nonpos.mpr hth)]
  let t := C / (2 * j * b)
  have hden : 0 < 2 * j * b := mul_pos (mul_pos zero_lt_two hj) hb
  have ht : 0 < t := div_pos hCp hden
  have hhi : C ≤ g t := by
    have hδsq : δ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hδ hδ1.le 2
    have hterm : 0 ≤ r * w ^ 2 + j * t ^ 2 :=
      add_nonneg (mul_nonneg hr.le (sq_nonneg _)) (mul_nonneg hj.le (sq_nonneg _))
    have hc : 2 * j * b * t = C := mul_div_cancel₀ _ hden.ne'
    unfold g
    rw [hc]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hδsq) hterm)
  have hg : Continuous g := by
    unfold g
    exact (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_id.pow 2)))).add (continuous_const.mul continuous_id)
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht.le hg.continuousOn
    (show C ∈ Set.Icc (g 0) (g t) from ⟨hlo, hhi⟩)
  refine ⟨s, hs.1, ?_, hgs⟩
  exact ⟨fun h => hzero.mp (h ▸ hgs), fun h => (he h).elim⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Householder reflection with normal `n`. -/
noncomputable def householder (n : V) : V ≃ₗᵢ[ℝ] V :=
  Submodule.reflection (Submodule.span ℝ ({n} : Set V))ᗮ

/-- Identity plus a scaled Householder reflection with normal `n`. -/
noncomputable def metric (δ : ℝ) (n : V) : V →ₗ[ℝ] V :=
  LinearMap.id + δ • (householder n).toLinearEquiv.toLinearMap

theorem householder_symmetric (n : V) :
    (householder n).toLinearEquiv.toLinearMap.IsSymmetric := by
  intro x y
  exact (householder n).inner_map_eq_flip x y

theorem metric_symmetric (δ : ℝ) (n : V) : (metric δ n).IsSymmetric := by
  intro x y
  have hr : ⟪householder n x, y⟫_ℝ = ⟪x, householder n y⟫_ℝ :=
    householder_symmetric n x y
  change ⟪x + δ • householder n x, y⟫_ℝ = ⟪x, y + δ • householder n y⟫_ℝ
  rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hr]

variable {δ : ℝ}

theorem exact_distortion (hδ : 0 ≤ δ) (n x : V) :
    ‖metric δ n x - x‖ = δ * ‖x‖ := by
  change ‖x + δ • householder n x - x‖ = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ,
    (householder n).norm_map]

theorem global_bounds (hδ : 0 ≤ δ) (n x : V) :
    (1 - δ) * ‖x‖ ^ 2 ≤ ⟪x, metric δ n x⟫_ℝ ∧
      ⟪x, metric δ n x⟫_ℝ ≤ (1 + δ) * ‖x‖ ^ 2 := by
  have h := abs_real_inner_le_norm x (metric δ n x - x)
  rw [exact_distortion hδ, inner_sub_right, real_inner_self_eq_norm_sq, abs_le] at h
  constructor <;> nlinarith only [h.1, h.2]

theorem metric_positive (hδ : 0 ≤ δ) (hδ1 : δ < 1) (n : V) {x : V} (hx : x ≠ 0) :
    0 < ⟪x, metric δ n x⟫_ℝ :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hδ1) (sq_pos_of_pos (norm_pos_iff.mpr hx)))
    (global_bounds hδ n x).1

theorem lower_attained (δ : ℝ) (n : V) :
    ⟪n, metric δ n n⟫_ℝ = (1 - δ) * ‖n‖ ^ 2 := by
  have hr : householder n n = -n :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg n
  change ⟪n, n + δ • householder n n⟫_ℝ = _
  rw [hr, inner_add_right, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
  ring

theorem map_displacement (hδ : 0 < δ) {D Z : V} (hd : ‖Z - D‖ = δ * ‖D‖) :
    let n := D - δ⁻¹ • (Z - D)
    householder n D = δ⁻¹ • (Z - D) ∧ metric δ n D = Z := by
  intro n
  have he : ‖D‖ = ‖δ⁻¹ • (Z - D)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), hd,
      ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
  have hr : householder n D = δ⁻¹ • (Z - D) := Submodule.reflection_sub he
  refine ⟨hr, ?_⟩
  change D + δ • householder n D = Z
  rw [hr, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  abel

/-- Every smaller distortion constant fails on the reflection normal. -/
theorem smaller_constant_fails {n : V} (hn : n ≠ 0) {ρ : ℝ} (hρ : ρ < δ) :
    ⟪n, metric δ n n⟫_ℝ < (1 - ρ) * ‖n‖ ^ 2 := by
  rw [lower_attained]
  exact mul_lt_mul_of_pos_right (by linarith only [hρ]) (sq_pos_of_pos (norm_pos_iff.mpr hn))

variable {P Q : V} {r j ε : ℝ}

/-- The two-block construction, including the boundary case. The ranks of
the disjoint diagonal partial identities are their squared Frobenius norms.
The normal stays in their span and witnesses the sharp lower bound. -/
theorem matching_instance (hP : ‖P‖ ^ 2 = r) (hQ : ‖Q‖ ^ 2 = j) (hPQ : ⟪P, Q⟫_ℝ = 0)
    (hr : 0 < r) (hj : 0 < j) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hth : j * (1 - ε) ^ 2 ≤ δ ^ 2 * (r * (1 + ε) ^ 2 + j * (1 - ε) ^ 2))
    (lam : ℝ) :
    let a := 1 + ε
    let b := 1 - ε
    let C := r * a ^ 2 + j * b ^ 2
    let w := C / (r * a)
    let E := (-ε) • P + ε • Q
    let W := P + Q
    let Z := a • P + b • Q
    ∃ s : ℝ, 0 ≤ s ∧ (s = 0 ↔ j * b ^ 2 = δ ^ 2 * C) ∧
      let D := w • P - s • Q
      let X := lam • (P + s • Q)
      let Y := (lam * (1 + w)) • P
      let n := D - δ⁻¹ • (Z - D)
      D ≠ 0 ∧ n ≠ 0 ∧ n ∈ Submodule.span ℝ ({P, Q} : Set V) ∧
      Y - X = lam • D ∧ ‖Z - D‖ = δ * ‖D‖ ∧
      householder n D = δ⁻¹ • (Z - D) ∧ metric δ n D = Z ∧
      metric δ n D + E = W ∧ metric δ n (Y - X) + lam • E = lam • W ∧
      ⟪n, metric δ n n⟫_ℝ = (1 - δ) * ‖n‖ ^ 2 := by
  intro a b C w E W Z
  change j * b ^ 2 ≤ δ ^ 2 * C at hth
  have ha : 0 < a := add_pos_of_pos_of_nonneg one_pos hε
  have hb : 0 < b := sub_pos.mpr hε1
  have hCp : 0 < C :=
    add_pos (mul_pos hr (sq_pos_of_pos ha)) (mul_pos hj (sq_pos_of_pos hb))
  have hw : r * a * w = C := mul_div_cancel₀ _ (mul_pos hr ha).ne'
  have hwp : 0 < w := div_pos hCp (mul_pos hr ha)
  have hδp : 0 < δ := by
    rcases hδ.eq_or_lt with hz | hp
    · rw [← hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at hth
      exact ((mul_pos hj (sq_pos_of_pos hb)).not_ge hth).elim
    · exact hp
  obtain ⟨s, hs, he, hscale⟩ := matching_scale (C := C) hr hj ha hb rfl hw hδ hδ1 hth
  refine ⟨s, hs, he, ?_⟩
  intro D X Y n
  have hQP : ⟪Q, P⟫_ℝ = 0 := (real_inner_comm P Q).trans hPQ
  have hD2 : ‖D‖ ^ 2 = r * w ^ 2 + j * s ^ 2 := by
    simp only [D, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hPQ,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hP, hQ]
    ring
  have hZ2 : ‖Z‖ ^ 2 = C := by
    simp only [Z, C, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hPQ,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hP, hQ]
    ring
  have hZD : ⟪Z, D⟫_ℝ = C - j * b * s := by
    simp only [Z, D, inner_sub_right, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, hPQ, hQP, real_inner_self_eq_norm_sq, hP, hQ]
    rw [← hw]
    ring
  have hd : ‖Z - D‖ = δ * ‖D‖ := by
    refine (sq_eq_sq₀ (norm_nonneg (Z - D)) (mul_nonneg hδ (norm_nonneg D))).mp ?_
    rw [norm_sub_sq_real, hZ2, hZD, mul_pow, hD2]
    nlinarith only [hscale]
  have hd0 : D ≠ 0 := by
    have hp : 0 < ‖D‖ ^ 2 := by
      rw [hD2]
      exact add_pos_of_pos_of_nonneg (mul_pos hr (sq_pos_of_pos hwp))
        (mul_nonneg hj.le (sq_nonneg s))
    intro hz
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hp
    exact (lt_irrefl _) hp
  have hn : n ≠ 0 := by
    intro hz
    have hdiff : D = δ⁻¹ • (Z - D) := sub_eq_zero.mp hz
    have hvec : δ • D = Z - D := by
      calc
        _ = δ • (δ⁻¹ • (Z - D)) := congrArg (fun x : V => δ • x) hdiff
        _ = _ := by rw [smul_smul, mul_inv_cancel₀ hδp.ne', one_smul]
    have hqD : ⟪Q, D⟫_ℝ = -(s * j) := by
      rw [show D = w • P - s • Q from rfl, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, hQP, real_inner_self_eq_norm_sq, hQ, mul_zero, zero_sub]
    have hqZ : ⟪Q, Z⟫_ℝ = b * j := by
      rw [show Z = a • P + b • Q from rfl, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hQP, real_inner_self_eq_norm_sq, hQ, mul_zero, zero_add]
    have hc : ⟪Q, δ • D⟫_ℝ = ⟪Q, Z - D⟫_ℝ := congrArg (fun x : V => ⟪Q, x⟫_ℝ) hvec
    rw [real_inner_smul_right, hqD, inner_sub_right, hqZ, hqD] at hc
    have hs0 := mul_nonneg hs hj.le
    linarith only [hc, hs0, mul_nonneg hδ hs0, mul_pos hb hj]
  have hspan : n ∈ Submodule.span ℝ ({P, Q} : Set V) := by
    let L := Submodule.span ℝ ({P, Q} : Set V)
    have hp : P ∈ L := Submodule.subset_span (by simp)
    have hq : Q ∈ L := Submodule.subset_span (by simp)
    have hdm : D ∈ L := L.sub_mem (L.smul_mem w hp) (L.smul_mem s hq)
    have hzm : Z ∈ L := L.add_mem (L.smul_mem a hp) (L.smul_mem b hq)
    exact L.sub_mem hdm (L.smul_mem δ⁻¹ (L.sub_mem hzm hdm))
  have hYX : Y - X = lam • D := by
    unfold Y X D
    rw [mul_smul, ← smul_sub, add_smul, one_smul]
    apply congrArg (fun x : V => lam • x)
    abel
  obtain ⟨href, hmap⟩ := map_displacement hδp hd
  change metric δ n D = Z at hmap
  have hcert : metric δ n D + E = W := by
    rw [hmap]
    unfold Z E W a b
    rw [add_smul, sub_smul, one_smul, one_smul, neg_smul]
    abel
  have hstation : metric δ n (Y - X) + lam • E = lam • W := by
    rw [hYX, map_smul, ← smul_add, hcert]
  exact ⟨hd0, hn, hspan, hYX, hd, href, hmap, hcert, hstation, lower_attained δ n⟩

end RipWitness

end

end Papers.other_matrix_lasso_rank
