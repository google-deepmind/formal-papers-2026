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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rectangular nuclear certificates for the rank path

The nuclear norm is the support function of the contractions. The rank-one
tests apply to arbitrary kernels. A scalar functional
that fits in the norm deficit of a maximizing contraction is represented by
a vector in the kernel of the minimizer. This yields the right isometry,
the positivity test including its equality case, and the rank bound on the
saturated directions at the identity end of the path.
-/

namespace Papers.other_matrix_lasso_rank

@[expose] public section

namespace RipContact

open scoped InnerProductSpace

variable {V U ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]

/-- Frobenius pairing computed by summing over the supplied frame. -/
noncomputable def frobenius (e : ι → V) (R X : V →ₗ[ℝ] U) : ℝ :=
  ∑ i, ⟪R (e i), X (e i)⟫_ℝ

/-- The support function of the spectral unit ball. -/
noncomputable def nuclear (e : ι → V) (X : V →ₗ[ℝ] U) : ℝ :=
  sSup {t : ℝ | ∃ R : V →ₗ[ℝ] U, (∀ x, ‖R x‖ ≤ ‖x‖) ∧ frobenius e R X = t}

theorem frobenius_le_nuclear (e : ι → V) {R : V →ₗ[ℝ] U}
    (hR : ∀ x, ‖R x‖ ≤ ‖x‖) (X : V →ₗ[ℝ] U) :
    frobenius e R X ≤ nuclear e X := by
  unfold nuclear
  refine le_csSup ?_ ⟨R, hR, rfl⟩
  refine ⟨∑ i, ‖e i‖ * ‖X (e i)‖, ?_⟩
  rintro t ⟨S, hS, rfl⟩
  unfold frobenius
  refine Finset.sum_le_sum fun i _ => ?_
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hS (e i)) (norm_nonneg _))

theorem frobenius_sub_right (e : ι → V) (A B C : V →ₗ[ℝ] U) :
    frobenius e A (B - C) = frobenius e A B - frobenius e A C := by
  simp only [frobenius, LinearMap.sub_apply, inner_sub_right, Finset.sum_sub_distrib]

/-- The tilted objective at any fixed operator along the homotopy. -/
noncomputable def objective (e : ι → V) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U))
    (lam : ℝ) (E Y Z : V →ₗ[ℝ] U) : ℝ :=
  frobenius e (H (Z - Y)) (Z - Y) / 2 + lam * (nuclear e Z - frobenius e E Z)

/-- The scaled residual in measurement coordinates, plus noise. -/
noncomputable def certificate (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U))
    (lam : ℝ) (E Y X : V →ₗ[ℝ] U) : V →ₗ[ℝ] U :=
  lam⁻¹ • H (Y - X) + E

variable {e : ι → V} {E X Y W : V →ₗ[ℝ] U}

private lemma slope {a b : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t * a ≤ t ^ 2 * b) :
    a ≤ 0 := by
  by_contra hn
  have ha := lt_of_not_ge hn
  let d := a + |b| + 1
  have hd : 0 < d := by unfold d; linarith [abs_nonneg b]
  let t := a / d
  have ht : 0 < t := div_pos ha hd
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by unfold d; linarith [abs_nonneg b])
  have htd : t * d = a := div_mul_cancel₀ _ hd.ne'
  have hlt : t * b < a := (mul_lt_mul_of_pos_left
    (show b < d by unfold d; linarith [le_abs_self b]) ht).trans_eq htd
  have hc := mul_lt_mul_of_pos_left hlt ht
  nlinarith only [hc, h t ht ht1]

private lemma pair_add (A B X : V →ₗ[ℝ] U) :
    frobenius e (A + B) X = frobenius e A X + frobenius e B X := by
  simp only [frobenius, LinearMap.add_apply, inner_add_left, Finset.sum_add_distrib]

private lemma pair_add' (X A B : V →ₗ[ℝ] U) :
    frobenius e X (A + B) = frobenius e X A + frobenius e X B := by
  simp only [frobenius, LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]

private lemma pair_smul (t : ℝ) (A X : V →ₗ[ℝ] U) :
    frobenius e (t • A) X = t * frobenius e A X := by
  simp only [frobenius, LinearMap.smul_apply, real_inner_smul_left, Finset.mul_sum]

private lemma pair_smul' (t : ℝ) (X A : V →ₗ[ℝ] U) :
    frobenius e X (t • A) = t * frobenius e X A := by
  simp only [frobenius, LinearMap.smul_apply, real_inner_smul_right, Finset.mul_sum]

private lemma pair_rank_one (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (R : V →ₗ[ℝ] U) (x : V) (y : U) :
    frobenius e R ((innerₛₗ ℝ x).smulRight y) = ⟪R x, y⟫_ℝ := by
  calc
    _ = ⟪R (∑ i, ⟪x, e i⟫_ℝ • e i), y⟫_ℝ := by
      simp only [frobenius, map_sum, map_smul, sum_inner, LinearMap.smulRight_apply,
        innerₛₗ_apply_apply, real_inner_smul_left, real_inner_smul_right]
    _ = _ := by rw [he x]

variable {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)} {lam : ℝ}

/-- A one-sided test of minimality along any direction with a linear penalty bound. -/
private lemma first_order (hlam : 0 < lam)
    (hsym : ∀ A C, frobenius e (H A) C = frobenius e (H C) A)
    (hmin : ∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z)
    (hW : H (Y - X) = lam • (W - E)) (D : V →ₗ[ℝ] U) (b : ℝ)
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 → nuclear e (X + t • D) ≤ nuclear e X + t * b) :
    frobenius e W D ≤ b := by
  apply le_of_mul_le_mul_left _ hlam
  apply sub_nonpos.mp
  apply slope (b := frobenius e (H D) D / 2)
  intro t ht ht1
  have hlin : frobenius e (H (X - Y)) D = -(lam * frobenius e (W - E) D) := by
    rw [← neg_sub Y X, map_neg, hW]
    simp only [frobenius, LinearMap.neg_apply, LinearMap.smul_apply, inner_neg_left,
      real_inner_smul_left, Finset.sum_neg_distrib, Finset.mul_sum]
  have hquad : frobenius e (H (X + t • D - Y)) (X + t • D - Y) =
      frobenius e (H (X - Y)) (X - Y) - 2 * t * lam * frobenius e (W - E) D +
        t ^ 2 * frobenius e (H D) D := by
    have hs : X + t • D - Y = X - Y + t • D := by
      rw [add_comm X, add_sub_assoc, add_comm]
    rw [hs, map_add, map_smul, pair_add, pair_smul, pair_add', pair_add',
      pair_smul', pair_smul', hsym D (X - Y), hlin]
    ring
  have h := hmin (X + t • D)
  unfold objective at h
  have hdiff : frobenius e (W - E) D = frobenius e W D - frobenius e E D := by
    simp only [frobenius, LinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib]
  rw [hquad, hdiff, pair_add' E, pair_smul'] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left (hb t ht ht1) hlam.le]

private lemma nuclear_upper {A : V →ₗ[ℝ] U} {c : ℝ}
    (h : ∀ R : V →ₗ[ℝ] U, (∀ x, ‖R x‖ ≤ ‖x‖) → frobenius e R A ≤ c) :
    nuclear e A ≤ c := by
  unfold nuclear
  have hz : ∀ x, ‖(0 : V →ₗ[ℝ] U) x‖ ≤ ‖x‖ := by simp
  refine csSup_le ⟨_, 0, hz, rfl⟩ ?_
  rintro t ⟨R, hR, rfl⟩
  exact h R hR

/-- Minimality forces both contractivity and saturation of the dual bound. -/
private theorem maximizing_of_minimum (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hlam : 0 < lam) (hsym : ∀ A C, frobenius e (H A) C = frobenius e (H C) A)
    (hmin : ∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z)
    (hW : H (Y - X) = lam • (W - E)) :
    (∀ x, ‖W x‖ ≤ ‖x‖) ∧ nuclear e X ≤ frobenius e W X := by
  constructor
  · intro x
    have h := first_order hlam hsym hmin hW ((innerₛₗ ℝ x).smulRight (W x)) (‖x‖ * ‖W x‖)
    rw [pair_rank_one he, real_inner_self_eq_norm_mul_norm] at h
    by_cases hz : ‖W x‖ = 0
    · rw [hz]
      exact norm_nonneg x
    have hpos : 0 < ‖W x‖ := lt_of_le_of_ne (norm_nonneg (W x)) (Ne.symm hz)
    refine le_of_mul_le_mul_right (h ?_) hpos
    intro t ht _
    apply nuclear_upper
    intro R hR
    rw [pair_add', pair_smul', pair_rank_one he]
    exact add_le_add (frobenius_le_nuclear e hR X)
      (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hR x) (norm_nonneg _))) ht.le)
  · have h := first_order hlam hsym hmin hW ((-1 : ℝ) • X) (-nuclear e X)
    rw [pair_smul'] at h
    have hbound : -1 * frobenius e W X ≤ -nuclear e X := by
      apply h
      intro t _ ht1
      apply nuclear_upper
      intro R hR
      rw [pair_add', pair_smul', pair_smul']
      nlinarith only [mul_le_mul_of_nonneg_left (frobenius_le_nuclear e hR X)
        (sub_nonneg.mpr ht1)]
    linarith only [hbound]

private lemma scaled_pairing (T : V →ₗ[ℝ] U) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, ‖T x‖ ≤ c * ‖x‖) :
    frobenius e T X ≤ c * nuclear e X := by
  have h : ∀ x, ‖(c⁻¹ • T) x‖ ≤ ‖x‖ := by
    intro x
    rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    exact (inv_mul_le_iff₀ hc).mpr (hT x)
  have hp := frobenius_le_nuclear e h X
  rwa [pair_smul, inv_mul_le_iff₀ hc] at hp

private lemma perturb_bound {r s b z : ℝ} (hz : 0 ≤ z)
    (h : r ^ 2 + s ^ 2 ≤ z ^ 2) : r + b * s ≤ (1 + b ^ 2) * z := by
  have hc : 0 < 1 + b ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hsq : (r + b * s) ^ 2 ≤ ((1 + b ^ 2) * z) ^ 2 := by
    calc
      _ ≤ (1 + b ^ 2) * (r ^ 2 + s ^ 2) := by
        nlinarith only [sq_nonneg (b * r - s)]
      _ ≤ (1 + b ^ 2) * z ^ 2 := mul_le_mul_of_nonneg_left h hc.le
      _ ≤ _ := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [sq_nonneg b, sq_nonneg (b ^ 2)]
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (mul_nonneg hc.le hz)))

/-- The subgradient is obtained directly from global minimality. -/
theorem subgradient_of_minimum (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hlam : 0 < lam) (hsym : ∀ A C, frobenius e (H A) C = frobenius e (H C) A)
    (hmin : ∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z) :
    let T := certificate H lam E Y X
    (∀ x, ‖T x‖ ≤ ‖x‖) ∧ nuclear e X = frobenius e T X ∧
      ∀ Z, frobenius e T (Z - X) ≤ nuclear e Z - nuclear e X := by
  intro T
  have hW : H (Y - X) = lam • (T - E) := by
    unfold T certificate
    rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  obtain ⟨hc, hm⟩ := maximizing_of_minimum he hlam hsym hmin hW
  refine ⟨hc, le_antisymm hm (frobenius_le_nuclear e hc X), ?_⟩
  intro Z
  rw [frobenius_sub_right]
  exact sub_le_sub (frobenius_le_nuclear e hc Z) hm

/-- Each scalar norm deficit is represented by a vector killed by X. -/
private theorem slack_kernel (hmax : nuclear e X ≤ frobenius e W X)
    (l : V →ₗ[ℝ] ℝ) (h : ∀ x, ‖W x‖ ^ 2 + l x ^ 2 ≤ ‖x‖ ^ 2) :
    X (∑ i, l (e i) • e i) = 0 := by
  let z := ∑ i, l (e i) • e i
  let u := X z
  have hp : frobenius e (l.smulRight u) X ≤ 0 := by
    apply slope (b := ‖u‖ ^ 2 * nuclear e X)
    intro t ht _
    have hc : 0 < 1 + (t * ‖u‖) ^ 2 :=
      add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    have hb (x : V) : ‖(W + t • l.smulRight u) x‖ ≤ (1 + (t * ‖u‖) ^ 2) * ‖x‖ := by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht,
        show t * (|l x| * ‖u‖) = t * ‖u‖ * |l x| by ring]
      exact perturb_bound (norm_nonneg _) (by rw [sq_abs]; exact h x)
    have hp' := scaled_pairing (e := e) (X := X) _ hc hb
    rw [pair_add, pair_smul] at hp'
    nlinarith only [hp', hmax]
  have heq : frobenius e (l.smulRight u) X = ⟪u, u⟫_ℝ := by
    change frobenius e (l.smulRight u) X = ⟪u, X (∑ i, l (e i) • e i)⟫_ℝ
    simp only [frobenius, LinearMap.smulRight_apply, map_sum, map_smul,
      inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [heq] at hp
  exact real_inner_self_nonpos.mp hp

private lemma unit_norm (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hW : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hmax : nuclear e X ≤ frobenius e W X) {v : V} (hv : ‖v‖ = 1)
    (hvX : v ∈ (LinearMap.ker X)ᗮ) :
    ‖W v‖ = 1 := by
  let l := innerₛₗ ℝ v - (innerₛₗ ℝ (W v)).comp W
  have hl (x : V) : l x = ⟪v, x⟫_ℝ - ⟪W v, W x⟫_ℝ := rfl
  have h (x : V) : ‖W x‖ ^ 2 + l x ^ 2 ≤ ‖x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hW (x - l x • v)) 2
    rw [map_sub, map_smul, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm (W v) (W x), real_inner_comm v x,
      norm_smul, norm_smul, Real.norm_eq_abs, hv, mul_one, mul_pow, sq_abs] at hsq
    have hprod : l x ^ 2 = l x * (⟪v, x⟫_ℝ - ⟪W v, W x⟫_ℝ) := by
      rw [← hl x, sq]
    nlinarith only [hsq, hprod, mul_nonneg (sq_nonneg (l x)) (sq_nonneg ‖W v‖)]
  let z := ∑ i, l (e i) • e i
  have hzk : z ∈ LinearMap.ker X := slack_kernel hmax l h
  have hz : l v = 0 := by
    calc
      l v = l (∑ i, ⟪v, e i⟫_ℝ • e i) := by rw [he v]
      _ = ⟪v, z⟫_ℝ := by
        simp only [z, map_sum, map_smul, smul_eq_mul, inner_sum, real_inner_smul_right]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = 0 := Submodule.inner_left_of_mem_orthogonal hzk hvX
  rw [hl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv] at hz
  nlinarith only [hz, norm_nonneg (W v)]

/-- The maximizing contraction is an isometry on the row space. -/
theorem maximizing_isometry (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hW : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hmax : nuclear e X ≤ frobenius e W X) (x : V) (hxX : x ∈ (LinearMap.ker X)ᗮ) :
    ‖W x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, norm_zero]
  have hn := norm_pos_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have heq := unit_norm he hW hmax hu ((LinearMap.ker X)ᗮ.smul_mem _ hxX)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at heq
  have h := congrArg (fun r : ℝ => ‖x‖ * r) heq
  change ‖x‖ * (‖x‖⁻¹ * ‖W x‖) = ‖x‖ * 1 at h
  rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, mul_one] at h

/-- Removing the `v` column would leave a nonzero slack component. -/
private theorem unit_pairing (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hW : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hmax : nuclear e X ≤ frobenius e W X) {v : V} (hv : ‖v‖ = 1) (hx : X v ≠ 0) :
    0 < ⟪W v, X v⟫_ℝ := by
  by_contra hn
  let T := W - (innerₛₗ ℝ v).smulRight (W v)
  have hpair : frobenius e T X = frobenius e W X - ⟪W v, X v⟫_ℝ := by
    have hc (A C : V →ₗ[ℝ] U) : frobenius e A C = frobenius e C A := by
      unfold frobenius
      exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
    rw [hc T X]
    unfold T
    rw [frobenius_sub_right, pair_rank_one he, hc X W, real_inner_comm (W v) (X v)]
  have hmax' : nuclear e X ≤ frobenius e T X := by
    rw [hpair]
    linarith only [hmax, le_of_not_gt hn]
  have h (x : V) : ‖T x‖ ^ 2 + (innerₛₗ ℝ v x) ^ 2 ≤ ‖x‖ ^ 2 := by
    have ht : T x = W (x - ⟪v, x⟫_ℝ • v) := by
      rw [map_sub, map_smul]
      rfl
    rw [ht, innerₛₗ_apply_apply]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hW (x - ⟪v, x⟫_ℝ • v)) 2
    refine (add_le_add hsq (le_refl _)).trans ?_
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v x,
      norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
    exact le_of_eq (by ring)
  have hz := slack_kernel hmax' (innerₛₗ ℝ v) h
  simp only [innerₛₗ_apply_apply, he v] at hz
  exact hx hz

/-- The diagonal of WᵀX is positive in every direction outside the kernel. -/
theorem strict_pairing (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hW : ∀ x, ‖W x‖ ≤ ‖x‖) (hmax : nuclear e X ≤ frobenius e W X)
    {v : V} (hx : X v ≠ 0) : 0 < ⟪W v, X v⟫_ℝ := by
  have hv : v ≠ 0 := fun h => hx (by rw [h, map_zero])
  have hn := norm_pos_iff.mpr hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hx' : X (‖v‖⁻¹ • v) ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero (inv_pos.mpr hn).ne' hx
  have hp := unit_pairing he hW hmax hu hx'
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right] at hp
  have hi := (inv_pos.mpr hn).le
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp hi) hi

/-- The full rectangular support and positivity conclusions for any minimizer. -/
theorem support_of_minimum (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hlam : 0 < lam) (hsym : ∀ A C, frobenius e (H A) C = frobenius e (H C) A)
    (hmin : ∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z) :
    let T := certificate H lam E Y X
    (∀ x ∈ (LinearMap.ker X)ᗮ, ‖T x‖ = ‖x‖) ∧
      ∀ x, 0 ≤ ⟪T x, X x⟫_ℝ ∧ (⟪T x, X x⟫_ℝ = 0 ↔ X x = 0) := by
  intro T
  obtain ⟨hc, hm, _⟩ := subgradient_of_minimum he hlam hsym hmin
  refine ⟨maximizing_isometry he hc hm.le, ?_⟩
  intro x
  by_cases hx : X x = 0
  · simp [hx]
  have hp := strict_pairing he hc hm.le hx
  exact ⟨hp.le, iff_of_false hp.ne' hx⟩

/-- At the identity end the certificate is bounded by the noise on the
target kernel. This argument requires no continuity of singular values. -/
theorem initial_kernel_bound (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hlam : 0 < lam)
    (hmin : ∀ Z, objective e LinearMap.id lam E Y X ≤ objective e LinearMap.id lam E Y Z)
    {x : V} (hx : Y x = 0) :
    ‖certificate LinearMap.id lam E Y X x‖ ≤ ‖E x‖ := by
  let T := certificate LinearMap.id lam E Y X
  have hs : ∀ A C : V →ₗ[ℝ] U, frobenius e A C = frobenius e C A := by
    intro A C
    unfold frobenius
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  have hp : 0 ≤ ⟪T x, X x⟫_ℝ :=
    ((support_of_minimum (H := LinearMap.id) he hlam hs hmin).2 x).1
  have hdiff : T x - E x = lam⁻¹ • (-X x) := by
    unfold T certificate
    rw [LinearMap.add_apply, add_sub_cancel_right, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.sub_apply, hx, zero_sub]
  have h : ⟪T x, T x⟫_ℝ - ⟪T x, E x⟫_ℝ ≤ 0 := by
    rw [← inner_sub_right, hdiff, real_inner_smul_right, inner_neg_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hlam).le (neg_nonpos.mpr hp)
  rw [real_inner_self_eq_norm_mul_norm] at h
  have hpair := (sub_nonpos.mp h).trans (real_inner_le_norm _ _)
  change ‖T x‖ ≤ ‖E x‖
  rcases (norm_nonneg (T x)).eq_or_lt with hz | ht
  · rw [← hz]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left hpair ht

/-- Every space of saturated directions at time zero has dimension at most
the target rank. Consequently the k-th contact cannot occur there for k > r. -/
theorem initial_rank_bound [FiniteDimensional ℝ V]
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hlam : 0 < lam)
    (hmin : ∀ Z, objective e LinearMap.id lam E Y X ≤ objective e LinearMap.id lam E Y Z)
    {ε : ℝ} (hε : ε < 1) (hE : ∀ x, ‖E x‖ ≤ ε * ‖x‖)
    (S : Submodule ℝ V)
    (hS : ∀ x ∈ S, ‖certificate LinearMap.id lam E Y X x‖ = ‖x‖) :
    Module.finrank ℝ S ≤ Module.finrank ℝ (LinearMap.range Y) := by
  let f := Y.rangeRestrict.domRestrict S
  have hf : Function.Injective f := by
    intro x y hxy
    have hxy' : Y x.val = Y y.val := congrArg (fun z : LinearMap.range Y => z.val) hxy
    have hz : Y (x.val - y.val) = 0 := by rw [map_sub, hxy', sub_self]
    have hu := (initial_kernel_bound he hlam hmin hz).trans (hE _)
    rw [hS _ (S.sub_mem x.property y.property)] at hu
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hn
    exact (not_lt_of_ge hu) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hε)
  rw [← LinearMap.finrank_range_of_inj hf]
  exact Submodule.finrank_le _

private lemma pair_sub (A B C : V →ₗ[ℝ] U) :
    frobenius e (A - B) C = frobenius e A C - frobenius e B C := by
  simp only [frobenius, LinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

private lemma zero_of_null (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hsym : ∀ A C, frobenius e (H A) C = frobenius e (H C) A)
    (hpos : ∀ A, 0 ≤ frobenius e (H A) A)
    {D : V →ₗ[ℝ] U} (hd : frobenius e (H D) D ≤ 0) : H D = 0 := by
  have hn (A : V →ₗ[ℝ] U) : frobenius e (H D) A ≤ 0 := by
    apply slope (b := frobenius e (H A) A / 2)
    intro t _ _
    have h := hpos (D - t • A)
    rw [map_sub, map_smul, pair_sub, pair_smul, frobenius_sub_right,
      frobenius_sub_right, pair_smul', pair_smul', hsym A D] at h
    linarith only [h, hd]
  apply LinearMap.ext
  intro x
  have h := hn ((innerₛₗ ℝ x).smulRight (H D x))
  rw [pair_rank_one he] at h
  exact real_inner_self_nonpos.mp h

/-- All solutions have the same fitted image, even for a singular metric. -/
theorem common_certificate (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hlam : 0 < lam) (hsym : ∀ A C, frobenius e (H A) C = frobenius e (H C) A)
    (hpos : ∀ A, 0 ≤ frobenius e (H A) A)
    {Z : V →ₗ[ℝ] U}
    (hx : ∀ A, objective e H lam E Y X ≤ objective e H lam E Y A)
    (hz : ∀ A, objective e H lam E Y Z ≤ objective e H lam E Y A) :
    H (Z - X) = 0 ∧ certificate H lam E Y X = certificate H lam E Y Z := by
  have h₁ := (subgradient_of_minimum he hlam hsym hx).2.2 Z
  have h₂ := (subgradient_of_minimum he hlam hsym hz).2.2 X
  have hdiff : certificate H lam E Y X - certificate H lam E Y Z =
      lam⁻¹ • H (Z - X) := by
    unfold certificate
    rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, sub_sub_sub_cancel_left]
  have hq : frobenius e (certificate H lam E Y X - certificate H lam E Y Z) (Z - X) ≤ 0 := by
    rw [pair_sub, frobenius_sub_right, frobenius_sub_right]
    rw [frobenius_sub_right] at h₁ h₂
    linarith only [h₁, h₂]
  rw [hdiff, pair_smul] at hq
  have hnull := zero_of_null he hsym hpos (nonpos_of_mul_nonpos_right hq (inv_pos.mpr hlam))
  refine ⟨hnull, sub_eq_zero.mp ?_⟩
  rw [hdiff, hnull, smul_zero]

/-- On each saturated direction in the target kernel the displacement
has nonpositive pairing. Equality forces the minimizer to kill the direction.
The second inequality supplies the noise-adjusted test in the angle bound. -/
theorem contact_direction (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hlam : 0 < lam) (hsym : ∀ A C, frobenius e (H A) C = frobenius e (H C) A)
    (hmin : ∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z)
    {ε : ℝ} (hE : ∀ x, ‖E x‖ ≤ ε * ‖x‖)
    {v : V} (hv : Y v = 0) (hsat : ‖certificate H lam E Y X v‖ = ‖v‖) :
    let T := certificate H lam E Y X
    let D := lam⁻¹ • (Y - X)
    ⟪T v, D v⟫_ℝ ≤ 0 ∧ (⟪T v, D v⟫_ℝ = 0 ↔ X v = 0) ∧
      (1 - ε) * ‖v‖ ^ 2 ≤ ⟪T v, H D v⟫_ℝ := by
  intro T D
  obtain ⟨hp, hz⟩ := (support_of_minimum he hlam hsym hmin).2 v
  have hd : ⟪T v, D v⟫_ℝ = -(lam⁻¹ * ⟪T v, X v⟫_ℝ) := by
    unfold D
    rw [LinearMap.smul_apply, LinearMap.sub_apply, hv, zero_sub, real_inner_smul_right,
      inner_neg_right, mul_neg]
  have ht : H D v = T v - E v := by
    unfold D T certificate
    rw [map_smul, LinearMap.add_apply, add_sub_cancel_right]
  rw [hd, ht, inner_sub_right, real_inner_self_eq_norm_sq]
  refine ⟨neg_nonpos.mpr (mul_nonneg (inv_pos.mpr hlam).le hp), ?_, ?_⟩
  · rw [neg_eq_zero, mul_eq_zero, or_iff_right (inv_pos.mpr hlam).ne']
    exact hz
  · have hb := (real_inner_le_norm (T v) (E v)).trans
      (mul_le_mul_of_nonneg_left (hE v) (norm_nonneg _))
    change ‖T v‖ = ‖v‖ at hsat
    rw [hsat] at hb ⊢
    linarith only [hb]

end RipContact

end

end Papers.other_matrix_lasso_rank
