/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteScalarEdgeCalculus
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Quadratic expansion of the finite inverse Stieltjes transform -/

@[expose] public section
namespace Papers.arxiv_2612_50207

/-- The inverse Stieltjes transform of a finite signed covariance model,
in the coordinate equal to the aspect ratio times the normalized trace. -/
noncomputable def finiteEdgeMapComplex {n : ℕ} (γ : ℝ) (r : Fin n → ℝ)
    (z : ℂ) : ℂ :=
  -(γ : ℂ) / z + (n : ℂ)⁻¹ * ∑ j, (r j : ℂ) / (1 + z * r j)

@[simp] theorem finiteEdgeMapComplex_ofReal {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) (u : ℝ) :
    finiteEdgeMapComplex γ r (u : ℂ) = (finiteEdgeMap γ r u : ℂ) := by
  simp [finiteEdgeMapComplex, finiteEdgeMap]

/-- All terms of half the absolute curvature before the first pole have the same sign. -/
theorem finiteEdgeMap_half_curvature {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {u : ℝ}
    (hu : 0 < u) (hden : ∀ j, 0 < 1 + u * r j) (hroot : finiteEdgeEquation r u = γ) :
    deriv (deriv (finiteEdgeMap γ r)) u / 2 =
      -((n : ℝ)⁻¹ * ∑ j, (r j)^2 / ((1 + u*r j)^3 * u)) := by
  rw [finiteEdgeMap_curvature_eq γ r hu.ne' (fun j ↦ (hden j).ne') hroot,
    (finiteEdgeEquation_hasDerivAt r (fun j ↦ (hden j).ne')).deriv]
  have hterm (j : Fin n) : 2*u*(r j)^2 / (1+u*r j)^3 =
      (2*u^2) * ((r j)^2 / ((1+u*r j)^3 * u)) := by
    field_simp [hu.ne', (hden j).ne']
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  field_simp [hu.ne']

private theorem complex_edge_term (r u d : ℂ)
    (hu : u ≠ 0) (hv : u+d ≠ 0) (hr : 1+u*r ≠ 0)
    (hr' : 1+(u+d)*r ≠ 0) :
    -(u*r/(1+u*r))^2/(u+d) + r/(1+(u+d)*r) -
      (-(u*r/(1+u*r))^2/u + r/(1+u*r)) =
    -d^2 * (r^2/((1+u*r)^3*u)) *
      ((1+d/u)⁻¹ * (1+d*(r/(1+u*r)))⁻¹) := by
  have h₁ : 1+d/u = (u+d)/u := by field_simp
  have h₂ : 1+d*(r/(1+u*r)) = (1+(u+d)*r)/(1+u*r) := by
    generalize hA : 1+u*r = A at hr ⊢
    field_simp [hr]
    subst A
    ring
  rw [h₁,h₂,inv_div,inv_div]
  generalize hA : 1+u*r = A at hr ⊢
  generalize hB : 1+(u+d)*r = B at hr' ⊢
  generalize hV : u+d = V at hv ⊢
  field_simp [hu,hv,hr,hr']
  subst V B A
  ring

private theorem finiteEdgeMapComplex_at_root {n : ℕ} (γ : ℝ) (r : Fin n → ℝ)
    {u : ℝ} (hroot : finiteEdgeEquation r u = γ) (v : ℂ) :
    finiteEdgeMapComplex γ r v = (n : ℂ)⁻¹ * ∑ j,
      (-((u : ℂ)*r j/(1+(u:ℂ)*r j))^2/v + (r j : ℂ)/(1+v*r j)) := by
  rw [← hroot]
  unfold finiteEdgeMapComplex finiteEdgeEquation
  push_cast
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib]
  ring

/-- At a real critical point the quadratic term factors exactly, with one positive
weight per summand and two normalized pole factors. -/
theorem finiteEdgeMapComplex_quadratic_identity {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {u : ℝ}
    (hu : 0 < u) (hden : ∀ j, 0 < 1 + u*r j) (hroot : finiteEdgeEquation r u = γ)
    (d : ℂ) (hv : (u:ℂ)+d ≠ 0) (hr : ∀ j, 1+((u:ℂ)+d)*r j ≠ 0) :
    finiteEdgeMapComplex γ r ((u:ℂ)+d) - (finiteEdgeMap γ r u : ℂ) =
    -d^2 * ((n:ℂ)⁻¹ * ∑ j,
      (((r j)^2 / ((1+u*r j)^3*u) : ℝ) : ℂ) *
        ((1+d/u)⁻¹ * (1+d*(r j/(1+u*r j) : ℝ))⁻¹)) := by
  rw [← finiteEdgeMapComplex_ofReal γ r u, finiteEdgeMapComplex_at_root γ r hroot,
    finiteEdgeMapComplex_at_root γ r hroot, ← mul_sub, ← Finset.sum_sub_distrib]
  have ht := fun j ↦ complex_edge_term (r j : ℂ) u d (by exact_mod_cast hu.ne') hv
    (by exact_mod_cast (hden j).ne') (hr j)
  simp_rw [ht, mul_assoc]
  rw [← Finset.mul_sum]
  push_cast
  ring

private theorem inv_norm_control (a : ℂ) (ha : ‖a‖ ≤ 1/16) :
    1+a ≠ 0 ∧ ‖(1+a)⁻¹‖ ≤ 2 ∧ ‖(1+a)⁻¹-1‖ ≤ 1/8 := by
  have ht := norm_sub_le (1+a) a
  rw [add_sub_cancel_right, norm_one] at ht
  have hl : 1/2 ≤ ‖1+a‖ := by linarith
  have hn : 1+a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hi : ‖(1+a)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith
  refine ⟨hn, hi, ?_⟩
  rw [show (1+a)⁻¹-1 = -a*(1+a)⁻¹ by field_simp [hn]; ring, norm_mul, norm_neg]
  exact (mul_le_mul ha hi (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem inv_product_sub_one (a b : ℂ) (ha : ‖a‖ ≤ 1/16) (hb : ‖b‖ ≤ 1/16) :
    ‖(1+a)⁻¹*(1+b)⁻¹-1‖ ≤ 1/2 := by
  have h₁ := inv_norm_control a ha
  have h₂ := inv_norm_control b hb
  rw [show (1+a)⁻¹*(1+b)⁻¹-1 = ((1+a)⁻¹-1)*(1+b)⁻¹ + ((1+b)⁻¹-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hprod := mul_le_mul h₁.2.2 h₂.2.1 (norm_nonneg _) (by norm_num)
  linarith only [hprod, h₂.2.2]

/-- Within one sixteenth of the distance to every pole, the relative error of the
quadratic approximation is at most one half, uniformly in the number of weights. -/
theorem finiteEdgeMapComplex_quadratic_bound {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {u : ℝ}
    (hu : 0 < u) (hden : ∀ j, 0 < 1+u*r j) (hroot : finiteEdgeEquation r u = γ)
    (d : ℂ) (hd : ‖d‖ ≤ u/16) (hr : ∀ j, ‖d‖ * |r j/(1+u*r j)| ≤ 1/16) :
    ‖finiteEdgeMapComplex γ r ((u:ℂ)+d) - (finiteEdgeMap γ r u : ℂ) -
      ((deriv (deriv (finiteEdgeMap γ r)) u / 2 : ℝ) : ℂ) * d^2‖ ≤
      |deriv (deriv (finiteEdgeMap γ r)) u| / 4 * ‖d‖^2 := by
  let k := fun j ↦ (r j)^2 / ((1+u*r j)^3*u)
  let a := d / (u:ℂ)
  let b := fun j ↦ d * ((r j / (1+u*r j) : ℝ) : ℂ)
  let f := fun j ↦ (1+a)⁻¹*(1+b j)⁻¹
  have ha : ‖a‖ ≤ 1/16 := by
    dsimp [a]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, div_le_iff₀ hu]
    linarith
  have hb (j) : ‖b j‖ ≤ 1/16 := by
    simpa only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs] using hr j
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv : (u:ℂ)+d ≠ 0 := by
    have heq : (u:ℂ)+d = u*(1+a) := by dsimp [a]; field_simp
    rw [heq]
    exact mul_ne_zero hu' (inv_norm_control a ha).1
  have hden' (j) : (1:ℂ)+((u:ℂ)+d)*r j ≠ 0 := by
    have hDj : (1:ℂ)+(u:ℂ)*r j ≠ 0 := by exact_mod_cast (hden j).ne'
    have heq : (1:ℂ)+((u:ℂ)+d)*r j = (1+(u:ℂ)*r j)*(1+b j) := by
      dsimp [b]; push_cast; field_simp [hDj]; ring
    rw [heq]
    exact mul_ne_zero hDj (inv_norm_control _ (hb j)).1
  let K := (n : ℝ)⁻¹ * ∑ j, k j
  have hk (j) : 0 ≤ k j := div_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hden j).le _) hu.le)
  have hK : 0 ≤ K := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hk j)
  have hcurv : deriv (deriv (finiteEdgeMap γ r)) u / 2 = -K :=
    finiteEdgeMap_half_curvature γ r hu hden hroot
  have habs : |deriv (deriv (finiteEdgeMap γ r)) u| / 4 = K/2 := by
    rw [abs_of_nonpos (by linarith only [hcurv,hK])]
    linarith only [hcurv]
  rw [hcurv,habs,finiteEdgeMapComplex_quadratic_identity γ r hu hden hroot d hv hden']
  change ‖-d^2*((n:ℂ)⁻¹*∑ j, (k j : ℂ)*f j) - ((-K : ℝ):ℂ)*d^2‖ ≤ _
  have halg : -d^2*((n:ℂ)⁻¹*∑ j, (k j : ℂ)*f j) - ((-K : ℝ):ℂ)*d^2 =
      -d^2 * ((n:ℂ)⁻¹ * ∑ j, (k j : ℂ)*(f j-1)) := by
    dsimp only [K]
    push_cast
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    ring
  rw [halg,norm_mul,norm_neg,norm_pow,norm_mul,norm_inv]
  have hs : ‖∑ j, (k j : ℂ)*(f j-1)‖ ≤ (∑ j, k j)*(1/2) := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk j)]
    exact mul_le_mul_of_nonneg_left (inv_product_sub_one a (b j) ha (hb j)) (hk j)
  calc
    _ ≤ ‖d‖^2 * (‖(n:ℂ)‖⁻¹ * ((∑ j, k j)*(1/2))) := by gcongr
    _ = _ := by simp [K]; ring

end Papers.arxiv_2612_50207
