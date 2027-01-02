/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatLimitMapDerivative
public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Tactic

/-! # Strict curvature of the population inverse Stieltjes map at an interior solution -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Filter Set
open scoped Topology

theorem hatLimitEquation_deriv_integral (μ : Measure ℝ) [IsFiniteMeasure μ] {H t u : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) :
    let D s := 2*u*(t-s/t)^2 / (1 + u*(t-s/t))^3
    Integrable D μ ∧ HasDerivAt (hatLimitEquation μ t) (∫ s, D s ∂μ) u := by
  let r (s : ℝ) := t-s/t
  let F (v s : ℝ) := (v*r s/(1+v*r s))^2
  let D (v s : ℝ) := 2*v*(r s)^2/(1+v*r s)^3
  have hden {v s : ℝ} (hv : v ∈ Ioo 0 (t/(H-t^2))) (hs : s ∈ Icc 0 H) :
      1+v*r s ≠ 0 := (hatDen_pos ht hH hv hs.2).ne'
  have hc : ContinuousOn (F u) (Icc 0 H) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    unfold F r
    fun_prop (disch := exact hden hu hs)
  have hD : ∀ v ∈ Ioo 0 (t/(H-t^2)), ∀ s ∈ Icc 0 H,
      ContinuousAt (Function.uncurry D) (v,s) := by
    intro v hv s hs
    unfold D Function.uncurry r
    fun_prop (disch := first | exact hden hv hs | exact pow_ne_zero 3 (hden hv hs))
  have hd (v : ℝ) (hv : v ∈ Ioo 0 (t/(H-t^2))) (s : ℝ) (hs : s ∈ Icc 0 H) :
      HasDerivAt (fun w ↦ F w s) (D v s) v := by
    have h := (hasDerivAt_id v).mul_const (r s)
    convert ((h.fun_div (h.const_add 1) (hden hv hs)).pow 2) using 1
    · funext w; rfl
    · simp [id, D]; field_simp [hden hv hs]; ring
  exact integral_deriv_on_strip μ hμ hu F D (by intro v; dsimp [F, r]; fun_prop)
    (by dsimp [D, r]; fun_prop) hc hD hd

/-- A positive value of the population equation implies a strictly positive slope:
if the derivative integrand vanished almost everywhere, the equation integrand would too. -/
theorem hatLimitEquation_deriv_pos (μ : Measure ℝ) [IsFiniteMeasure μ] {H t u : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hpos : 0 < hatLimitEquation μ t u) :
    0 < deriv (hatLimitEquation μ t) u := by
  let r (s : ℝ) := t-s/t
  let D (s : ℝ) := 2*u*(r s)^2/(1+u*r s)^3
  obtain ⟨hi, hd⟩ := hatLimitEquation_deriv_integral μ hμ ht hH hu
  rw [hd.deriv]
  change 0 < ∫ s, D s ∂μ
  have hnn : 0 ≤ᵐ[μ] D := hμ.mono fun s hs ↦ div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hu.1.le) (sq_nonneg _))
    (pow_nonneg (hatDen_pos ht hH hu hs.2).le _)
  by_contra! hz
  have hzero : D =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp
    (le_antisymm hz (integral_nonneg_of_ae hnn))
  have hc : (fun s : ℝ ↦ (u*r s/(1+u*r s))^2) =ᵐ[μ] 0 := by
    filter_upwards [hzero, hμ] with s hds hs
    have hr : r s = 0 := by
      by_contra hrs
      have hstrict : 0 < D s := div_pos (mul_pos (mul_pos (by norm_num) hu.1)
        (sq_pos_of_ne_zero hrs)) (pow_pos (hatDen_pos ht hH hu hs.2) _)
      exact hstrict.ne' hds
    simp [hr]
  exact hpos.ne' ((integral_congr_ae hc).trans (by simp))

/-- At an interior solution of the positive-target population equation, the inverse
Stieltjes map has strictly negative second derivative. -/
theorem hatLimitMap_curvature_neg (μ : Measure ℝ) [IsFiniteMeasure μ] {H t u γ : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H) (hγ : 0 < γ)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hroot : hatLimitEquation μ t u = γ) :
    deriv (deriv (hatLimitMap μ γ t)) u < 0 := by
  obtain ⟨_, hd⟩ := hatLimitEquation_deriv_integral μ hμ ht hH hu
  have hdpos := hatLimitEquation_deriv_pos μ hμ ht hH hu (hroot.symm ▸ hγ)
  have hnear : deriv (hatLimitMap μ γ t) =ᶠ[𝓝 u]
      (fun v ↦ (γ - hatLimitEquation μ t v)/v^2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (hatLimitMap_hasDerivAt μ γ hμ ht hH hv).deriv
  have hz := (hd.const_sub γ).fun_div ((hasDerivAt_id u).pow 2) (pow_ne_zero 2 hu.1.ne')
  have heq : deriv (deriv (hatLimitMap μ γ t)) u = -deriv (hatLimitEquation μ t) u / u^2 := by
    rw [hnear.deriv_eq]
    change deriv (fun v ↦ (γ - hatLimitEquation μ t v) / (id ^ (2 : ℕ)) v) u = _
    rw [hz.deriv, hd.deriv, hroot]
    simp [id]
    field_simp [hu.1.ne']
  rw [heq]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hdpos) (sq_pos_of_pos hu.1)

end Papers.arxiv_2612_50207
