/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15678.SpatialSmoothing

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Viscous Transport-Heat Equations and Barrier Maximum Principles

This module establishes the classical solution predicates and maximum principles for linear
viscous transport-heat equations `h_t + b · Dh - ε Δh = f`, `h(·, 0) = 0`:
- `timeDeriv`, `IsClassicalParabolicSol`, `SolvesViscousLin`;
- `laplacian_eq_sum_partialDeriv`: identification of `Δ` with multi-index partials;
- `viscousLin_damped_max_principle`, `viscousLin_max_principle_linear`, `viscousLin_unique`,
  `viscousLin_comparison`: comparison and maximum principles via quadratic spatial barriers.
-/

namespace Papers.arxiv_2611_15678

open Filter Finset InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

public section

noncomputable section
/-! ### Classical Parabolic Solutions and Time Derivative -/

/-- Time derivative `∂ₜ h(x, t)` computed within `[0, T]` so right endpoints `t = T` are
intrinsic to the slab `[0, T]`. -/
@[expose] def timeDeriv {n : ℕ} (T : ℝ) (h : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  derivWithin (h x) (Set.Icc 0 T) t

theorem timeDeriv_def {n : ℕ} (T : ℝ) (h : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    timeDeriv T h x t = derivWithin (h x) (Set.Icc 0 T) t :=
  rfl

theorem timeDeriv_eq_of_hasDerivWithinAt {n : ℕ} {T : ℝ} (hT : 0 < T)
    {h : Euc n → ℝ → ℝ} {x : Euc n} {t d : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hd : HasDerivWithinAt (h x) d (Set.Icc 0 T) t) :
    timeDeriv T h x t = d :=
  hd.derivWithin (uniqueDiffOn_Icc hT t ht)

/-- Classical bounded `C²` spatial, `C¹` time parabolic solution predicate on `ℝⁿ × [0, T]`. -/
structure IsClassicalParabolicSol (n : ℕ) (T : ℝ) (h : Euc n → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ Set.Icc 0 T)
  spatial_bd : HasBoundedSpatialDerivs n T 2 h
  diff_time : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T,
    HasDerivWithinAt (h x) (timeDeriv T h x t) (Set.Icc 0 T) t

/-- Classical solution predicate for `h_t + b · Dh - ε Δh = f` on `ℝⁿ × (0, T]`, `h(·, 0) = 0`. -/
structure SolvesViscousLin (n : ℕ) (T ε : ℝ) (b : Euc n → ℝ → Euc n)
    (f h : Euc n → ℝ → ℝ) : Prop where
  classical : IsClassicalParabolicSol n T h
  init_zero : ∀ x : Euc n, h x 0 = 0
  eq_pde : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T,
    timeDeriv T h x t + inner ℝ (b x t) (spatialGradVec h x t) -
      ε * Laplacian.laplacian (fun y ↦ h y t) x = f x t

theorem IsClassicalParabolicSol.add {n : ℕ} {T : ℝ} (hT : 0 < T) {u v : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) (hv : IsClassicalParabolicSol n T v) :
    IsClassicalParabolicSol n T (fun x t ↦ u x t + v x t) where
  cont := hu.cont.add hv.cont
  spatial_bd := hu.spatial_bd.add hv.spatial_bd
  diff_time x t ht := by
    have hsum : HasDerivWithinAt (fun s ↦ u x s + v x s)
        (timeDeriv T u x t + timeDeriv T v x t) (Set.Icc 0 T) t :=
      (hu.diff_time x t ht).add (hv.diff_time x t ht)
    rw [timeDeriv_eq_of_hasDerivWithinAt hT (Set.Ioc_subset_Icc_self ht) hsum]
    exact hsum

theorem IsClassicalParabolicSol.const_smul {n : ℕ} {T : ℝ} (hT : 0 < T) (c : ℝ)
    {u : Euc n → ℝ → ℝ} (hu : IsClassicalParabolicSol n T u) :
    IsClassicalParabolicSol n T (fun x t ↦ c * u x t) where
  cont := hu.cont.const_smul c
  spatial_bd := hu.spatial_bd.const_smul c
  diff_time x t ht := by
    have hsm : HasDerivWithinAt (fun s ↦ c * u x s) (c * timeDeriv T u x t) (Set.Icc 0 T) t :=
      (hu.diff_time x t ht).const_mul c
    rw [timeDeriv_eq_of_hasDerivWithinAt hT (Set.Ioc_subset_Icc_self ht) hsm]
    exact hsm

theorem IsClassicalParabolicSol.sub {n : ℕ} {T : ℝ} (hT : 0 < T) {u v : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) (hv : IsClassicalParabolicSol n T v) :
    IsClassicalParabolicSol n T (fun x t ↦ u x t - v x t) := by
  have hv' := hv.const_smul hT (-1)
  have heq : (fun x t ↦ u x t - v x t) = fun x t ↦ u x t + (-1) * v x t := by
    ext x t; ring
  rw [heq]
  exact hu.add hT hv'

theorem timeDeriv_add {n : ℕ} {T : ℝ} (hT : 0 < T) {u v : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) (hv : IsClassicalParabolicSol n T v)
    (x : Euc n) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    timeDeriv T (fun y s ↦ u y s + v y s) x t = timeDeriv T u x t + timeDeriv T v x t :=
  timeDeriv_eq_of_hasDerivWithinAt hT (Set.Ioc_subset_Icc_self ht)
    ((hu.diff_time x t ht).add (hv.diff_time x t ht))

theorem timeDeriv_sub {n : ℕ} {T : ℝ} (hT : 0 < T) {u v : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) (hv : IsClassicalParabolicSol n T v)
    (x : Euc n) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    timeDeriv T (fun y s ↦ u y s - v y s) x t = timeDeriv T u x t - timeDeriv T v x t :=
  timeDeriv_eq_of_hasDerivWithinAt hT (Set.Ioc_subset_Icc_self ht)
    ((hu.diff_time x t ht).sub (hv.diff_time x t ht))

theorem timeDeriv_const_mul {n : ℕ} {T : ℝ} (hT : 0 < T) (c : ℝ) {u : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    timeDeriv T (fun y s ↦ c * u y s) x t = c * timeDeriv T u x t :=
  timeDeriv_eq_of_hasDerivWithinAt hT (Set.Ioc_subset_Icc_self ht)
    ((hu.diff_time x t ht).const_mul c)

/-- Identification of the inner-product-space Laplacian with `∑ᵢ D^{2 eᵢ} w` on `ℝⁿ`. -/
theorem laplacian_eq_sum_partialDeriv {n : ℕ} {w : Euc n → ℝ → ℝ} {t : ℝ}
    (hw : ContDiff ℝ (2 : ℕ) (fun y ↦ w y t)) (x : Euc n) :
    Laplacian.laplacian (fun y ↦ w y t) x =
      ∑ i : Fin n, spatialPartial (Pi.single i 2) w x t := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ w y t)) x :=
    (hw.contDiffAt.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply]
  rw [spatialPartial_def]
  change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z t) y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) =
    MultiIndex.partialDerivAlpha (Pi.single i 2) (fun y ↦ w y t) x
  have heq : MultiIndex.partialDerivAlpha (Pi.single i 2) (fun y ↦ w y t) x =
      PaperLib.Analysis.PDE.partialDeriv i
        (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t)) x := by
    rw [MultiIndex.partialDerivAlpha_single]
    rfl
  rw [heq, PaperLib.Analysis.PDE.partialDeriv_apply]
  congr 1

theorem spatialGradVec_add_pt {n : ℕ} {u v : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) (hv : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    spatialGradVec (fun y s ↦ u y s + v y s) x t =
      spatialGradVec u x t + spatialGradVec v x t := by
  ext i
  simp only [spatialGradVec_apply, PiLp.add_apply, PaperLib.Analysis.PDE.partialDeriv_apply]
  have hfn : (fun y ↦ u y t + v y t) = (fun y ↦ u y t) + fun y ↦ v y t := rfl
  rw [hfn, (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv, add_apply]

theorem spatialGradVec_sub_pt {n : ℕ} {u v : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) (hv : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    spatialGradVec (fun y s ↦ u y s - v y s) x t =
      spatialGradVec u x t - spatialGradVec v x t := by
  ext i
  simp only [spatialGradVec_apply, PiLp.sub_apply, PaperLib.Analysis.PDE.partialDeriv_apply]
  have hfn : (fun y ↦ u y t - v y t) = (fun y ↦ u y t) - fun y ↦ v y t := rfl
  rw [hfn, (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv, sub_apply]

theorem inner_spatialGradVec_eq_fderiv {n : ℕ} {w : Euc n → ℝ → ℝ} {x ξ : Euc n} {t : ℝ} :
    inner ℝ ξ (spatialGradVec w x t) = fderiv ℝ (fun y ↦ w y t) x ξ := by
  conv_rhs => rw [euc_eq_sum_single ξ, map_sum]
  simp only [map_smul, smul_eq_mul, PiLp.inner_apply, spatialGradVec_apply,
    RCLike.inner_apply, conj_trivial, PaperLib.Analysis.PDE.partialDeriv_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### Quadratic Spatial Barrier and Maximum Principles -/

private lemma localMax_second_deriv_nonpos_coord {n : ℕ} {f : Euc n → ℝ} {x : Euc n}
    (hmax : IsLocalMax f x) (hf : ContDiffAt ℝ (2 : ℕ) f x) (i : Fin n) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) ≤ 0 := by
  let e : Euc n := EuclideanSpace.single i 1
  let g : ℝ → ℝ := fun s ↦ f (x + s • e)
  have hmap : Filter.Tendsto (fun s : ℝ ↦ x + s • e) (nhds 0) (nhds x) := by
    have hc : ContinuousAt (fun s : ℝ ↦ x + s • e) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun s : ℝ ↦ x + s • e)).continuousAt
    simpa only [zero_smul, add_zero] using hc.tendsto
  have hmax_g : IsLocalMax g 0 := by
    change ∀ᶠ s in nhds (0 : ℝ), g s ≤ g 0
    simpa only [g, zero_smul, add_zero] using hmap.eventually hmax
  have hderiv1 : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt g (fderiv ℝ f (x + s • e) e) s := by
    have hev : ∀ᶠ z in nhds x, ContDiffAt ℝ (2 : ℕ) f z :=
      hf.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top 2))
    filter_upwards [hmap.eventually hev] with s hs
    have hd_f : HasFDerivAt f (fderiv ℝ f (x + s • e)) (x + s • e) :=
      (hs.differentiableAt (by norm_num)).hasFDerivAt
    have hd_l : HasDerivAt (fun τ : ℝ ↦ x + τ • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x
    exact hd_f.comp_hasDerivAt s hd_l
  have hderiv0 : fderiv ℝ f x e = 0 := by
    have h0 : HasDerivAt g (fderiv ℝ f x e) 0 := by
      simpa only [zero_smul, add_zero] using hderiv1.self_of_nhds
    exact hmax_g.hasDerivAt_eq_zero h0
  let g₁ : ℝ → ℝ := fun s ↦ fderiv ℝ f (x + s • e) e
  have hderiv2 : HasDerivAt g₁ (fderiv ℝ (fun y ↦ fderiv ℝ f y e) x e) 0 := by
    have hcd1 : ContDiffAt ℝ (1 : ℕ) (fun y ↦ fderiv ℝ f y e) x :=
      (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiffAt_const
    have hd_f : HasFDerivAt (fun y ↦ fderiv ℝ f y e)
        (fderiv ℝ (fun y ↦ fderiv ℝ f y e) x) (x + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using (hcd1.differentiableAt (by norm_num)).hasFDerivAt
    have hd_l : HasDerivAt (fun τ : ℝ ↦ x + τ • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    change HasDerivAt ((fun y ↦ fderiv ℝ f y e) ∘ fun τ : ℝ ↦ x + τ • e) _ 0
    convert hd_f.comp_hasDerivAt 0 hd_l
  by_contra hpos
  have hgt0 : 0 < fderiv ℝ (fun y ↦ fderiv ℝ f y e) x e := lt_of_not_ge hpos
  have htend : Filter.Tendsto (fun s : ℝ ↦ (g₁ s - g₁ 0) / s) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (fderiv ℝ (fun y ↦ fderiv ℝ f y e) x e)) := by
    have hslope := hderiv2.tendsto_slope_zero
    refine hslope.congr (fun s ↦ ?_)
    simp only [zero_add, smul_eq_mul, inv_mul_eq_div]
  have hpos_g1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < g₁ s := by
    have hne_tend : Filter.Tendsto (fun s : ℝ ↦ (g₁ s - g₁ 0) / s) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fderiv ℝ (fun y ↦ fderiv ℝ f y e) x e)) :=
      htend.mono_left (nhdsWithin_mono 0 fun s hs ↦ ne_of_gt hs)
    have hlt := hne_tend.eventually (Ioi_mem_nhds hgt0)
    filter_upwards [hlt, self_mem_nhdsWithin] with s hs_q hs0
    have hs_pos : 0 < s := hs0
    have hdiff_pos : 0 < g₁ s - g₁ 0 := (div_pos_iff_of_pos_right hs_pos).mp hs_q
    have hg10 : g₁ 0 = 0 := by simpa only [g₁, zero_smul, add_zero] using hderiv0
    linarith
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_g1
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hpos_g1
  have hcomb := hderiv1.and (hmax_g.mono fun _ h ↦ h)
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨r, hr_pos, hr_prop⟩ := hcomb
  let b : ℝ := min (r / 2) (δ / 2)
  have hb_pos : 0 < b := lt_min (half_pos hr_pos) (half_pos hδ_pos)
  have hmono : ∀ s ∈ Set.Icc (0 : ℝ) b, HasDerivAt g (g₁ s) s ∧
      (0 < s → 0 < g₁ s) ∧ g s ≤ g 0 := by
    intro s hs
    have hdist_r : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
    obtain ⟨hd_s, hmax_s⟩ := hr_prop hdist_r
    refine ⟨hd_s, fun hs0 ↦ ?_, hmax_s⟩
    have hdist_δ : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos))
    exact hδ_prop hdist_δ hs0
  have hmvt := exists_hasDerivAt_eq_slope g g₁ hb_pos
    (fun s hs ↦ (hmono s hs).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hmono s (Set.Ioo_subset_Icc_self hs)).1)
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := hmvt
  have hξ_pos : 0 < g₁ ξ := (hmono ξ (Set.Ioo_subset_Icc_self hξ_mem)).2.1 hξ_mem.1
  have hg_le : g b ≤ g 0 := (hmono b ⟨hb_pos.le, le_rfl⟩).2.2
  have hdiv_nonpos : (g b - g 0) / (b - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hb_pos.le)
  linarith

private lemma localMax_laplacian_nonpos {n : ℕ} {f : Euc n → ℝ} {x : Euc n}
    (hmax : IsLocalMax f x) (hf : ContDiff ℝ (2 : ℕ) f) :
    Laplacian.laplacian f x ≤ 0 := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simpa only [EuclideanSpace.basisFun_apply] using
    localMax_second_deriv_nonpos_coord hmax hf.contDiffAt i

/-- Core interior-maximum barrier estimate: if `Z(x, t) = u(x, t) - (δ ϕ(x, t) + η t)` reaches
its maximum on `closedBall 0 R ×ˢ [0, T]` at an interior spatial point `‖x*‖ < R` and positive
time `t* ∈ (0, T]`, then `(L_b^ε u)(x*, t*) ≥ η + δ (1 + ‖x*‖²) exp(K_b t*)`. -/
private lemma viscousLin_barrier_interior_ineq {n : ℕ} {T ε M_b δ η R : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (hδ : 0 < δ) (_hR : 0 < R)
    {b : Euc n → Euc n} {u : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) (hb : ∀ x, ‖b x‖ ≤ M_b)
    {xstar : Euc n} {tstar : ℝ} (ht : tstar ∈ Set.Ioc 0 T) (hx : xstar ∈ Metric.ball 0 R)
    (hmax : IsMaxOn (fun p : Euc n × ℝ ↦
      u p.1 p.2 - (δ * ((1 + ‖p.1‖ ^ 2) * Real.exp ((M_b + 2 * (n : ℝ) * ε + 1) * p.2)) +
        η * p.2)) (Metric.closedBall 0 R ×ˢ Set.Icc 0 T) (xstar, tstar)) :
    η + δ * ((1 + ‖xstar‖ ^ 2) * Real.exp ((M_b + 2 * (n : ℝ) * ε + 1) * tstar)) ≤
      timeDeriv T u xstar tstar + inner ℝ (b xstar) (spatialGradVec u xstar tstar) -
        ε * Laplacian.laplacian (fun y ↦ u y tstar) xstar := by
  let K_b : ℝ := M_b + 2 * (n : ℝ) * ε + 1
  let ϕ : Euc n → ℝ → ℝ := fun y s ↦ (1 + ‖y‖ ^ 2) * Real.exp (K_b * s)
  let B : Euc n → ℝ → ℝ := fun y s ↦ δ * ϕ y s + η * s
  let Z : Euc n → ℝ → ℝ := fun y s ↦ u y s - B y s
  have ht_cc : tstar ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
  have hx_cb : xstar ∈ Metric.closedBall 0 R := Metric.ball_subset_closedBall hx
  have hB_t : HasDerivWithinAt (B xstar)
      (δ * (K_b * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar))) + η) (Set.Icc 0 T) tstar := by
    have h1 : HasDerivAt (fun s : ℝ ↦ K_b * s) K_b tstar := by
      simpa using (hasDerivAt_id tstar).const_mul K_b
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (K_b * s)) (Real.exp (K_b * tstar) * K_b) tstar :=
      h1.exp
    have h3 : HasDerivAt (ϕ xstar) ((1 + ‖xstar‖ ^ 2) * (Real.exp (K_b * tstar) * K_b)) tstar :=
      h2.const_mul (1 + ‖xstar‖ ^ 2)
    have h4 : HasDerivAt (B xstar)
        (δ * (K_b * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar))) + η) tstar := by
      have hm := (h3.const_mul δ).add ((hasDerivAt_id tstar).const_mul η)
      refine hm.congr_deriv ?_
      ring
    exact h4.hasDerivWithinAt
  have hZ_t : HasDerivWithinAt (Z xstar)
      (timeDeriv T u xstar tstar -
        (δ * (K_b * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar))) + η))
      (Set.Icc 0 T) tstar :=
    (hu.diff_time xstar tstar ht).sub hB_t
  have hZ_max_le : ∀ y ∈ Metric.closedBall (0 : Euc n) R, ∀ s ∈ Set.Icc 0 T,
      Z y s ≤ Z xstar tstar := fun y hy s hs ↦ by
    simpa only [Z, B, ϕ, K_b] using (isMaxOn_iff.mp hmax) (y, s) ⟨hy, hs⟩
  have hmax_t : IsLocalMaxOn (Z xstar) (Set.Icc 0 T) tstar :=
    (isMaxOn_iff.mpr fun s hs ↦ hZ_max_le xstar hx_cb s hs).isLocalMaxOn
  have hseg : segment ℝ tstar 0 ⊆ Set.Icc 0 T :=
    (convex_Icc (0 : ℝ) T).segment_subset ht_cc ⟨le_rfl, hT.le⟩
  have htan : (0 : ℝ) - tstar ∈ posTangentConeAt (Set.Icc 0 T) tstar :=
    sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnonpos_t := hmax_t.hasFDerivWithinAt_nonpos hZ_t.hasFDerivWithinAt htan
  simp only [ContinuousLinearMap.toSpanSingleton_apply, zero_sub, smul_eq_mul] at hnonpos_t
  have hZt_nonneg : δ * (K_b * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar))) + η ≤
      timeDeriv T u xstar tstar := by
    have hmul : (timeDeriv T u xstar tstar -
        (δ * (K_b * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar))) + η)) * tstar ≥ 0 := by
      nlinarith
    have hle : 0 ≤ timeDeriv T u xstar tstar -
        (δ * (K_b * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar))) + η) :=
      nonneg_of_mul_nonneg_left hmul ht.1
    linarith
  have hu_cd2 : ContDiff ℝ (2 : ℕ) (fun y ↦ u y tstar) :=
    ((hasBoundedSpatialDerivs_iff _).mp hu.spatial_bd).1 tstar ht_cc
  have hsq_cd : ContDiff ℝ (2 : ℕ) (fun y : Euc n ↦ 1 + ‖y‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hB_cd2 : ContDiff ℝ (2 : ℕ) (fun y ↦ B y tstar) :=
    ((hsq_cd.mul contDiff_const).const_smul δ).add contDiff_const
  have hZ_cd2 : ContDiff ℝ (2 : ℕ) (fun y ↦ Z y tstar) := hu_cd2.sub hB_cd2
  have hmax_x : IsLocalMax (fun y ↦ Z y tstar) xstar := by
    have hball_mem : Metric.ball (0 : Euc n) R ∈ 𝓝 xstar := Metric.isOpen_ball.mem_nhds hx
    filter_upwards [hball_mem] with y hy
    exact hZ_max_le y (Metric.ball_subset_closedBall hy) tstar ht_cc
  have hZfderiv0 : fderiv ℝ (fun y ↦ Z y tstar) xstar = 0 :=
    hmax_x.fderiv_eq_zero
  have hBfderiv : HasFDerivAt (fun y ↦ B y tstar)
      ((δ * Real.exp (K_b * tstar)) • (2 • innerSL ℝ xstar)) xstar := by
    have hsq_fd : HasFDerivAt (fun y : Euc n ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ xstar) xstar := by
      have hd := (hsq_cd.differentiable (by norm_num) xstar).hasFDerivAt
      have hfd_eq : fderiv ℝ (fun y : Euc n ↦ 1 + ‖y‖ ^ 2) xstar = 2 • innerSL ℝ xstar := by
        rw [show (fun y : Euc n ↦ 1 + ‖y‖ ^ 2) = fun y : Euc n ↦ (1 : ℝ) + ‖y‖ ^ 2 from rfl,
          fderiv_const_add, fderiv_norm_sq]
        simp only [Pi.smul_apply]
      rwa [hfd_eq] at hd
    have hB_eq : (fun y ↦ B y tstar) =
        fun y ↦ (δ * Real.exp (K_b * tstar)) * (1 + ‖y‖ ^ 2) + η * tstar := by
      ext y; simp only [B, ϕ]; ring
    rw [hB_eq]
    exact (hsq_fd.const_mul (δ * Real.exp (K_b * tstar))).add_const (η * tstar)
  have hu_fd : HasFDerivAt (fun y ↦ u y tstar) (fderiv ℝ (fun y ↦ u y tstar) xstar) xstar :=
    (hu_cd2.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  have hZ_fd : HasFDerivAt (fun y ↦ Z y tstar)
      (fderiv ℝ (fun y ↦ u y tstar) xstar -
        (δ * Real.exp (K_b * tstar)) • (2 • innerSL ℝ xstar)) xstar :=
    hu_fd.sub hBfderiv
  have hufderiv_eq : fderiv ℝ (fun y ↦ u y tstar) xstar =
      (δ * Real.exp (K_b * tstar)) • (2 • innerSL ℝ xstar) := by
    have heq := hZ_fd.fderiv
    rw [hZfderiv0] at heq
    exact sub_eq_zero.mp heq.symm
  have hb_grad : inner ℝ (b xstar) (spatialGradVec u xstar tstar) =
      2 * (δ * Real.exp (K_b * tstar)) * inner ℝ xstar (b xstar) := by
    rw [inner_spatialGradVec_eq_fderiv, hufderiv_eq]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hΔZ : Laplacian.laplacian (fun y ↦ Z y tstar) xstar ≤ 0 :=
    localMax_laplacian_nonpos hmax_x hZ_cd2
  have hΔZ_eq : Laplacian.laplacian (fun y ↦ Z y tstar) xstar =
      Laplacian.laplacian (fun y ↦ u y tstar) xstar -
        Laplacian.laplacian (fun y ↦ B y tstar) xstar := by
    have hZ_fn : (fun y ↦ Z y tstar) = (fun y ↦ u y tstar) - fun y ↦ B y tstar := rfl
    rw [hZ_fn, hu_cd2.contDiffAt.laplacian_sub hB_cd2.contDiffAt]
  have hΔB : Laplacian.laplacian (fun y ↦ B y tstar) xstar =
      2 * (n : ℝ) * (δ * Real.exp (K_b * tstar)) := by
    have hB_eq2 : (fun y ↦ B y tstar) =
        (fun y : Euc n ↦ (δ * Real.exp (K_b * tstar)) • (1 + ‖y‖ ^ 2)) +
          fun _ ↦ η * tstar := by
      ext y; simp only [B, ϕ, Pi.add_apply, smul_eq_mul]; ring
    have hadd := ((hsq_cd.const_smul (δ * Real.exp (K_b * tstar))).contDiffAt
      (x := xstar)).laplacian_add (contDiffAt_const (c := η * tstar) (x := xstar))
    have hsm_fn : (fun y : Euc n ↦ (δ * Real.exp (K_b * tstar)) • (1 + ‖y‖ ^ 2)) =
        (δ * Real.exp (K_b * tstar)) • fun y : Euc n ↦ 1 + ‖y‖ ^ 2 := rfl
    rw [hB_eq2, hadd, InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero, hsm_fn,
      InnerProductSpace.laplacian_smul _ (hsq_cd.contDiffAt (x := xstar))]
    have hsq_eq :
        (fun y : Euc n ↦ 1 + ‖y‖ ^ 2) = (fun _ ↦ (1 : ℝ)) + fun y : Euc n ↦ ‖y‖ ^ 2 := rfl
    have hsq_add := (contDiffAt_const (c := (1 : ℝ)) (x := xstar)).laplacian_add
      ((contDiff_norm_sq ℝ).contDiffAt (x := xstar))
    rw [hsq_eq, hsq_add, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, smul_eq_mul]
    ring
  have hΔu_le : Laplacian.laplacian (fun y ↦ u y tstar) xstar ≤
      2 * (n : ℝ) * (δ * Real.exp (K_b * tstar)) := by
    linarith [hΔZ, hΔZ_eq, hΔB]
  have hinner_bd : - (M_b * (1 + ‖xstar‖ ^ 2)) ≤ 2 * inner ℝ xstar (b xstar) := by
    have h1 : |2 * inner ℝ xstar (b xstar)| ≤ 2 * ‖xstar‖ * M_b := by
      rw [abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm xstar (b xstar)).trans
          (mul_le_mul_of_nonneg_left (hb xstar) (norm_nonneg _))) zero_le_two
    have h2 : 2 * ‖xstar‖ ≤ 1 + ‖xstar‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖xstar‖)]
    have hMb0 : 0 ≤ M_b := (norm_nonneg (b xstar)).trans (hb xstar)
    have h3 : 2 * ‖xstar‖ * M_b ≤ M_b * (1 + ‖xstar‖ ^ 2) := by
      calc
        2 * ‖xstar‖ * M_b ≤ (1 + ‖xstar‖ ^ 2) * M_b := mul_le_mul_of_nonneg_right h2 hMb0
        _ = M_b * (1 + ‖xstar‖ ^ 2) := mul_comm _ _
    linarith [neg_abs_le (2 * inner ℝ xstar (b xstar)), h1, h3]
  have hgrad_lb : -(M_b * ((1 + ‖xstar‖ ^ 2) * (δ * Real.exp (K_b * tstar)))) ≤
      inner ℝ (b xstar) (spatialGradVec u xstar tstar) := by
    rw [hb_grad]
    have hexp_pos : 0 < δ * Real.exp (K_b * tstar) := mul_pos hδ (Real.exp_pos _)
    have hm := mul_le_mul_of_nonneg_right hinner_bd hexp_pos.le
    linarith
  have h1le : (1 : ℝ) ≤ 1 + ‖xstar‖ ^ 2 := by nlinarith [sq_nonneg ‖xstar‖]
  have hΔ_lb : -(2 * (n : ℝ) * ε * ((1 + ‖xstar‖ ^ 2) * (δ * Real.exp (K_b * tstar)))) ≤
      -(ε * Laplacian.laplacian (fun y ↦ u y tstar) xstar) := by
    have hεΔ := mul_le_mul_of_nonneg_left hΔu_le hε
    have hexp_pos : 0 < δ * Real.exp (K_b * tstar) := mul_pos hδ (Real.exp_pos _)
    have hprod : 2 * (n : ℝ) * ε * (δ * Real.exp (K_b * tstar)) ≤
        2 * (n : ℝ) * ε * ((1 + ‖xstar‖ ^ 2) * (δ * Real.exp (K_b * tstar))) := by
      have hc0 : 0 ≤ 2 * (n : ℝ) * ε := by positivity
      calc
        2 * (n : ℝ) * ε * (δ * Real.exp (K_b * tstar))
          = 2 * (n : ℝ) * ε * (1 * (δ * Real.exp (K_b * tstar))) := by ring
        _ ≤ 2 * (n : ℝ) * ε * ((1 + ‖xstar‖ ^ 2) * (δ * Real.exp (K_b * tstar))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1le hexp_pos.le) hc0
    linarith
  have htot : η + δ * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar)) ≤
      (δ * (K_b * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar))) + η) -
        M_b * ((1 + ‖xstar‖ ^ 2) * (δ * Real.exp (K_b * tstar))) -
        2 * (n : ℝ) * ε * ((1 + ‖xstar‖ ^ 2) * (δ * Real.exp (K_b * tstar))) := by
    dsimp only [K_b]; ring_nf; rfl
  linarith [hZt_nonneg, hgrad_lb, hΔ_lb, htot]

/-- Shared quadratic-barrier domain sweep: for `M_u ≥ |u|` and `u(·, 0) ≤ K₀`, chooses `R` so
any boundary point `‖x*‖ = R` has `Z ≤ K₀`. If interior maxima satisfy `Z(x*, t*) ≤ K₀`,
then `u x t ≤ K₀`. -/
private lemma viscousLin_barrier_sweep {n : ℕ} {T ε M_b : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε)
    {b : Euc n → ℝ → Euc n} {u : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u)
    (hb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b x t‖ ≤ M_b)
    {K₀ η : ℝ} (hinit : ∀ x, u x 0 ≤ K₀) (hη0 : 0 ≤ η)
    (hint : ∀ (δ R : ℝ) (xstar : Euc n) (tstar : ℝ), 0 < δ → 0 < R →
      tstar ∈ Set.Ioc 0 T → xstar ∈ Metric.ball 0 R →
      IsMaxOn (fun p : Euc n × ℝ ↦
        u p.1 p.2 - (δ * ((1 + ‖p.1‖ ^ 2) * Real.exp ((M_b + 2 * (n : ℝ) * ε + 1) * p.2)) +
          η * p.2)) (Metric.closedBall 0 R ×ˢ Set.Icc 0 T) (xstar, tstar) →
      K₀ < u xstar tstar -
        (δ * ((1 + ‖xstar‖ ^ 2) * Real.exp ((M_b + 2 * (n : ℝ) * ε + 1) * tstar)) +
          η * tstar) →
      False) :
    ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ K₀ + η * t := by
  let K_b : ℝ := M_b + 2 * (n : ℝ) * ε + 1
  have hKb0 : 0 ≤ K_b := by
    dsimp only [K_b]
    have hx := hu.spatial_bd
    have hMb0 : 0 ≤ M_b := (norm_nonneg (b 0 0)).trans (hb 0 0 ⟨le_rfl, hT.le⟩)
    positivity
  let M_u : ℝ := spatialNorm n T 2 u
  have hZ_bd : ∀ (δ : ℝ), 0 < δ → ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      u x t - (δ * ((1 + ‖x‖ ^ 2) * Real.exp (K_b * t)) + η * t) ≤ K₀ := by
    intro δ hδ x t ht
    let R : ℝ := max (‖x‖ + 1) (√(max 0 ((M_u - K₀) / δ)) + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hR_norm : ‖x‖ < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    have hR_sq : M_u - K₀ ≤ δ * R ^ 2 := by
      have hsub : √(max 0 ((M_u - K₀) / δ)) < R :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have hsq : max 0 ((M_u - K₀) / δ) ≤ R ^ 2 := by
        calc
          max 0 ((M_u - K₀) / δ) = (√(max 0 ((M_u - K₀) / δ))) ^ 2 :=
              (Real.sq_sqrt (le_max_left _ _)).symm
          _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsub.le 2
      have hdiv := (le_max_right 0 ((M_u - K₀) / δ)).trans hsq
      rw [mul_comm]
      exact (div_le_iff₀ hδ).mp hdiv
    let Z : Euc n × ℝ → ℝ := fun p ↦
      u p.1 p.2 - (δ * ((1 + ‖p.1‖ ^ 2) * Real.exp (K_b * p.2)) + η * p.2)
    have hcomp : IsCompact (Metric.closedBall (0 : Euc n) R ×ˢ Set.Icc (0 : ℝ) T) :=
      (isCompact_closedBall 0 R).prod isCompact_Icc
    have hne : (Metric.closedBall (0 : Euc n) R ×ˢ Set.Icc (0 : ℝ) T).Nonempty :=
      ⟨(0, 0), Metric.mem_closedBall_self hR_pos.le, ⟨le_rfl, hT.le⟩⟩
    have hZ_cont : ContinuousOn Z (Metric.closedBall (0 : Euc n) R ×ˢ Set.Icc (0 : ℝ) T) := by
      have hB_cont : Continuous fun p : Euc n × ℝ ↦
          δ * ((1 + ‖p.1‖ ^ 2) * Real.exp (K_b * p.2)) + η * p.2 := by
        have h1 : Continuous fun p : Euc n × ℝ ↦ (1 + ‖p.1‖ ^ 2) :=
          continuous_const.add ((continuous_norm.pow 2).comp continuous_fst)
        have h2 : Continuous fun p : Euc n × ℝ ↦ Real.exp (K_b * p.2) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_snd)
        exact (continuous_const.mul (h1.mul h2)).add (continuous_const.mul continuous_snd)
      exact (hu.cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)).sub hB_cont.continuousOn
    obtain ⟨⟨xstar, tstar⟩, ⟨hx_cb, ht_cc⟩, hmax⟩ := hcomp.exists_isMaxOn hne hZ_cont
    have hx_le : Z (x, t) ≤ Z (xstar, tstar) :=
      hmax ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hR_norm.le), ht⟩
    by_contra hgt
    have hZ_gt : K₀ < Z (xstar, tstar) := lt_of_not_ge fun hle ↦ hgt (hx_le.trans hle)
    by_cases ht0 : tstar = 0
    · subst ht0
      have hϕ_pos : 0 < δ * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * 0)) := by positivity
      linarith [hinit xstar, hZ_gt]
    · have ht_ioc : tstar ∈ Set.Ioc 0 T := ⟨lt_of_le_of_ne ht_cc.1 (Ne.symm ht0), ht_cc.2⟩
      by_cases hx_bd : R ≤ ‖xstar‖
      · have hexp_ge1 : 1 ≤ Real.exp (K_b * tstar) :=
          Real.one_le_exp (mul_nonneg hKb0 ht_cc.1)
        have hϕ_ge : δ * R ^ 2 ≤ δ * ((1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar)) := by
          have h1 : R ^ 2 ≤ 1 + ‖xstar‖ ^ 2 := by
            have := pow_le_pow_left₀ hR_pos.le hx_bd 2
            linarith
          have h2 : R ^ 2 ≤ (1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar) := calc
            R ^ 2 = R ^ 2 * 1 := (mul_one _).symm
            _ ≤ (1 + ‖xstar‖ ^ 2) * Real.exp (K_b * tstar) :=
              mul_le_mul h1 hexp_ge1 zero_le_one (by positivity)
          exact mul_le_mul_of_nonneg_left h2 hδ.le
        have hu_bd : u xstar tstar ≤ M_u :=
          (le_abs_self _).trans (norm_le_spatialNorm hu.spatial_bd xstar ht_cc)
        have hηt : 0 ≤ η * tstar := mul_nonneg hη0 ht_cc.1
        linarith [hZ_gt, hR_sq, hϕ_ge, hu_bd, hηt]
      · have hx_ball : xstar ∈ Metric.ball (0 : Euc n) R := by
          simpa only [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hx_bd
        exact hint δ R xstar tstar hδ hR_pos ht_ioc hx_ball hmax hZ_gt
  intro x t ht
  by_contra hnot
  have hpos_gap : 0 < u x t - (K₀ + η * t) := by linarith
  let B₀ : ℝ := (1 + ‖x‖ ^ 2) * Real.exp (K_b * t)
  have hB₀_pos : 0 < B₀ := by positivity
  let δ : ℝ := (u x t - (K₀ + η * t)) / (2 * B₀)
  have hδ_pos : 0 < δ := div_pos hpos_gap (mul_pos two_pos hB₀_pos)
  have hbd := hZ_bd δ hδ_pos x t ht
  have hδB₀ : δ * B₀ = (u x t - (K₀ + η * t)) / 2 := by
    dsimp only [δ]; field_simp [hB₀_pos.ne']
  change u x t - (δ * B₀ + η * t) ≤ K₀ at hbd
  linarith

/-- **Damped parabolic maximum principle** (eliminates Gronwall in `SmallViscosityLinear`):
if `0 < c`, `0 ≤ M₀`, `0 ≤ C_f`, `u(·, 0) ≤ M₀`, and
`u_t + c u + b · Du - ε Δu ≤ C_f` on `ℝⁿ × (0, T]`, then `u x t ≤ max M₀ (C_f / c)`. -/
theorem viscousLin_damped_max_principle {n : ℕ} {T ε c M_b M₀ C_f : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (hc : 0 < c) (_hM₀ : 0 ≤ M₀) (_hC : 0 ≤ C_f)
    {b : Euc n → ℝ → Euc n} {u : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u)
    (hb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b x t‖ ≤ M_b)
    (hinit : ∀ x : Euc n, u x 0 ≤ M₀)
    (hpde : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T,
      timeDeriv T u x t + c * u x t + inner ℝ (b x t) (spatialGradVec u x t) -
        ε * Laplacian.laplacian (fun y ↦ u y t) x ≤ C_f) :
    ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ max M₀ (C_f / c) := by
  let K₀ : ℝ := max M₀ (C_f / c)
  have hinit' : ∀ x : Euc n, u x 0 ≤ K₀ := fun x ↦ (hinit x).trans (le_max_left _ _)
  have hres := viscousLin_barrier_sweep (M_b := M_b) (K₀ := K₀) (η := 0)
    hT hε hu hb hinit' le_rfl fun δ R xstar tstar hδ hR ht hx hmax hZ_gt ↦ by
      have hbar := viscousLin_barrier_interior_ineq hT hε hδ hR hu
        (fun y ↦ hb y tstar (Set.Ioc_subset_Icc_self ht)) ht hx hmax
      simp only [zero_mul, zero_add] at hZ_gt hbar
      have hϕ_pos : 0 < δ * ((1 + ‖xstar‖ ^ 2) *
          Real.exp ((M_b + 2 * (n : ℝ) * ε + 1) * tstar)) := by positivity
      have hu_gt : K₀ < u xstar tstar := by linarith
      have hCf_lt : C_f < c * u xstar tstar := by
        have hdiv : C_f / c < u xstar tstar := lt_of_le_of_lt (le_max_right M₀ (C_f / c)) hu_gt
        have := (div_lt_iff₀ hc).mp hdiv
        linarith
      have hle_cf := hpde xstar tstar ht
      linarith
  simpa only [zero_mul, add_zero] using hres

/-- **Linear parabolic maximum principle** (`c = 0`): if `u(·, 0) ≤ M₀` and
`u_t + b · Du - ε Δu ≤ C_f` on `ℝⁿ × (0, T]`, then `u x t ≤ M₀ + max C_f 0 * t`. -/
theorem viscousLin_max_principle_linear {n : ℕ} {T ε M_b M₀ C_f : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) {b : Euc n → ℝ → Euc n} {u : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u)
    (hb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b x t‖ ≤ M_b)
    (hinit : ∀ x : Euc n, u x 0 ≤ M₀)
    (hpde : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T,
      timeDeriv T u x t + inner ℝ (b x t) (spatialGradVec u x t) -
        ε * Laplacian.laplacian (fun y ↦ u y t) x ≤ C_f) :
    ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ M₀ + max C_f 0 * t := by
  intro x t ht
  have hbound_γ : ∀ γ : ℝ, 0 < γ → u x t ≤ M₀ + (max C_f 0 + γ) * t := by
    intro γ hγ
    refine viscousLin_barrier_sweep (M_b := M_b) (K₀ := M₀) (η := max C_f 0 + γ)
      hT hε hu hb hinit (by positivity) (fun δ R xstar tstar hδ hR ht' hx hmax _hZ_gt ↦ ?_) x t ht
    have hbar := viscousLin_barrier_interior_ineq hT hε hδ hR hu
      (fun y ↦ hb y tstar (Set.Ioc_subset_Icc_self ht')) ht' hx hmax
    have hϕ_pos : 0 < δ * ((1 + ‖xstar‖ ^ 2) *
        Real.exp ((M_b + 2 * (n : ℝ) * ε + 1) * tstar)) := by positivity
    have hle_cf := hpde xstar tstar ht'
    have hmax_ge : C_f ≤ max C_f 0 := le_max_left _ _
    linarith
  by_contra hnot
  have hpos : 0 < u x t - (M₀ + max C_f 0 * t) := by linarith
  by_cases ht0 : t = 0
  · subst ht0
    simp only [mul_zero, add_zero] at hnot
    exact hnot (hinit x)
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let γ : ℝ := (u x t - (M₀ + max C_f 0 * t)) / (2 * t)
    have hγ_pos : 0 < γ := div_pos hpos (mul_pos two_pos ht_pos)
    have hle := hbound_γ γ hγ_pos
    have hγt : γ * t = (u x t - (M₀ + max C_f 0 * t)) / 2 := by
      dsimp only [γ]; field_simp [ht_pos.ne']
    linarith

/-- **Uniqueness** for bounded classical solutions of `h_t + b · Dh - ε Δh = f`, `h(·, 0) = 0`. -/
theorem viscousLin_unique {n : ℕ} {T ε M_b : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    {b : Euc n → ℝ → Euc n} (hb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b x t‖ ≤ M_b)
    {f h₁ h₂ : Euc n → ℝ → ℝ}
    (hh₁ : SolvesViscousLin n T ε b f h₁) (hh₂ : SolvesViscousLin n T ε b f h₂) :
    ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, h₁ x t = h₂ x t := by
  have hsub_class : IsClassicalParabolicSol n T (fun x t ↦ h₁ x t - h₂ x t) :=
    hh₁.classical.sub hT hh₂.classical
  have hneg_class : IsClassicalParabolicSol n T (fun x t ↦ h₂ x t - h₁ x t) :=
    hh₂.classical.sub hT hh₁.classical
  have hpde_sub : ∀ (u v : Euc n → ℝ → ℝ),
      SolvesViscousLin n T ε b f u → SolvesViscousLin n T ε b f v →
      ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T,
      timeDeriv T (fun y s ↦ u y s - v y s) x t +
        inner ℝ (b x t) (spatialGradVec (fun y s ↦ u y s - v y s) x t) -
        ε * Laplacian.laplacian (fun y ↦ u y t - v y t) x ≤ 0 := by
    intro u v hu hv x t ht
    have ht_cc := Set.Ioc_subset_Icc_self ht
    have hu_cd := ((hasBoundedSpatialDerivs_iff _).mp hu.classical.spatial_bd).1 t ht_cc
    have hv_cd := ((hasBoundedSpatialDerivs_iff _).mp hv.classical.spatial_bd).1 t ht_cc
    have hu_d : DifferentiableAt ℝ (fun y ↦ u y t) x := hu_cd.differentiable (by norm_num) x
    have hv_d : DifferentiableAt ℝ (fun y ↦ v y t) x := hv_cd.differentiable (by norm_num) x
    have hsub_fn : (fun y ↦ u y t - v y t) = (fun y ↦ u y t) - fun y ↦ v y t := rfl
    rw [timeDeriv_sub hT hu.classical hv.classical x ht, spatialGradVec_sub_pt hu_d hv_d,
      inner_sub_right, hsub_fn, hu_cd.contDiffAt.laplacian_sub hv_cd.contDiffAt]
    have h1 := hu.eq_pde x t ht
    have h2 := hv.eq_pde x t ht
    change timeDeriv T u x t - timeDeriv T v x t +
        (inner ℝ (b x t) (spatialGradVec u x t) -
          inner ℝ (b x t) (spatialGradVec v x t)) -
        ε * (Laplacian.laplacian (fun y ↦ u y t) x -
          Laplacian.laplacian (fun y ↦ v y t) x) ≤ 0
    linarith
  have hle₁ := viscousLin_max_principle_linear (M₀ := 0) (C_f := 0) hT hε hsub_class hb
    (fun x ↦ by simp [hh₁.init_zero x, hh₂.init_zero x]) (hpde_sub h₁ h₂ hh₁ hh₂)
  have hle₂ := viscousLin_max_principle_linear (M₀ := 0) (C_f := 0) hT hε hneg_class hb
    (fun x ↦ by simp [hh₁.init_zero x, hh₂.init_zero x]) (hpde_sub h₂ h₁ hh₂ hh₁)
  intro x t ht
  have h1 := hle₁ x t ht
  have h2 := hle₂ x t ht
  simp only [max_self, zero_mul, add_zero] at h1 h2
  linarith

/-- **Comparison bound** for bounded classical solutions of `h_t + b · Dh - ε Δh = f`,
`h(·, 0) = 0`:
`|h(x, t)| ≤ |f|_0 * t ≤ T * |f|_0`. -/
theorem viscousLin_comparison {n : ℕ} {T ε M_b : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    {b : Euc n → ℝ → Euc n} (hb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b x t‖ ≤ M_b)
    {f h : Euc n → ℝ → ℝ} (hf : HasBoundedSpatialDerivs n T 0 f)
    (hh : SolvesViscousLin n T ε b f h) :
    ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, |h x t| ≤ spatialNorm n T 0 f * t := by
  let M_f := spatialNorm n T 0 f
  have hMf0 : 0 ≤ M_f := spatialNorm_nonneg _ _ _ _
  have hpos := viscousLin_max_principle_linear (M₀ := 0) (C_f := M_f) hT hε hh.classical hb
    (fun x ↦ by simp [hh.init_zero x]) fun x t ht ↦ by
      have hbd := norm_le_spatialNorm hf x (Set.Ioc_subset_Icc_self ht)
      rw [Real.norm_eq_abs] at hbd
      have hpde := hh.eq_pde x t ht
      linarith [(le_abs_self (f x t)).trans hbd]
  have hneg_class := hh.classical.const_smul hT (-1)
  have hneg := viscousLin_max_principle_linear (M₀ := 0) (C_f := M_f) hT hε hneg_class hb
    (fun x ↦ by simp [hh.init_zero x]) fun x t ht ↦ by
      have ht_cc := Set.Ioc_subset_Icc_self ht
      have hu_cd := ((hasBoundedSpatialDerivs_iff _).mp hh.classical.spatial_bd).1 t ht_cc
      have hu_d : DifferentiableAt ℝ (fun y ↦ h y t) x := hu_cd.differentiable (by norm_num) x
      have hgrad_neg : spatialGradVec (fun y s ↦ (-1) * h y s) x t = -spatialGradVec h x t := by
        ext i
        simp only [spatialGradVec_apply, PiLp.neg_apply, PaperLib.Analysis.PDE.partialDeriv_apply]
        have heq : (fun y ↦ (-1 : ℝ) * h y t) = (-1 : ℝ) • (fun y ↦ h y t) := rfl
        rw [heq, fderiv_const_smul hu_d (-1 : ℝ), smul_apply, smul_eq_mul]
        ring
      have hΔ_neg : Laplacian.laplacian (fun y ↦ (-1) * h y t) x =
          -(Laplacian.laplacian (fun y ↦ h y t) x) := by
        have heq : (fun y ↦ (-1 : ℝ) * h y t) = (-1 : ℝ) • (fun y ↦ h y t) := rfl
        rw [heq, InnerProductSpace.laplacian_smul _ hu_cd.contDiffAt, smul_eq_mul]
        ring
      rw [timeDeriv_const_mul hT (-1) hh.classical x ht, hgrad_neg, inner_neg_right, hΔ_neg]
      have hbd := norm_le_spatialNorm hf x ht_cc
      rw [Real.norm_eq_abs] at hbd
      have hneg_le : -(f x t) ≤ M_f := (neg_le_abs (f x t)).trans hbd
      have hpde := hh.eq_pde x t ht
      linarith
  intro x t ht
  have h1 := hpos x t ht
  have h2 := hneg x t ht
  rw [zero_add, max_eq_left hMf0] at h1 h2
  exact abs_le.mpr ⟨by linarith, h1⟩


end

end

end Papers.arxiv_2611_15678
