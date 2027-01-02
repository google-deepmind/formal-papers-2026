/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkDysonAboveOne
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Stability of the limiting bulk trace equations at a fixed level above one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Set

/-- The two marginal traces obtained from the exterior scalar inverse at level `t`. -/
noncomputable def exteriorTracePair (g k x y t : ℝ) : ℝ × ℝ :=
  let w := exteriorScalarInverse g k (x,y) t
  (scalarXi g x w / t, scalarXi k y w / t)

/-- The residual in either undivided limiting Dyson equation for a proposed trace pair. -/
noncomputable def bulkLimitResidual (g k x y t : ℝ) (z : ℝ × ℝ) (a : Fin 2) : ℝ :=
  (if a = 0 then g else k) - t*(if a = 0 then x else y)*(if a = 0 then z.1 else z.2) -
    dysonTraceMatrix t z.1 z.2 a a * (if a = 0 then z.1 else z.2)

private theorem continuousOn_residual (g k x y R : ℝ) {t : ℝ} (ht : 1 < t) (a : Fin 2) :
    ContinuousOn (fun z ↦ bulkLimitResidual g k x y t z a) (Icc 0 R ×ˢ Icc 0 R) := by
  let K := Icc 0 R ×ˢ Icc 0 R
  have hd : ContinuousOn (fun z : ℝ × ℝ ↦ dysonDenom t z.1 z.2) K := by
    unfold dysonDenom
    fun_prop
  have hn (z : ℝ × ℝ) (hz : z ∈ K) : dysonDenom t z.1 z.2 ≠ 0 := by
    have hu : 0 ≤ z.1 := hz.1.1
    have hv : 0 ≤ z.2 := hz.2.1
    have ht' : 0 < t := zero_lt_one.trans ht
    have hs : 0 < t^2-1 := by nlinarith only [ht, sq_nonneg (t-1)]
    apply ne_of_gt
    unfold dysonDenom
    positivity
  have h₀ : ContinuousOn (fun z : ℝ × ℝ ↦ dysonTraceMatrix t z.1 z.2 0 0) K := by
    have h : ContinuousOn (fun z : ℝ × ℝ ↦ t+(t^2-1)*z.2) K := by fun_prop
    apply (h.div hd hn).congr
    intro z hz
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) (dysonTraceMatrix_entries (hn z hz))
  have h₁ : ContinuousOn (fun z : ℝ × ℝ ↦ dysonTraceMatrix t z.1 z.2 1 1) K := by
    have h : ContinuousOn (fun z : ℝ × ℝ ↦ t+(t^2-1)*z.1) K := by fun_prop
    apply (h.div hd hn).congr
    intro z hz
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) (dysonTraceMatrix_entries (hn z hz))
  fin_cases a
  · change ContinuousOn (fun z : ℝ × ℝ ↦ g-t*x*z.1-dysonTraceMatrix t z.1 z.2 0 0*z.1) K
    fun_prop
  · change ContinuousOn (fun z : ℝ × ℝ ↦ k-t*y*z.2-dysonTraceMatrix t z.1 z.2 1 1*z.2) K
    fun_prop

/-- On a bounded square of nonnegative traces, small residuals in both equations
force the pair to be close to the exterior solution at the given level. -/
theorem bulkLimitResidual_compact_stability {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 1 < t)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℝ × ℝ, 0 ≤ z.1 → z.1 ≤ R → 0 ≤ z.2 → z.2 ≤ R →
      (∀ a : Fin 2, |bulkLimitResidual g k x y t z a| < δ) →
      dist z (exteriorTracePair g k x y t) < ε := by
  let f := bulkLimitResidual g k x y t
  let z₀ := exteriorTracePair g k x y t
  let K := Icc 0 R ×ˢ Icc 0 R
  let S := K ∩ {z | ε ≤ dist z z₀}
  let err := fun z ↦ max |f z 0| |f z 1|
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const
      (continuous_id.dist continuous_const))
  have hc : ContinuousOn err S :=
    (((continuousOn_residual g k x y R ht 0).abs.sup
      (continuousOn_residual g k x y R ht 1).abs)).mono inter_subset_left
  have hpos (z : ℝ × ℝ) (hz : z ∈ S) : 0 < err z := by
    by_contra! h
    have h₀ := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h) (abs_nonneg (f z 0)))
    have h₁ := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h) (abs_nonneg (f z 1)))
    change g - t*x*z.1 - dysonTraceMatrix t z.1 z.2 0 0*z.1 = 0 at h₀
    change k - t*y*z.2 - dysonTraceMatrix t z.1 z.2 1 1*z.2 = 0 at h₁
    have hroot := (bulkDyson_above_one_iff (p := (x,y)) hg hk hx hy ht).mp
      ⟨hz.1.1.1, hz.1.2.1, by linarith only [h₀], by linarith only [h₁]⟩
    have heq : z = z₀ := Prod.ext hroot.1 hroot.2
    have hfar : ε ≤ dist z z₀ := hz.2
    rw [heq, dist_self] at hfar
    exact hε.not_ge hfar
  obtain ⟨δ, hδ, hgap⟩ := hS.exists_forall_le' hc hpos
  refine ⟨δ, hδ, ?_⟩
  intro z hu hu' hv hv' hsmall
  by_contra! hfar
  have h := hgap z ⟨⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩,hfar⟩
  exact (max_lt (hsmall 0) (hsmall 1)).not_ge h

end Papers.arxiv_2612_50207.SphericalDesign
