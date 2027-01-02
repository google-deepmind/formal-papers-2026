/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! # Derivatives from supporting affine functions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

variable {f u v : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {U : Set (ℝ × ℝ)}

/-- If a function has an affine support at every point of a neighborhood and the
two chosen slopes are continuous at the base point, they give its derivative there. -/
theorem hasFDerivAt_of_supporting_slopes (hU : U ∈ 𝓝 z)
    (hs : ∀ p ∈ U, ∀ q ∈ U, f p + u p * (q.1 - p.1) + v p * (q.2 - p.2) ≤ f q)
    (hu : ContinuousAt u z) (hv : ContinuousAt v z) :
    HasFDerivAt f
      (u z • ContinuousLinearMap.fst ℝ ℝ ℝ + v z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hz := mem_of_mem_nhds hU
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hU, Metric.tendsto_nhds.mp hu.tendsto (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp hv.tendsto (ε/2) (half_pos hε)] with p hp hu' hv'
  rw [Real.dist_eq] at hu' hv'
  let dx := p.1 - z.1
  let dy := p.2 - z.2
  change |f p - f z - (u z * dx + v z * dy)| ≤ ε * ‖p - z‖
  have lo := hs z hz p hp
  have hi := hs p hp z hz
  change f z + u z * dx + v z * dy ≤ f p at lo
  rw [abs_of_nonneg (by linarith only [lo] : 0 ≤ f p - f z - (u z * dx + v z * dy))]
  have ub : f p - f z - (u z * dx + v z * dy) ≤
      (u p - u z) * dx + (v p - v z) * dy := by
    dsimp only [dx, dy]
    linarith only [hi]
  have bound (a b : ℝ) (ha : |a| < ε/2) (hb : |b| ≤ ‖p - z‖) :
      a * b ≤ (ε/2) * ‖p - z‖ := by
    calc
      a * b ≤ |a * b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ _ := mul_le_mul ha.le hb (abs_nonneg _) (half_pos hε).le
  have bx := bound _ dx hu' (norm_fst_le (p - z))
  have by' := bound _ dy hv' (norm_snd_le (p - z))
  linarith only [ub, bx, by']

/-- Restriction to the coordinate lines identifies both ordinary penalty derivatives. -/
theorem hasDerivAt_partials_of_supporting_slopes (hU : U ∈ 𝓝 z)
    (hs : ∀ p ∈ U, ∀ q ∈ U, f p + u p * (q.1 - p.1) + v p * (q.2 - p.2) ≤ f q)
    (hu : ContinuousAt u z) (hv : ContinuousAt v z) :
    HasDerivAt (fun x ↦ f (x, z.2)) (u z) z.1 ∧
      HasDerivAt (fun y ↦ f (z.1, y)) (v z) z.2 := by
  have h := hasFDerivAt_of_supporting_slopes hU hs hu hv
  have h₁ : HasDerivAt (fun x : ℝ ↦ (x, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
  have h₂ : HasDerivAt (fun y : ℝ ↦ (z.1, y)) (0, 1) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id z.2)
  exact ⟨by simpa [Function.comp_def] using h.comp_hasDerivAt z.1 h₁,
    by simpa [Function.comp_def] using h.comp_hasDerivAt z.2 h₂⟩

/-- At a differentiability point, every affine support touching the function has
the same slope, since the difference has a local minimum there. -/
theorem eq_of_hasFDerivAt_of_affine_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {p : E} {D A : E →L[ℝ] ℝ} (hF : HasFDerivAt F D p)
    (hs : ∀ᶠ q in 𝓝 p, F p + A (q - p) ≤ F q) : D = A := by
  have hmin : IsLocalMin (fun q ↦ F q - A q) p := by
    filter_upwards [hs] with q hq
    rw [map_sub] at hq
    change F p - A p ≤ F q - A q
    linarith only [hq]
  exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero (hF.sub A.hasFDerivAt))

end Papers.arxiv_2612_50207
