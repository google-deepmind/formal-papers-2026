/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Papers.HeineShephard.Four.CornerSupport
public import Papers.HeineShephard.Four.ProfileArea
public import Papers.HeineShephard.Three.Contacts

/-!
# Splitting the chains at slope zero

Differentiate the equality between lost support and the truncated
profile integral. The supporting abscissae of §3 recover all four
functions almost everywhere, including for segments and points.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

open Filter Arithmetic Sections
open scoped Topology

/-- Differentiate the support profile wherever it has a derivative.
The touching abscissa in §3 is a subgradient at every slope. -/
private theorem derivative_contact (K : K2) {k r d : ℝ}
    (hd : HasDerivAt (fun x => profile K (k * x)) d r) :
    d = k * cumulative K (lower K) (k * r) := by
  let p := cumulative K (lower K) (k * r)
  have hc := (lower_contact K (k * r)).1
  have hm : IsLocalMin (fun x => profile K (k * x) - k * x * p) r := by
    refine Eventually.of_forall fun x => ?_
    obtain ⟨y, hy, hv, _⟩ := profile_max K (k * r)
    obtain ⟨_, _, _, hx⟩ := profile_max K (k * x)
    change profile K (k * r) - k * r * p ≤ profile K (k * x) - k * x * p
    have hu : k * r * y - lower K y ≤ k * r * p - lower K p := hc.2 _ hy
    linarith only [hv, hu, hx p hc.1]
  simpa only [mul_one, sub_eq_zero] using
    hm.hasDerivAt_eq_zero (hd.sub (((hasDerivAt_id' r).const_mul k).mul_const p))

private def axisSupport (A : ConvexBody Plane) (x y : ℝ) :=
  SupportGeometry.support (A : Set Plane) (normal (x, y))

private theorem axisSupport_mul (A : ConvexBody Plane) {k : ℝ} (hk : k = 1 ∨ k = -1)
    (s : ℝ) :
    axisSupport A 0 (s * k) + s * axisSupport A 0 (-k) = max s 0 * width A := by
  have hs := support_normal_signed_smul A s (0, k)
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.neg_mk, neg_zero] at hs
  have hw : axisSupport A 0 k + axisSupport A 0 (-k) = width A := by
    rcases hk with rfl | rfl
    · exact support_axisX_sum A
    · rw [neg_neg, add_comm]
      exact support_axisX_sum A
  unfold axisSupport at *
  rw [hs, ← hw]
  rcases le_total 0 s with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

private theorem profile_ae (ha : Represents A a) (K : K2) {k l : ℝ}
    (hk : k = 1 ∨ k = -1) (hl : l = 1 ∨ l = -1)
    (hs : ∀ s, BodySupport.support K (direction s) = axisSupport A k (s * k))
    (hb : bottom K = -axisSupport A 0 (-k)) :
    ∀ᵐ r ∂volume.restrict (Set.Ioi 0), cornerProfile a (signIndex k) (signIndex (l * k)) r =
      max l 0 * width A - l * cumulative K (lower K) (l * r) := by
  let f := cornerProfile a (signIndex k) (signIndex (l * k))
  have he {t : ℝ} (ht : 0 < t) :
      profile K (l * t) = t * (max l 0 * width A) + axisSupport A k 0 - ∫ r in (0)..t, f r := by
    have he := supportLoss_profile ha (k, l * t * k)
    have h₁ : |k| = 1 := by rcases hk with rfl | rfl <;> simp
    have h₂ : |l| = 1 := by rcases hl with rfl | rfl <;> simp
    have h₃ : signIndex (l * t * k) = signIndex (l * k) := by
      rw [mul_comm l t, mul_assoc]
      simp only [signIndex, mul_nonneg_iff_of_pos_left ht]
    simp only [supportLoss, abs_mul, h₁, h₂, abs_of_pos ht, one_mul, mul_one, div_one, h₃] at he
    rw [profile, hs, hb, intervalIntegral.integral_of_le ht.le]
    have hmax : max (l * t) 0 = t * max l 0 := by
      rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_comm t]
    have hw := axisSupport_mul A hk (l * t)
    rw [hmax] at hw
    unfold f axisSupport at *
    linarith only [he, hw]
  have hi : Integrable f := cornerProfile_integrable _ _ _
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable)]
    with r hr h
  have hd := (((hasDerivAt_id' r).mul_const (max l 0 * width A)).add_const
    (axisSupport A k 0)).sub (h 0)
  have hd' := derivative_contact K (k := l) (hd.congr_of_eventuallyEq
    (eventually_gt_nhds (show 0 < r from hr) |>.mono fun _ ht => he ht))
  change f r = _
  linarith only [hd']

/-- The four cumulative lengths of §4.1. The coordinate order used by
`Sections` is (vertical, horizontal), hence the one swap. -/
theorem cornerProfile_cumulative (ha : Represents A a) :
    let K := swapBody A
    let p := cumulative K (lower K)
    let q := cumulative K (upper K)
    ∀ᵐ r ∂volume.restrict (Set.Ioi 0),
      cornerProfile a 0 1 r = p (-r) ∧ cornerProfile a 0 0 r = width A - p r ∧
      cornerProfile a 1 0 r = q (-r) ∧ cornerProfile a 1 1 r = width A - q r := by
  let K := swapBody A
  have hs (s : ℝ) : BodySupport.support K (direction s) = axisSupport A 1 (s * 1) := by
    change SupportGeometry.support (swapBody A : Set Plane) _ = _
    rw [swapBody, support_mapBody, axisSupport]
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    simp [direction_apply]
  have hb : bottom K = -axisSupport A 0 (-1) := by
    change -SupportGeometry.support (swapBody A : Set Plane) _ = _
    rw [swapBody, support_mapBody, axisSupport]
    congr 2
    apply ContinuousLinearMap.ext
    intro x
    simp [yAxis_apply]
  have hs' (s : ℝ) :
      BodySupport.support (turn K) (direction s) = axisSupport A (-1) (s * -1) := by
    change SupportGeometry.support (turn (swapBody A) : Set Plane) _ = _
    rw [turn, support_mapBody, swapBody, support_mapBody, axisSupport]
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    simp [direction_apply]
    ring
  have hb' : bottom (turn K) = -axisSupport A 0 (- -1) := by
    change -SupportGeometry.support (turn (swapBody A) : Set Plane) _ = _
    rw [turn, support_mapBody, swapBody, support_mapBody, axisSupport]
    congr 2
    apply ContinuousLinearMap.ext
    intro x
    simp [yAxis_apply]
  have hq : cumulative K (upper K) = cumulative (turn K) (lower (turn K)) := by
    funext s
    rw [cumulative_eq, cumulative_eq]
    exact congrArg (fun μ : Measure ℝ => μ.real (Set.Iic s)) (right_eq_left_turn K)
  dsimp only
  rw [hq]
  filter_upwards [profile_ae ha K (Or.inl rfl) (Or.inr rfl) hs hb,
    profile_ae ha K (Or.inl rfl) (Or.inl rfl) hs hb,
    profile_ae ha (turn K) (Or.inr rfl) (Or.inr rfl) hs' hb',
    profile_ae ha (turn K) (Or.inr rfl) (Or.inl rfl) hs' hb'] with r h₀ h₁ h₂ h₃
  norm_num [signIndex] at h₀ h₁ h₂ h₃
  exact ⟨h₀, h₁, h₂, h₃⟩

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
