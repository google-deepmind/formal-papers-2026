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

public import Papers.HeineShephard.Four.Pairing

/-!
# First variation and loss of support

The horizontal and vertical supports contributed by all matching pairs
sum to the rectangular coefficient. The support at a single corner is
computed from the profile truncated at the slope of the test direction.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

private theorem matched_support (A : ConvexBody Plane) (hb : Represents B b)
    {x : ℝ} (hx : x ≠ 0) (v : Plane) :
    (∑ j, SupportGeometry.support (A : Set Plane) (normal
      (if 0 < (b j).1 * x then |(b j).1| • v else 0))) =
      width B * SupportGeometry.support (A : Set Plane) (normal v) := by
  let f (z : ℝ) := if 0 < z * x then |z| else 0
  have he : ∑ j, f (b j).1 = width B := by
    rcases lt_or_gt_of_ne hx with h | h
    · refine Eq.trans ?_ hb.signed_variation.2.2.1
      refine sum_congr rfl fun j _ => ?_
      rcases lt_or_ge (b j).1 0 with hz | hz
      · simp [f, mul_pos_of_neg_of_neg hz h, abs_of_neg hz, max_eq_left (neg_nonneg.mpr hz.le)]
      · simp [f, not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hz h.le), max_eq_right
          (neg_nonpos.mpr hz)]
    · refine Eq.trans ?_ hb.signed_variation.1
      refine sum_congr rfl fun j _ => ?_
      rcases lt_or_ge 0 (b j).1 with hz | hz
      · simp [f, mul_pos hz h, abs_of_pos hz, max_eq_left hz.le]
      · simp [f, not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hz h.le), max_eq_right hz]
  rw [← he, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  split
  · rw [normal_smul, support_smul_functional _ _ (abs_nonneg _)]
  · rw [show (0 : Plane) = (0, 0) from rfl, normal_pair_zero, support_zero, zero_mul]

private theorem horizontal_support (A : ConvexBody Plane) (hb : Represents B b)
    (hc : Represents C c) (hn : ∀ k, (c k).1 ≠ 0) :
    (∑ j, ∑ k, SupportGeometry.support (A : Set Plane)
      (normal (0, (interactionEdge (b j) (c k)).2))) = width A * (width B * height C) := by
  rw [sum_comm]
  have he (k) : (∑ j, SupportGeometry.support (A : Set Plane)
      (normal (0, (interactionEdge (b j) (c k)).2))) =
      width B * SupportGeometry.support (A : Set Plane)
        (normal ((c k).2 • ((0, 1) : Plane))) := by
    rw [← matched_support A hb (hn k)]
    refine sum_congr rfl fun j _ => ?_
    unfold interactionEdge
    split <;> simp
  simp_rw [he]
  rw [← mul_sum, support_sum_balanced A _ _ _ hc.signed_variation.2.1
    hc.signed_variation.2.2.2, show -((0, 1) : Plane) = (0, -1) by ext <;> simp,
    support_axisX_sum]
  ring

private theorem vertical_support (A : ConvexBody Plane) (hb : Represents B b)
    (hc : Represents C c) (hn : ∀ j, (b j).1 ≠ 0) :
    (∑ j, ∑ k, SupportGeometry.support (A : Set Plane)
      (normal ((interactionEdge (b j) (c k)).1, 0))) = height A * (height B * width C) := by
  have he (j) : (∑ k, SupportGeometry.support (A : Set Plane)
      (normal ((interactionEdge (b j) (c k)).1, 0))) =
      width C * SupportGeometry.support (A : Set Plane)
        (normal (-(b j).2 • ((1, 0) : Plane))) := by
    rw [← matched_support A hc (hn j)]
    refine sum_congr rfl fun k _ => ?_
    unfold interactionEdge
    rw [mul_comm (b j).1 (c k).1]
    split <;> simp
  simp_rw [he]
  have hp := hb.signed_variation.2.2.2
  have hn' : ∑ j, max (- -(b j).2) 0 = height B := by
    simpa only [neg_neg] using hb.signed_variation.2.1
  rw [← mul_sum, support_sum_balanced A (fun j => -(b j).2) _ _ hp hn',
    show -((1, 0) : Plane) = (-1, 0) by ext <;> simp, support_axisY_sum]
  ring

/-- The sum over matching parallelograms on p. 15. The normal of the
interaction edge is `(|u|t, |s|v)` when us is positive. Other terms vanish. -/
theorem matching_parallelograms (A : ConvexBody Plane) (hb : Represents B b)
    (hc : Represents C c) (hb' : ∀ j, (b j).1 ≠ 0) (hc' : ∀ k, (c k).1 ≠ 0) :
    6 * triple A B C =
      ∑ j, ∑ k, SupportGeometry.support (A : Set Plane)
        (normal (interactionEdge (b j) (c k))) := by
  have h := cornerLoss_support A hb hc
  simp only [cornerLoss, supportLoss, sum_sub_distrib, sum_add_distrib] at h
  rw [horizontal_support A hb hc hc', vertical_support A hb hc hb'] at h
  exact sub_right_inj.mp h

/-- The loss of support at each corner is a truncated profile integral.
The upper-right corner of p. 15 is `e = (-q,p)` with p,q both positive. -/
theorem supportLoss_profile (ha : Represents A a) (e : Plane) :
    supportLoss A e = |e.1| * ∫ r in Set.Ioc 0 (|e.2| / |e.1|),
      cornerProfile a (signIndex e.1) (signIndex e.2) r := by
  have h : supportLoss A e = cornerPairing a (fun _ : Unit => e) := by
    simp [supportLoss_eq ha, cornerPairing]
  rw [h, pairing_profiles, sum_eq_single (signIndex e.1)]
  · rw [sum_eq_single (signIndex e.2)]
    · let f := cornerProfile a (signIndex e.1) (signIndex e.2)
      let s := Set.Ioc 0 (|e.2| / |e.1|)
      have hf : (Set.Ioi 0).indicator
          (fun r => f r * cornerProfile (fun _ : Unit => e) (signIndex e.1) (signIndex e.2) r) =
          s.indicator (fun r => |e.1| * f r) := by
        funext r
        simp only [cornerProfile, profileAtom, Fintype.sum_unique, and_self, ite_true,
          edgeProfile_indicator, Set.indicator, Set.mem_Ioi, s, Set.mem_Ioc]
        split_ifs <;> grind
      rw [← integral_indicator measurableSet_Ioi, hf, integral_indicator measurableSet_Ioc,
        integral_const_mul]
    · intro τ _ ht
      simp [cornerProfile, profileAtom, Ne.symm ht]
    · simp
  · intro σ _ hs
    simp [cornerProfile, profileAtom, Ne.symm hs]
  · simp

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
