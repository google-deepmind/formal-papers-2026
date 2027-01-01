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

public import Papers.HeineShephard.Four.CornerProfiles

/-!
# Corner pairing in the coordinate planes

Fixing a nonaxial edge of the polygon in the yz-plane selects one sign
in each of the other two polygons. The corresponding change in slope
gives the dilation in (4.4).
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

private theorem scaled_edgeProfile (u v : Plane) (hu : u.1 ≠ 0) (r : ℝ) :
    edgeProfile (-|v.1| * u.2, |u.1| * v.2) r =
      |u.2| * edgeProfile v (|u.2 / u.1| * r) := by
  by_cases hv : u.2 = 0
  · simp [hv, edgeProfile]
  have hx := abs_pos.mpr hu
  have hp := abs_pos.mpr (div_ne_zero hv hu)
  have he : |u.2 / u.1| * r * |v.1| ≤ |v.2| ↔ r * (|v.1| * |u.2|) ≤ |u.1| * |v.2| := by
    rw [abs_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hx]
    ring_nf
  simp only [edgeProfile, abs_mul, abs_neg, abs_abs, mul_pos_iff_of_pos_left hp, he]
  split <;> ring

private theorem profileAtom_interaction (u v : Plane) (σ τ : Fin 2) (r : ℝ) :
    profileAtom (interactionEdge u v) σ τ r =
      if signIndex (-u.2) = σ then
        |u.2| * profileAtom v (signIndex u.1) τ (|u.2 / u.1| * r) else 0 := by
  have hz : profileAtom 0 σ τ r = 0 := by simp [profileAtom, edgeProfile]
  by_cases hu : u.1 = 0
  · rw [interactionEdge, ite_eq_right (by simp [hu]), hz]
    simp [profileAtom, hu, edgeProfile]
  by_cases hv : v.1 = 0
  · rw [interactionEdge, ite_eq_right (by simp [hv]), hz]
    simp [profileAtom, hv, edgeProfile]
  have hsgn : signIndex v.1 = signIndex u.1 ↔ 0 < u.1 * v.1 := by
    rw [signIndex_eq_iff hv hu, mul_comm]
  by_cases hm : 0 < u.1 * v.1
  · rw [interactionEdge, ite_eq_left hm, profileAtom, profileAtom]
    have hn : signIndex (-|v.1| * u.2) = signIndex (-u.2) := by
      rw [neg_mul, ← mul_neg, signIndex_pos_mul (abs_pos.mpr hv)]
    simp only [hn, signIndex_pos_mul (abs_pos.mpr hu), hsgn.mpr hm, true_and,
      scaled_edgeProfile u v hu]
    split_ifs <;> simp_all only [mul_zero] <;> tauto
  · rw [interactionEdge, ite_eq_right hm, hz]
    simp [profileAtom, mt hsgn.mp hm]

theorem interaction_profile (u : Plane) (c : μ → Plane) (σ τ : Fin 2) (r : ℝ) :
    cornerProfile (fun k => interactionEdge u (c k)) σ τ r =
      if signIndex (-u.2) = σ then
        |u.2| * cornerProfile c (signIndex u.1) τ (|u.2 / u.1| * r) else 0 := by
  simp only [cornerProfile, profileAtom_interaction, mul_sum]
  split <;> simp_all

/-- Contribution of one edge of B. Matching edges have the same sign of
the first coordinate. Axial edges of B contribute zero. -/
def edgeContribution (a : ι → Plane) (u : Plane) (c : μ → Plane) : ℝ :=
  cornerPairing a (fun k => interactionEdge u (c k))

theorem cornerLoss_sum (ha : Represents A a) (hb : Represents B b) (hc : Represents C c) :
    cornerLoss A B C = ∑ j, edgeContribution a (b j) c := by
  rw [cornerLoss_eq ha hb hc]
  simp only [edgeContribution, cornerPairing, productEdges, Fintype.sum_prod_type]
  exact sum_comm

theorem edgeContribution_pairing (a : ι → Plane) (u : Plane) (c : μ → Plane) :
    edgeContribution a u c = ∑ τ, |u.2| * ∫ r in Set.Ioi 0,
      cornerProfile a (signIndex (-u.2)) τ r *
        cornerProfile c (signIndex u.1) τ (|u.2 / u.1| * r) := by
  rw [edgeContribution, pairing_profiles, sum_eq_single (signIndex (-u.2))]
  · refine sum_congr rfl fun τ _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [interaction_profile, ite_eq_left rfl, mul_left_comm]
  · intro σ _ hσ
    simp [interaction_profile, Ne.symm hσ]
  · simp

/-- Lemma 4.2, formula (4.4), including degenerate polygons. At a vertical
edge `u.2 / u.1` is zero in Lean and the second profile vanishes at zero. -/
theorem corner_pairing (ha : Represents A a) (hb : Represents B b) (hc : Represents C c) :
    cornerLoss A B C = ∑ j, ∑ τ, |(b j).2| * ∫ r in Set.Ioi 0,
      cornerProfile a (signIndex (-(b j).2)) τ r *
        cornerProfile c (signIndex (b j).1) τ (|(b j).2 / (b j).1| * r) := by
  rw [cornerLoss_sum ha hb hc]
  exact sum_congr rfl fun _ _ => edgeContribution_pairing _ _ _

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
