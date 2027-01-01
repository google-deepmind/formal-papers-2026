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
# Cumulative corner area and envelope estimates

Integrating one step counts the vertical component of that edge, unless
it is vertical. The first and second moments recover the two formulas
just after (4.3), without assumptions on the axial edges.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

/-- The two elementary envelope bounds of (4.6), for any widths. -/
theorem cornerProfile_le (ha : Represents A a) (σ τ : Fin 2) {r : ℝ} (hr : 0 < r) :
    cornerProfile a σ τ r ≤ min (width A) (height A / r) := by
  let part (σ : Fin 2) (x : ℝ) := if signIndex x = σ then |x| else 0
  have he (x : ℝ) : part 0 x = max x 0 ∧ part 1 x = max (-x) 0 := by
    rcases le_or_gt 0 x with hx | hx
    · simp [part, signIndex, hx, abs_of_nonneg hx]
    · simp [part, signIndex, hx.not_ge, abs_of_neg hx, max_eq_right hx.le, neg_nonneg.mpr hx.le]
  have hw : (∑ i, part σ (a i).1) = width A := by
    rcases show σ = 0 ∨ σ = 1 by omega with rfl | rfl
    · simpa only [(he _).1] using ha.signed_variation.1
    · simpa only [(he _).2] using ha.signed_variation.2.2.1
  have hh : (∑ i, part τ (a i).2) = height A := by
    rcases show τ = 0 ∨ τ = 1 by omega with rfl | rfl
    · simpa only [(he _).1] using ha.signed_variation.2.1
    · simpa only [(he _).2] using ha.signed_variation.2.2.2
  rw [← hw, ← hh, le_min_iff, le_div_iff₀ hr, mul_comm, cornerProfile, mul_sum]
  constructor <;> refine sum_le_sum fun i _ => ?_
  · unfold profileAtom edgeProfile part
    split_ifs <;> first | exact le_rfl | exact abs_nonneg _ | tauto
  · unfold profileAtom edgeProfile part
    split_ifs <;> first | tauto | simp

private theorem edgeProfile_integral (e : Plane) :
    Integrable (edgeProfile e) ∧ (∫ r, edgeProfile e r) = if e.1 = 0 then 0 else |e.2| := by
  rw [edgeProfile_indicator]
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  rw [integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul]
  split
  · next h => simp [h]
  · next h => exact div_mul_cancel₀ _ (abs_ne_zero.mpr h)

private theorem atom_integral (e : Plane) (σ τ : Fin 2) :
    Integrable (fun r => profileAtom e σ τ r) ∧
      (∫ r, profileAtom e σ τ r) =
      if signIndex e.1 = σ ∧ signIndex e.2 = τ then
        if e.1 = 0 then 0 else |e.2| else 0 := by
  by_cases h : signIndex e.1 = σ ∧ signIndex e.2 = τ
  · simpa only [profileAtom, ite_eq_left h] using edgeProfile_integral e
  · simp [profileAtom, h]

theorem cornerProfile_integrable (a : ι → Plane) (σ τ : Fin 2) :
    Integrable (cornerProfile a σ τ) := by
  exact integrable_finsetSum _ fun i _ => (atom_integral (a i) σ τ).1

/-- Total length of the vertical edges, with both orientations counted. -/
def verticalLength (a : ι → Plane) : ℝ :=
  ∑ i, if (a i).1 = 0 then |(a i).2| else 0

/-- The first moment identity just below (4.3). -/
theorem profile_total (ha : Represents A a) :
    (∑ σ, ∑ τ, ∫ r in Set.Ioi 0, cornerProfile a σ τ r) = 2 * height A - verticalLength a := by
  have he (σ τ : Fin 2) :
      (∫ r in Set.Ioi 0, cornerProfile a σ τ r) =
        ∑ i, ∫ r, profileAtom (a i) σ τ r := by
    have hf : (Set.Ioi 0).indicator (cornerProfile a σ τ) = cornerProfile a σ τ := by
      funext r
      by_cases hr : 0 < r
      · exact Set.indicator_of_mem hr _
      · simp [Set.indicator, hr, profile_nonpos_arg _ _ _ (le_of_not_gt hr)]
    rw [← integral_indicator measurableSet_Ioi, hf]
    exact integral_finsetSum _ fun i _ => (atom_integral (a i) σ τ).1
  simp only [he, sum_comm (s := (univ : Finset (Fin 2))) (t := (univ : Finset ι))]
  rw [← ha.total_variation.2, verticalLength, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [(atom_integral _ _ _).2, ite_and]
  by_cases h : (a i).1 = 0 <;> simp [h]

theorem area_profiles (ha : Represents A a) :
    2 * volume.real (A : Set Plane) = width A * verticalLength a +
      ∑ σ, ∑ τ, ∫ r in Set.Ioi 0,
        cornerProfile a σ τ r * (width A - cornerProfile a σ τ r) := by
  have he (σ τ : Fin 2) :
      (∫ r in Set.Ioi 0, cornerProfile a σ τ r * (width A - cornerProfile a σ τ r)) =
      (∫ r in Set.Ioi 0, cornerProfile a σ τ r) * width A -
      ∫ r in Set.Ioi 0, cornerProfile a σ τ r ^ 2 := by
    simp_rw [mul_sub, sq]
    rw [integral_sub ((cornerProfile_integrable a σ τ).mul_const _).integrableOn
        (cornerProfile_product a a σ τ).1.integrableOn, integral_mul_const]
  simp only [he, sum_sub_distrib, ← sum_mul, profile_total ha, ← deficit_profiles ha, deficit]
  ring

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
