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

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.HeineShephard.Four.Contraction
public import Papers.HeineShephard.Four.SmallMoment

/-!
# The edge moment and its logarithmic bound

Integration against `1 / √r` converts each profile step to twice the
geometric mean of its coordinate lengths. Thus the sum L of §4.1 is
the mass of the four logarithmic slope measures together.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

private theorem edgeProfile_moment (e : Plane) :
    Integrable (fun r => edgeProfile e r / Real.sqrt r) ∧
      (∫ r, edgeProfile e r / Real.sqrt r) = 2 * Real.sqrt |e.1 * e.2| := by
  by_cases hx : e.1 = 0
  · simp [hx, edgeProfile]
  let R := |e.2| / |e.1|
  have hr : 0 ≤ R := div_nonneg (abs_nonneg _) (abs_nonneg _)
  have he : (fun r => edgeProfile e r / Real.sqrt r) =
      (Set.Ioc 0 R).indicator (fun r => |e.1| * r ^ (-(1 / 2) : ℝ)) := by
    funext r
    rw [edgeProfile_indicator]
    by_cases h : r ∈ Set.Ioc 0 R
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Real.rpow_neg h.1.le,
        Real.sqrt_eq_rpow, div_eq_mul_inv]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_div]
  rw [he]
  have hp : (-1 : ℝ) < -(1 / 2) := by norm_num
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioc).mpr
    have h := intervalIntegral.intervalIntegrable_rpow' hp (a := 0) (b := R)
    rw [intervalIntegrable_iff, Set.uIoc_of_le hr] at h
    exact h.const_mul _
  rw [integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le hr, integral_rpow (Or.inl hp),
    show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow,
    abs_mul, Real.sqrt_mul (abs_nonneg _)]
  unfold R
  rw [Real.sqrt_div (abs_nonneg _)]
  have hs := Real.sqrt_pos.mpr (abs_pos.mpr hx)
  field_simp
  rw [Real.sq_sqrt (abs_nonneg _), mul_comm]

private theorem profileAtom_moment (e : Plane) (σ τ : Fin 2) :
    Integrable (fun r => profileAtom e σ τ r / Real.sqrt r) ∧
      (∫ r, profileAtom e σ τ r / Real.sqrt r) =
        2 * (cornerAtom e σ τ).real Set.univ := by
  have he : (slopeAtom e).real Set.univ = Real.sqrt |e.1 * e.2| := by
    have h := integral_slopeAtom e (fun _ => 1)
    rw [integral_const, smul_eq_mul, mul_one, mul_one] at h
    rw [h, abs_mul]
    rfl
  by_cases h : signIndex e.1 = σ ∧ signIndex e.2 = τ
  · simpa only [profileAtom, cornerAtom, ite_eq_left h, he] using edgeProfile_moment e
  · simp [profileAtom, cornerAtom, h]

theorem cornerProfile_moment (b : κ → Plane) (σ τ : Fin 2) :
    Integrable (fun r => cornerProfile b σ τ r / Real.sqrt r) ∧
      (∫ r in Set.Ioi 0, cornerProfile b σ τ r / Real.sqrt r) =
        2 * (cornerMatrix b σ τ).real Set.univ := by
  have hi (j : κ) := (profileAtom_moment (b j) σ τ).1
  constructor
  · simp only [cornerProfile, sum_div]
    exact integrable_finsetSum _ fun j _ => hi j
  have hf : (Set.Ioi 0).indicator (fun r => cornerProfile b σ τ r / Real.sqrt r) =
      fun r => cornerProfile b σ τ r / Real.sqrt r := by
    funext r
    by_cases hr : 0 < r
    · exact Set.indicator_of_mem hr _
    · simp [Set.indicator, hr, profile_nonpos_arg _ _ _ (le_of_not_gt hr)]
  have h := integral_finsetSum_measure (s := univ)
    (fun j _ => integrable_cornerAtom (b j) σ τ (fun _ => 1))
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [← integral_indicator measurableSet_Ioi, hf]
  simp only [cornerProfile, sum_div, integral_finsetSum _ (fun j _ => hi j),
    (profileAtom_moment _ _ _).2, cornerMatrix, h, mul_sum]

theorem edgeMoment_mass (b : κ → Plane) :
    edgeMoment b = ∑ σ, ∑ τ, (cornerMatrix b σ τ).real Set.univ := by
  have h (σ : Fin 2) := integral_cornerMatrix_row b σ (fun _ => 1)
  simp_rw [integral_slopeAtom, integral_const, smul_eq_mul, mul_one] at h
  simp_rw [h]
  rw [sum_comm]
  simp [edgeMoment, atomWeight, abs_mul]

/-- Formula (4.6), including the numerical factor 1/2. -/
theorem edgeMoment_integral (b : κ → Plane) :
    edgeMoment b = 1 / 2 * ∑ σ, ∑ τ, ∫ r in Set.Ioi 0,
      cornerProfile b σ τ r / Real.sqrt r := by
  simp only [edgeMoment_mass, (cornerProfile_moment _ _ _).2, ← mul_sum]
  ring

/-- The logarithmic estimate of (4.6) with a uniform explicit constant,
using the signed mass bound on the four logarithmic slope measures. -/
theorem edgeMoment_log (hb : Represents B b) (hw : width B = 1) (hh : height B = 1)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 64) (hexp : ε ≤ Real.exp (-1))
    (hδ : deficit B ≤ ε) :
    edgeMoment b ^ 2 ≤ 34816 * ε * Real.log (1 / ε) := by
  let ρ := cornerMatrix b
  have hρ := hb.admissible hw hh
  have hsecond : slopeSecondMoment ρ ≤ 2 * ε := by
    rw [show ρ = _ from rfl, hb.second_moment]
    exact mul_le_mul_of_nonneg_left hδ (by norm_num)
  have hentry (i j : Fin 2) : ‖cornerMean (ρ i j)‖ ^ 2 ≤ 2 * ε := by
    apply le_trans _ hsecond
    rw [slopeSecondMoment_eq_entry_energies]
    exact (single_le_sum (f := fun k => ‖cornerMean (ρ i k)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans
        (single_le_sum (f := fun k => ∑ l, ‖cornerMean (ρ k l)‖ ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
          (mem_univ i))
  have hm (i j : Fin 2) : ((ρ i j).real Set.univ) ^ 2 ≤ 2176 * ε * Real.log (1 / ε) :=
    entry_mass_bound _ (admissible_entry_negative_moment hρ i j)
      (admissible_entry_positive_moment hρ i j) hε hsmall hexp (hentry i j)
  let f (z : Fin 2 × Fin 2) := (ρ z.1 z.2).real Set.univ
  have hi := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 2 × Fin 2 => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hi
  have he : (∑ z, f z) = edgeMoment b := by
    rw [Fintype.sum_prod_type, edgeMoment_mass]
  rw [he] at hi
  refine hi.trans ?_
  have hu := sum_le_sum (s := univ) (f := fun z => f z ^ 2)
    (g := fun _ => 2176 * ε * Real.log (1 / ε)) (fun z _ => hm z.1 z.2)
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_eq ?_
  norm_num
  ring

/-- The completed square on p. 17. The two hypotheses on the mixed
coefficient and the area are the normalized equalities there. -/
theorem moment_gain (ha : Represents A a) (hb : Represents B b) (hc : Represents C c)
    {R u T : ℝ} (hR : 1 < R) (hd : cornerLoss A B C = (R + 1) * (1 - T))
    (hx : deficit A = R - u * T) :
    (u - R) * T = R / (R + 1) * cornerLoss A B C - deficit A ∧
    (u - R) * T ≤ edgeMoment b ^ 2 * deficit C := by
  have hr : 0 < R + 1 := by linarith
  have hl : 0 ≤ cornerLoss A B C := by
    rw [cornerLoss_eq ha hb hc]
    exact cornerPairing_nonnegative _ _
  have ht := nonneg_of_mul_nonneg_right (hl.trans_eq hd) hr
  constructor
  · rw [hd, hx]
    field_simp
    ring
  have he : (u - R) * T ≤ cornerLoss A B C - deficit A := by linarith only [hx, hd, ht]
  refine he.trans (sub_le_iff_le_add.mpr ?_)
  have hp := deficit_nonneg ha
  have hq := deficit_nonneg hc
  have h := (corner_contraction ha hb hc).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hs := pow_le_pow_left₀ hl h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hp hq)] at hs
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hs, sq_nonneg (edgeMoment b ^ 2 * deficit C - deficit A)]

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
