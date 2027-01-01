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

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.HeineShephard.Four.Pairing

/-!
# The two contractions of Lemma 4.2

In the first estimate, pair the profile norms for each edge separately.
In the second, pair them over all edges, assigning the vertical length to
the first norm and the horizontal length to the second.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

open scoped InnerProductSpace RealInnerProductSpace

/-- The sum L in Lemma 4.2, zero on axial edges. -/
def edgeMoment (b : κ → Plane) := ∑ j, Real.sqrt |(b j).1 * (b j).2|

theorem edgeMoment_nonneg (b : κ → Plane) : 0 ≤ edgeMoment b :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- L² norm of one corner profile, expressed through its log-slope measure. -/
def profileNorm (a : ι → Plane) (σ τ : Fin 2) := ‖cornerMean (cornerMatrix a σ τ)‖

theorem profileNorm_nonneg (a : ι → Plane) (σ τ : Fin 2) :
    0 ≤ profileNorm a σ τ := norm_nonneg _

theorem profileNorm_sq (a : ι → Plane) (σ τ : Fin 2) :
    profileNorm a σ τ ^ 2 = ∫ r in Set.Ioi 0, cornerProfile a σ τ r ^ 2 := by
  simp only [profileNorm, ← real_inner_self_eq_norm_sq, sq (cornerProfile _ _ _ _),
    (cornerProfile_product _ _ _ _).2]

theorem profileNorm_scale (u : Plane) (c : μ → Plane) (τ : Fin 2) :
    profileNorm (fun k => interactionEdge u (c k)) (signIndex (-u.2)) τ =
      Real.sqrt |u.1 * u.2| * profileNorm c (signIndex u.1) τ := by
  apply (sq_eq_sq₀ (profileNorm_nonneg _ _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (profileNorm_nonneg _ _ _))).mp
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), profileNorm_sq, profileNorm_sq]
  simp only [interaction_profile, ite_true, mul_pow, integral_const_mul]
  by_cases hv : u.2 = 0
  · simp [hv]
  by_cases hu : u.1 = 0
  · simp [hu, profile_nonpos_arg _ _ _ le_rfl]
  have h := integral_comp_mul_left_Ioi (fun r => cornerProfile c (signIndex u.1) τ r ^ 2)
    0 (abs_pos.mpr (div_ne_zero hv hu))
  simp only [mul_zero, smul_eq_mul] at h
  rw [h, abs_div, abs_mul]
  field_simp

/-- Euclidean norm of the two profile norms with fixed horizontal sign. -/
def rowNorm (a : ι → Plane) (σ : Fin 2) := Real.sqrt (∑ τ, profileNorm a σ τ ^ 2)

theorem rowNorm_total (a : ι → Plane) :
    ∑ σ, rowNorm a σ ^ 2 = cornerPairing a a := by
  rw [cornerPairing_eq_matrix_inner]
  refine sum_congr rfl fun σ _ => ?_
  rw [rowNorm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [profileNorm, real_inner_self_eq_norm_sq]

theorem rowNorm_le (a : ι → Plane) (σ : Fin 2) :
    rowNorm a σ ≤ Real.sqrt (cornerPairing a a) := by
  rw [← rowNorm_total]
  exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun i => rowNorm a i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ σ))

/-- Cauchy's inequality in the profile variable, followed by Cauchy's
inequality over the two vertical signs. -/
theorem edgeContribution_le (a : ι → Plane) (u : Plane) (c : μ → Plane) :
    edgeContribution a u c ≤ Real.sqrt |u.1 * u.2| *
      (rowNorm a (signIndex (-u.2)) * rowNorm c (signIndex u.1)) := by
  let i := signIndex (-u.2)
  let j := signIndex u.1
  let v := fun k => interactionEdge u (c k)
  rw [edgeContribution, pairing_profiles, sum_eq_single i]
  · calc
      _ ≤ ∑ τ, profileNorm a i τ * profileNorm v i τ := by
        refine sum_le_sum fun τ _ => ?_
        rw [(cornerProfile_product _ _ _ _).2]
        exact real_inner_le_norm _ _
      _ = Real.sqrt |u.1 * u.2| * ∑ τ, profileNorm a i τ * profileNorm c j τ := by
        rw [mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        rw [show profileNorm v i τ = _ from profileNorm_scale u c τ, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt univ (profileNorm a i) (profileNorm c j))
        (Real.sqrt_nonneg _)
  · intro σ _ hσ
    simp [interaction_profile, show signIndex (-u.2) ≠ σ from Ne.symm hσ]
  · simp

theorem contraction_moment (a : ι → Plane) (b : κ → Plane) (c : μ → Plane) :
    (∑ j, edgeContribution a (b j) c) ≤
      Real.sqrt (cornerPairing a a * cornerPairing c c) * edgeMoment b := by
  rw [Real.sqrt_mul (cornerPairing_nonnegative a a), mul_comm, edgeMoment, sum_mul]
  refine sum_le_sum fun j _ => (edgeContribution_le _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul (rowNorm_le _ _) (rowNorm_le _ _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private theorem weighted_sign_sum (f : κ → ℝ) (g : Fin 2 → ℝ) {W : ℝ}
    (hp : (∑ j, max (f j) 0) = W) (hn : (∑ j, max (-(f j)) 0) = W) :
    ∑ j, |f j| * g (signIndex (f j)) = W * ∑ σ, g σ := by
  have he (x : ℝ) : |x| * g (signIndex x) = max x 0 * g 0 + max (-x) 0 * g 1 := by
    rcases le_or_gt 0 x with hx | hx
    · simp [signIndex, hx, abs_of_nonneg hx]
    · simp [signIndex, not_le.mpr hx, abs_of_neg hx, max_eq_right hx.le,
        max_eq_left (neg_nonneg.mpr hx.le)]
  simp only [he, sum_add_distrib, ← sum_mul, hp, hn, Fin.sum_univ_two, mul_add]

/-- The four length totals used by the contraction argument. -/
def CoordinateSums (b : κ → Plane) (W H : ℝ) : Prop :=
  positiveX b = W ∧ positiveY b = H ∧ negativeX b = W ∧ negativeY b = H

theorem contraction_width (a : ι → Plane) (c : μ → Plane) {W H : ℝ}
    (hb : CoordinateSums b W H) :
    (∑ j, edgeContribution a (b j) c) ≤
      Real.sqrt (cornerPairing a a * cornerPairing c c) * Real.sqrt (W * H) := by
  let f (j : κ) := Real.sqrt |(b j).2| * rowNorm a (signIndex (-(b j).2))
  let g (j : κ) := Real.sqrt |(b j).1| * rowNorm c (signIndex (b j).1)
  have hf : ∑ j, f j ^ 2 = H * cornerPairing a a := by
    have h := weighted_sign_sum (fun j => -(b j).2) (fun σ => rowNorm a σ ^ 2)
      hb.2.2.2 (by simpa only [neg_neg, positiveY] using hb.2.1)
    simpa only [f, abs_neg, mul_pow, Real.sq_sqrt (abs_nonneg _), rowNorm_total] using h
  have hg : ∑ j, g j ^ 2 = W * cornerPairing c c := by
    have h := weighted_sign_sum (fun j => (b j).1) (fun σ => rowNorm c σ ^ 2) hb.1 hb.2.2.1
    simpa only [g, mul_pow, Real.sq_sqrt (abs_nonneg _), rowNorm_total] using h
  have hw : 0 ≤ W := (positiveX_nonnegative b).trans_eq hb.1
  have hh : 0 ≤ H := (positiveY_nonnegative b).trans_eq hb.2.1
  calc
    _ ≤ ∑ j, f j * g j := by
      refine sum_le_sum fun j _ => (edgeContribution_le _ _ _).trans_eq ?_
      rw [abs_mul, Real.sqrt_mul (abs_nonneg _)]
      unfold f g
      ring
    _ ≤ _ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt univ f g
      rw [hf, hg, ← Real.sqrt_mul (mul_nonneg hh (cornerPairing_nonnegative a a))] at h
      rw [← Real.sqrt_mul (mul_nonneg (cornerPairing_nonnegative a a)
        (cornerPairing_nonnegative c c))]
      exact h.trans_eq (congrArg Real.sqrt (by ring))

private theorem contraction_estimate (a : ι → Plane) (c : μ → Plane) {W H : ℝ}
    (hb : CoordinateSums b W H) :
    (∑ j, edgeContribution a (b j) c) ≤
      Real.sqrt (cornerPairing a a * cornerPairing c c) *
        min (Real.sqrt (W * H)) (edgeMoment b) := by
  rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg _)]
  exact le_min (contraction_width _ _ hb) (contraction_moment _ _ _)

/-- The three edges interact precisely when all three sign tests hold.
The minimum vanishes in every axial case. -/
theorem triple_kernel (x y z : Plane) :
    pairKernel x (interactionEdge y z) =
      if 0 < y.1 * z.1 ∧ x.1 * y.2 < 0 ∧ 0 < x.2 * z.2 then
        min (|x.1| * (|y.1| * |z.2|)) (|x.2| * (|z.1| * |y.2|)) else 0 := by
  by_cases h : 0 < y.1 * z.1
  · have hy := abs_pos.mpr (left_ne_zero_of_mul h.ne')
    have hz := abs_pos.mpr (right_ne_zero_of_mul h.ne')
    have hx : x.1 * (-|z.1| * y.2) = |z.1| * -(x.1 * y.2) := by ring
    simp only [interactionEdge, ite_true, pairKernel_eq_min, hx, mul_left_comm x.2 |y.1|,
      mul_pos_iff_of_pos_left hz, mul_pos_iff_of_pos_left hy, neg_pos, abs_mul, abs_neg, abs_abs,
      h, true_and]
  · simp [pairKernel_eq_min, interactionEdge, h]

/-- Interchanging the planar axes reverses the boundary orientation. -/
private def swapEdge (e : Plane) : Plane := (-e.2, -e.1)

private theorem CoordinateSums.swap {W H : ℝ} (h : CoordinateSums a W H) :
    CoordinateSums (swapEdge ∘ a) H W := by
  refine ⟨h.2.2.2, h.2.2.1, ?_, ?_⟩
  · simpa only [negativeX, Function.comp_apply, swapEdge, neg_neg, positiveY] using h.2.1
  · simpa only [negativeY, Function.comp_apply, swapEdge, neg_neg, positiveX] using h.1

private theorem swap_moment (a : ι → Plane) : edgeMoment (swapEdge ∘ a) = edgeMoment a := by
  simp only [edgeMoment, Function.comp_apply, swapEdge, neg_mul_neg, mul_comm]

private theorem swap_energy (a : ι → Plane) :
    cornerPairing (swapEdge ∘ a) (swapEdge ∘ a) = cornerPairing a a := by
  simp only [cornerPairing, Function.comp_apply, swapEdge, pairKernel_eq_min, neg_mul_neg,
    abs_neg, min_comm, and_comm]

private theorem exchange_left (x y z : Plane) : pairKernel x (interactionEdge y z) =
    pairKernel (swapEdge y) (interactionEdge (swapEdge x) (swapEdge z)) := by
  simp only [triple_kernel, swapEdge, neg_mul_neg, abs_neg, mul_comm y.2 x.1]
  have hm : min (|x.1| * (|y.1| * |z.2|)) (|x.2| * (|z.1| * |y.2|)) =
      min (|y.2| * (|x.2| * |z.1|)) (|y.1| * (|z.2| * |x.1|)) := by
    rw [min_comm]
    congr 1 <;> ring
  simp only [hm, and_assoc, and_left_comm, and_comm]

private theorem exchange_right (x y z : Plane) : pairKernel x (interactionEdge y z) =
    pairKernel (swapEdge x) (interactionEdge z y) := by
  simp only [triple_kernel, swapEdge, neg_mul, neg_pos, neg_lt_zero, abs_neg, mul_comm z.1 y.1,
    min_comm, and_left_comm, and_comm]

private theorem sqrt_deficits (ha : Represents A a) (hc : Represents C c) :
    Real.sqrt (cornerPairing a a * cornerPairing c c) =
      2 * Real.sqrt (deficit A * deficit C) := by
  rw [← deficit_eq ha, ← deficit_eq hc,
    show 2 * deficit A * (2 * deficit C) = 2 ^ 2 * (deficit A * deficit C) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]

/-- Lemma 4.2, both bounds of (4.5). No assumption on widths or areas. -/
theorem corner_contraction (ha : Represents A a) (hb : Represents B b) (hc : Represents C c) :
    cornerLoss A B C ≤ 2 * Real.sqrt (deficit A * deficit C) *
      min (Real.sqrt (width B * height B)) (edgeMoment b) := by
  rw [cornerLoss_sum ha hb hc, ← sqrt_deficits ha hc]
  exact contraction_estimate a c hb.signed_variation

/-- The same estimate with A as the distinguished polygon. -/
theorem corner_contraction_left (ha : Represents A a) (hb : Represents B b)
    (hc : Represents C c) :
    cornerLoss A B C ≤ 2 * Real.sqrt (deficit B * deficit C) *
      min (Real.sqrt (width A * height A)) (edgeMoment a) := by
  have hw : CoordinateSums a (width A) (height A) := ha.signed_variation
  have h := contraction_estimate (swapEdge ∘ b) (swapEdge ∘ c) hw.swap
  rw [swap_energy, swap_energy, sqrt_deficits hb hc, swap_moment, mul_comm (height A)] at h
  refine le_trans (le_of_eq ?_) h
  rw [cornerLoss_eq ha hb hc]
  simp only [cornerPairing, productEdges, Fintype.sum_prod_type, edgeContribution,
    Function.comp_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => exchange_left _ _ _

/-- The same estimate with C as the distinguished polygon. -/
theorem corner_contraction_right (ha : Represents A a) (hb : Represents B b)
    (hc : Represents C c) :
    cornerLoss A B C ≤ 2 * Real.sqrt (deficit A * deficit B) *
      min (Real.sqrt (width C * height C)) (edgeMoment c) := by
  have hw : CoordinateSums c (width C) (height C) := hc.signed_variation
  have h := contraction_estimate (swapEdge ∘ a) b hw
  rw [swap_energy, sqrt_deficits ha hb] at h
  refine le_trans (le_of_eq ?_) h
  rw [cornerLoss_eq ha hb hc]
  simp only [cornerPairing, productEdges, Fintype.sum_prod_type, edgeContribution,
    Function.comp_apply]
  rw [sum_comm (f := fun k i =>
    ∑ j, pairKernel (swapEdge (a i)) (interactionEdge (c k) (b j)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => exchange_right _ _ _

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
