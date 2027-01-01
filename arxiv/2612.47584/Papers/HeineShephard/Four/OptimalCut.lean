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

public import Papers.HeineShephard.Four.CutWitness
public import Papers.HeineShephard.Four.Pairing

/-!
# The maximizing corner profile in Theorem 4.1

The completing-square argument uses all four profiles, hence also
compares with polygons that have cuts in other corners. For the
geometric progression the nonzero profile is exactly the function
`g` in the proof, with parallel jumps already combined.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open Finset PlanarInteraction PlanarExtrusion PlanarEdges OAI.Paper092
open scoped InnerProductSpace RealInnerProductSpace

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

private theorem pairing_le (x : ι → Plane) (y : κ → Plane) :
    2 * cornerPairing x y ≤ cornerPairing x x + cornerPairing y y := by
  simp only [cornerPairing_eq_matrix_inner, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := norm_sub_sq_real (cornerMean (cornerMatrix x i j))
    (cornerMean (cornerMatrix y i j))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖cornerMean (cornerMatrix x i j) - cornerMean (cornerMatrix y i j)‖]

private theorem pairing_eq {p : ι → Plane} {q : κ → Plane} {t : ℝ}
    (h : ∀ σ τ r, cornerProfile p σ τ r = t * cornerProfile q σ τ r)
    (y : μ → Plane) : cornerPairing y p = t * cornerPairing y q := by
  rw [pairing_profiles, pairing_profiles, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  simp_rw [h, mul_left_comm (cornerProfile y σ τ _) t, integral_const_mul]

theorem optimal_profile {p : ι → Plane} {q : κ → Plane} {t : ℝ}
    (h : ∀ σ τ r, cornerProfile p σ τ r = t * cornerProfile q σ τ r)
    (x : μ → Plane) :
    t * cornerPairing x q - cornerPairing x x / 2 ≤
      t * cornerPairing p q - cornerPairing p p / 2 := by
  rw [← pairing_eq h x, ← pairing_eq h p]
  linarith [pairing_le x p]

theorem product_profile {b : ι → Plane} (c : κ → Plane)
    (hx : ∀ i, 0 < (b i).1) (hy : ∀ i, 0 < (b i).2) (r : ℝ) :
    cornerProfile (productEdges b c) 1 0 r =
      ∑ i, (b i).2 * cornerProfile c 0 0 ((b i).2 / (b i).1 * r) := by
  rw [cornerProfile, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [show (∑ j, profileAtom (productEdges b c (i, j)) 1 0 r) =
    cornerProfile (fun j => interactionEdge (b i) (c j)) 1 0 r from rfl, interaction_profile]
  simp [signIndex, (hx i).le, not_le_of_gt (hy i), abs_of_pos (hy i),
    abs_of_pos (div_pos (hy i) (hx i))]

private theorem profile_jump {c : ℝ} (hc : 0 < c) (k : ℤ) (σ τ : Fin 2) (r : ℝ) :
    profileAtom (jump c k) σ τ r = c * profileAtom (jump 1 k) σ τ r := by
  have hp : 0 < c * (2 : ℝ)^(-k) := by positivity
  have hq : 0 < c * (2 : ℝ)^k := by positivity
  have h (e : ℤ) : 0 < (2 : ℝ)^e := by positivity
  simp only [profileAtom, jump, signIndex, neg_nonneg, not_le.mpr hp, not_le.mpr (h _),
    hq.le, (h _).le, one_mul, edgeProfile, abs_neg, abs_of_pos hp, abs_of_pos hq,
    abs_of_pos (h _), mul_left_comm r c, mul_le_mul_iff_right₀ hc]
  split_ifs <;> ring

/-- Summing the equal jumps in (4.7) gives the desired profile at every slope. -/
theorem merged_profile {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ)
    (σ τ : Fin 2) (r : ℝ) :
    cornerProfile (merged n (t * a ^ 2)) σ τ r =
      t * cornerProfile (productEdges (progression n a) (progression n a)) σ τ r := by
  simp only [cornerProfile, Fintype.sum_prod_type, productEdges, progression_interaction ha]
  rw [sum_offsets n (fun k => profileAtom (jump (a^2) k) σ τ r), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change profileAtom (jump _ _) σ τ r = _
  rw [profile_jump (mul_pos (mul_pos ht (sq_pos_of_pos ha)) (weight_pos i)),
    profile_jump (sq_pos_of_pos ha)]
  ring

theorem merged_optimal {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) (x : ι → Plane) :
    let b := progression n a
    let p := merged n (t * a ^ 2)
    t * cornerPairing x (productEdges b b) - cornerPairing x x / 2 ≤
      t * cornerPairing p (productEdges b b) - cornerPairing p p / 2 :=
  optimal_profile (merged_profile ha ht n) x

/-- A jump of horizontal magnitude `|x|` at slope `|y/x|` contributes
`√|xy|` after the square-root weighting. -/
theorem weighted_jump (x y : ℝ) :
    Real.sqrt |y / x| * |x| = Real.sqrt |x * y| := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← Real.sqrt_sq (abs_nonneg x), ← Real.sqrt_mul (abs_nonneg _), abs_div,
    abs_mul]
  congr 1
  field_simp [abs_ne_zero.mpr hx]

theorem constant_jump {c : ℝ} (hc : 0 ≤ c) (k : ℤ) :
    Real.sqrt |(jump c k).2 / (jump c k).1| * |(jump c k).1| = c := by
  rw [weighted_jump]
  have h : (jump c k).1 * (jump c k).2 = -(c ^ 2) := by
    simp only [jump, zpow_neg]
    field_simp
  rw [h, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hc]

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
