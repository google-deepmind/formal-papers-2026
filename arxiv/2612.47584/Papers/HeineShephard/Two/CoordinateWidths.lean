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

public import Papers.HeineShephard.VolumePolynomial.BerwaldLevelSets
public import Papers.HeineShephard.VolumePolynomial.CoefficientModulus

/-!
# The size of a body in the coordinate directions

The width in one direction is the sum of the two opposite support values.
Bounding all pairwise differences leaves the estimate invariant under translation.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard

open VolumePolynomials
open Set MeasureTheory Finset
open scoped Pointwise ENNReal

variable {n d : ℕ}

/-- The sum of the coordinate widths, denoted by `W` in §2. -/
def widthSum (K : Body d) : ℝ :=
  ∑ i : Fin d, MinkowskiFunctional.width (ContinuousLinearMap.proj i) K

theorem widthSum_add (K L : Body d) : widthSum (K + L) = widthSum K + widthSum L := by
  simp only [widthSum, MinkowskiFunctional.map_add, Finset.sum_add_distrib]

theorem widthSum_smul (K : Body d) {r : ℝ} (hr : 0 ≤ r) :
    widthSum (r • K) = r * widthSum K := by
  simp only [widthSum, MinkowskiFunctional.map_nonneg_smul _ r hr, Finset.mul_sum]

theorem continuous_widthSum (d : ℕ) : Continuous (widthSum (d := d)) :=
  continuous_finsetSum _ fun _ _ => MinkowskiFunctional.continuous_toFun _

theorem widthSum_mono {K L : Body d} (h : K ≤ L) : widthSum K ≤ widthSum L :=
  Finset.sum_le_sum fun _ _ => MinkowskiFunctional.monotone _ h

private theorem directional_nonneg (K : Body d) (f : Space d →L[ℝ] ℝ) :
    0 ≤ MinkowskiFunctional.width f K := by
  obtain ⟨x, hx⟩ := K.nonempty
  have hh := add_le_add (BodySupport.le_support K f hx) (BodySupport.le_support K (-f) hx)
  change f x + -f x ≤ _ at hh
  rw [add_neg_cancel] at hh
  exact hh

theorem widthSum_nonneg (K : Body d) : 0 ≤ widthSum K :=
  Finset.sum_nonneg fun _ _ => directional_nonneg K _

theorem widthSum_le_of_differences (K : Body d) {b : ℝ}
    (h : ∀ x ∈ K, ∀ y ∈ K, ∀ i, x i - y i ≤ b) :
    widthSum K ≤ d * b := by
  calc
    widthSum K ≤ ∑ _ : Fin d, b := by
      apply Finset.sum_le_sum
      intro i _
      let f : Space d →L[ℝ] ℝ := ContinuousLinearMap.proj i
      obtain ⟨x, hx, hx'⟩ := BodySupport.exists_support K f
      obtain ⟨y, hy, hy'⟩ := BodySupport.exists_support K (-f)
      change BodySupport.support K f + BodySupport.support K (-f) ≤ b
      rw [← hx', ← hy']
      exact h x hx y hy i
    _ = d * b := by simp

theorem coordinate_difference_le_widthSum (K : Body d) {x y : Space d}
    (hx : x ∈ K) (hy : y ∈ K) (i : Fin d) : x i - y i ≤ widthSum K := by
  let f : Space d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hi : x i - y i ≤ MinkowskiFunctional.width f K :=
    add_le_add (BodySupport.le_support K f hx) (BodySupport.le_support K (-f) hy)
  exact hi.trans (Finset.single_le_sum (f := fun j : Fin d =>
    MinkowskiFunctional.width (ContinuousLinearMap.proj j) K)
    (fun _ _ => directional_nonneg K _) (mem_univ i))

/-- The outer containment used with (2.1), also when the width vanishes. -/
theorem le_widthSum_cube {K : Body d} (h : (0 : Space d) ∈ K) :
    K ≤ widthSum K • coordinateCube d := by
  intro x hx
  have hb (i : Fin d) : |x i| ≤ widthSum K := by
    have hu := coordinate_difference_le_widthSum K hx h i
    have hl := coordinate_difference_le_widthSum K h hx i
    rw [Pi.zero_apply, sub_zero] at hu
    rw [Pi.zero_apply, zero_sub] at hl
    exact abs_le.mpr ⟨neg_le.mp hl, hu⟩
  rcases (widthSum_nonneg K).eq_or_lt with he | hp
  · have hx0 : x = 0 := by
      ext i
      exact abs_nonpos_iff.mp ((hb i).trans_eq he.symm)
    rw [← he, body_zero_smul, hx0]
    exact Set.mem_singleton _
  · have hi (i : Fin d) : |(widthSum K)⁻¹ * x i| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one]
      exact hb i
    refine ⟨(widthSum K)⁻¹ • x, ?_, smul_inv_smul₀ hp.ne' _⟩
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩

end Papers.HeineShephard

end
