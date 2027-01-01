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

public import Papers.HeineShephard.Five.Outer
public import Papers.HeineShephard.Approximation.Endpoints

/-!
# Why one takes the convex hull of matrices

The midpoint of the two pure powers lies in the ordinary convex hull
at every level. The endpoint inequality excludes it from the volume
locus for every degree at least two, as observed in §5.4.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials Approximation Finset

variable {n d s : ℕ}

/-- Coefficients of the monomial xᵢᵈ. -/
def purePower (d : ℕ) (i : Fin n) : Coefficients n d := Pi.single (pureIndex d i) 1

theorem evaluate_purePower (d : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evaluate (purePower d i) x = x i ^ d := by
  rw [evaluate, sum_eq_single (pureIndex d i)]
  · rw [prod_eq_single i]
    · simp [purePower, pureIndex]
    · intro j _ hj
      simp [pureIndex, hj]
    · simp
  · intro j _ hj
    simp [purePower, hj]
  · simp

theorem purePower_normalized (d : ℕ) (i : Fin n) : purePower d i ∈ Normalized n d := by
  let B : Body d := (1 / 2 : ℝ) • coordinateCube d
  let K : Fin n → Body d := Pi.single i B
  have hb : bodyVolume B = 1 := by
    rw [show B = (1 / 2 : ℝ) • coordinateCube d from rfl, bodyVolume_smul _ (by norm_num),
      coordinateCube_volume, ← mul_pow]
    norm_num
  refine ⟨⟨K, ?_⟩, by simp [purePower, Pi.single_apply]⟩
  intro x hx
  have he : weightedSum K x = x i • B := by
    rw [weightedSum, sum_eq_single i]
    · simp [K]
    · intro j _ hj
      simp [K, hj]
    · simp
  rw [evaluate_purePower, volumeFunction, he, bodyVolume_smul _ (hx i), hb, mul_one]

/-- The example of §5.4 for any pair of distinct variables. -/
theorem midpoint_obstruction (hd : 2 ≤ d) (hs : 0 < s) {i j : Fin n} (hij : i ≠ j) :
    let c := (1 / 2 : ℝ) • purePower d i + (1 / 2 : ℝ) • purePower d j
    c ∈ convexHull ℝ {x | GridOuter n d s x} ∧ c ∉ Normalized n d := by
  let c := (1 / 2 : ℝ) • purePower d i + (1 / 2 : ℝ) • purePower d j
  have hd' : 0 < d := by omega
  have he (k : Fin n) : purePower d k ∈ convexHull ℝ {x | GridOuter n d s x} :=
    subset_convexHull ℝ _ (level_subset_gridOuter (Nat.zero_lt_of_lt k.isLt) hd'
      (normalized_subset_level hd' hs (purePower_normalized d k)))
  refine ⟨convex_convexHull ℝ _ (he i) (he j) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro h
  have hu : (1 / 2 : ℝ) ^ d < 1 / 2 := pow_lt_self_of_lt_one₀ (by norm_num) (by norm_num) hd
  have hne := pureIndex_ne hd' hij
  have hi : c (pureIndex d i) = 1 / 2 := by simp [c, purePower, hne]
  have hj : c (pureIndex d j) = 1 / 2 := by simp [c, purePower, hne.symm]
  exact (endpoint_obstruction hd' h hij).elim
    (fun h => hu.not_ge (hi.symm.trans_le h)) (fun h => hu.not_ge (hj.symm.trans_le h))

end Papers.HeineShephard.Comparison

end
