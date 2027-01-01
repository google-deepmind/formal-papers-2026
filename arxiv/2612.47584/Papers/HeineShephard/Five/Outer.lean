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

public import Papers.HeineShephard.Five.Dominating

/-!
# The finite cover in §5.4

Round a width up to the nearest multiple of 1/(2n). Equation (5.6)
bounds the total increase by the sum of the unrounded widths, so the
same proof gives the factor 1 + 8d²/s.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials CoeffSpace Approximation
open scoped Pointwise

variable {n d s : ℕ} {c : Coefficients n d}

/-- Dilation indices for the outer polytopes. -/
abbrev Scale (n d : ℕ) := Fin (4 * n * d^2 + 1)

/-- The selected dilation, between zero and 2d². -/
def radius (j : Scale n d) : ℝ := (j.val : ℝ) / (2 * n)

/-- A tuple of grid polytopes and admissible dilations. -/
abbrev GridChoice (n d s : ℕ) := Fin n → Scale n d × GridHull d s

/-- The selected grid hulls dilated by the corresponding radii. -/
def GridChoice.tuple (a : GridChoice n d s) (i : Fin n) : Body d :=
  radius (a i).1 • (a i).2.body

/-- All the majorants retained in §5.4. -/
def majorants (n d s : ℕ) : Set (Coefficients n d) :=
  Set.range (fun a : GridChoice n d s => coefficientMap a.tuple) ∩
    {g | (∑ i, g i) ≤ (1 + 8 * (d : ℝ)^2 / s)^d}

theorem finite_majorants (n d s : ℕ) : (majorants n d s).Finite :=
  (Set.finite_range _).subset Set.inter_subset_left

/-- Union of the coordinatewise lower sets cut out of the simplex. -/
def GridOuter (n d s : ℕ) (c : Coefficients n d) : Prop :=
  InSimplex c ∧ ∃ g ∈ majorants n d s, ∀ i, c i ≤ g i

theorem GridOuter.near (hd : 0 < d) (hc : GridOuter n d s c) :
    Near c (16 * (d : ℝ)^3 / s) := by
  obtain ⟨hsim, g, ⟨⟨a, rfl⟩, h⟩, hm⟩ := hc
  change (∑ i, coefficientMap a.tuple i) ≤ _ at h
  rw [(coefficientMap_realizes _).sum_coefficients] at h
  apply (near_majorant hd hsim hm (le_add_of_nonneg_right (by positivity)) h).mono
  exact le_of_eq (by ring)

/-- There are only finitely many candidate majorants, before cutting the
resulting polytopes into pieces of small diameter. -/
theorem GridOuter.representation (n d s : ℕ) :
    ∃ G : Set (Coefficients n d), G.Finite ∧
      ∀ c, GridOuter n d s c ↔ InSimplex c ∧ ∃ g ∈ G, ∀ i, c i ≤ g i :=
  ⟨majorants n d s, finite_majorants n d s, fun _ => Iff.rfl⟩

private theorem round_radius (hn : 0 < n) {w : ℝ} (hw : 0 ≤ w) (hb : w ≤ 2 * (d : ℝ) ^ 2) :
    ∃ j : Scale n d, w ≤ radius j ∧ radius j ≤ w + 1 / (2 * n) := by
  have hn' : 0 < 2 * (n : ℝ) := by positivity
  have hi : ⌈w * (2 * n)⌉₊ ≤ 4 * n * d^2 := by
    rw [Nat.ceil_le]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hb hn'.le]
  refine ⟨⟨_, Nat.lt_succ_of_le hi⟩, (le_div_iff₀ hn').mpr (Nat.le_ceil _), ?_⟩
  rw [radius, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg hw hn'.le)).le

/-- Every comparison witness gives one of these finitely many majorants. -/
theorem level_subset_gridOuter (hn : 0 < n) (hd : 0 < d) {hs : 0 < s}
    (hc : c ∈ level n d hs) : GridOuter n d s c := by
  obtain ⟨K, h⟩ := hc
  choose j hlo hhi using fun i => round_radius hn (widthSum_nonneg _) (h.width_le hd i)
  have he : (∑ i, radius (j i)) ≤ 2 * widthSum (∑ i, K i) := by
    calc
      _ ≤ ∑ i, (widthSum (K i) + 1 / (2 * n)) := Finset.sum_le_sum fun i _ => hhi i
      _ = widthSum (∑ i, K i) + 1 / 2 := by
        rw [Finset.sum_add_distrib, widthSum_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        congr 1
        field_simp
      _ ≤ _ := by linarith [(h.width_bounds hd).1]
  obtain ⟨B, _, _, hm, hB⟩ := h.round (fun i => radius (j i)) hlo (by norm_num) he
  let a : GridChoice n d s := fun i => (j i, B i)
  refine ⟨h.simplex, coefficientMap a.tuple, ⟨⟨a, rfl⟩, ?_⟩, hm⟩
  change (∑ i, coefficientMap a.tuple i) ≤ _
  rw [(coefficientMap_realizes _).sum_coefficients]
  norm_num only [show (2 : ℝ) * 4 = 8 by norm_num] at hB
  exact hB

end Papers.HeineShephard.Comparison

end
