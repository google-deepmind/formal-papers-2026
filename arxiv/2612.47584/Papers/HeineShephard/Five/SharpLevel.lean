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

public import Papers.HeineShephard.Five.Dilation
public import Papers.HeineShephard.Five.Position
public import Papers.HeineShephard.Five.SharpForm

/-!
# Normalizing the sharpness example

The total mass is bounded above independently of n and s. A common
dilation therefore puts the corrected polynomial in the actual level
of the comparison hierarchy.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials Approximation
open scoped Pointwise

variable {m n s : ℕ} {h : ℝ} {i j : Fin n}

theorem mass_bounds (m : ℕ) (hh : 0 < h) (hh' : h ≤ 1 / 2) (i j : Fin n) :
    0 < ∑ α, form m h i j α ∧ (∑ α, form m h i j α) ≤ 16 * (2 : ℝ) ^ (m + 2) := by
  have hd : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast show 2 ≤ m + 2 by omega
  have hb : 0 < b h := by unfold b; positivity
  have hc : 0 ≤ correction m h := by unfold correction; positivity
  have hc' : correction m h ≤ 1 := by
    rw [correction, div_le_one (by positivity)]
    unfold b
    linarith
  have hl : 0 < a h * 2^2 - b h := by unfold a b; linarith
  have hu : a h * 2^2 - b h ≤ 60 := by unfold a b; linarith
  rw [← evaluate_one, form_formula _ hh _ _ (fun _ => zero_le_one)]
  change 0 < (1 + 1 : ℝ)^m * _ + _ ∧ (1 + 1 : ℝ)^m * _ + _ ≤ _
  simp only [one_add_one_eq_two, one_pow, mul_one]
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hl) hc
  · rw [pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2 : ℝ)^m),
      hc', one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]

private theorem pair_zero (m : ℕ) (h : ℝ) (i j k : Fin n) :
    (0 : Space (m + 2)) ∈ pair m h i j k := by
  have h₀ : (0 : Space (m + 2)) ∈ K₀ m h := interior_subset (K₀_interior _ _)
  have hl : (0 : Space (m + 2)) ∈ L m h :=
    mem_prism.mpr ⟨by rw [map_zero]; exact square_le_mid _ (interior_subset square_interior),
      by rw [map_zero]; exact interior_subset (unit_interior _)⟩
  have hz : (0 : Space (m + 2)) ∈ (0 : Body (m + 2)) := rfl
  unfold pair
  exact ⟨0, by split <;> assumption, 0, by split <;> assumption, add_zero _⟩

private theorem pair_inner (m : ℕ) (hh : 0 < h) (hh' : h ≤ 1 / 2) (i j : Fin n) :
    InnerCube (pair m h i j) := by
  have he : (∑ k, pair m h i j k) = K₀ m h + L m h := by
    simpa only [weightedSum_one, one_smul] using pair_weighted m h i j (fun _ => 1)
  unfold InnerCube
  rw [he]
  exact inner_pair m hh hh'

/-- The normalized form in Proposition 5.3. -/
def exampleForm (m s : ℕ) (i j : Fin n) : Coefficients n (m + 2) :=
  (∑ α, form m (slope s) i j α)⁻¹ • form m (slope s) i j

theorem example_mem (m : ℕ) (hs : 0 < s) (hij : i ≠ j) :
    exampleForm m s i j ∈ level n (m + 2) hs :=
  normalized_level (by omega) (pair_zero _ _ _ _)
    (pair_inner _ (slope_pos hs) (slope_le hs) _ _) (form_comparison _ hs hij)
      (form_nonneg _ (slope_pos hs) _ _) (mass_bounds _ (slope_pos hs) (slope_le hs) _ _).1

end Papers.HeineShephard.Comparison.Sharp

end
