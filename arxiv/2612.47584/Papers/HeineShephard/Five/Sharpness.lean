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

public import Papers.HeineShephard.Five.SharpLevel
public import Papers.HeineShephard.Five.EndpointGap
public import Papers.HeineShephard.Five.Dominating
public import Papers.HeineShephard.Approximation.Rate

/-!
# Proposition 5.3. Sharpness of the comparison hierarchy

The exact forms constructed from Figure 3 give a separation constant
depending only on d. Compactness gives a point attaining the maximum.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials Approximation Sharp

variable {m n d s : ℕ} {i j : Fin n}

/-- An explicit choice of the constant c_d in Proposition 5.3. -/
def sharpConstant (d : ℕ) : ℝ := 1 / (512 * d * (2 : ℝ) ^ d)

theorem sharpConstant_pos (hd : 0 < d) : 0 < sharpConstant d := by
  unfold sharpConstant
  positivity

theorem Sharp.example_gap (m : ℕ) (hs : 0 < s) (hij : i ≠ j) {c : Coefficients n (m + 2)}
    (hc : c ∈ Normalized n (m + 2)) :
    sharpConstant (m + 2) / s ≤ gap (exampleForm m s i j) c := by
  let S := ∑ α, form m (slope s) i j α
  obtain ⟨hp, hb⟩ := mass_bounds m (slope_pos hs) (slope_le hs) i j
  have hn : 0 < S := hp
  have he : gap (form m (slope s) i j) (S • c) = S * gap (exampleForm m s i j) c := by
    unfold gap exampleForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    change |form m (slope s) i j α - S * c α| = S * |S⁻¹ * form m (slope s) i j α - c α|
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, mul_inv_cancel_left₀ hn.ne']
  have hu := form_gap m (slope_pos hs) hij
    (smul_mem_volumeLocus (by omega) hc.1 hn.le)
  rw [he] at hu
  have h : 0 ≤ gap (exampleForm m s i j) c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * (2 : ℝ) ^ (m + 2))
  refine le_trans ?_ (hu.trans (mul_le_mul_of_nonneg_right hb h))
  unfold sharpConstant defect b slope
  field_simp
  norm_num

/-- A point at distance at least c_d / s, with the normalization from §5.2. -/
theorem sharp_example (hn : 2 ≤ n) (hd : 2 ≤ d) (hs : 0 < s) :
    ∃ c ∈ level n d hs, sharpConstant d / s ≤ distOne c := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨x, hx, he, _⟩ := nearest hn hd (exampleForm m s i j)
  exact ⟨_, example_mem _ hs hij, (example_gap m hs hij hx).trans_eq he.symm⟩

/-- Proposition 5.3, together with the upper estimate (5.5). The same
positive constant works for every number of variables n ≥ 2. -/
theorem proposition_5_3 (hd : 2 ≤ d) :
    0 < sharpConstant d ∧ ∀ n : ℕ, 2 ≤ n → ∀ s : ℕ, ∀ hs : 0 < s,
      ∃ c ∈ level n d hs, IsMaxOn distOne (level n d hs) c ∧
        sharpConstant d / s ≤ distOne c ∧ distOne c ≤ 8 * (d : ℝ)^3 / s := by
  refine ⟨sharpConstant_pos (by omega), fun n hn s hs => ?_⟩
  obtain ⟨x, hx, h⟩ := sharp_example hn hd hs
  obtain ⟨c, hc, hm⟩ := (level_compact n (by omega : 0 < d) hs).exists_isMaxOn
    ⟨x, hx⟩ (continuous_distOne hn hd).continuousOn
  obtain ⟨_, _, _, hb⟩ := nearest hn hd c
  obtain ⟨y, hy, he⟩ := level_near (by omega) hc
  exact ⟨c, hc, hm, h.trans (hm hx), (hb y hy).trans he⟩

end Papers.HeineShephard.Comparison

end
