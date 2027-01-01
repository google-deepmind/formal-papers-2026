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

/-!
# The power defect at the end of §5.5

The endpoint argument gives a particularly simple separation constant.
Here we also estimate the defect in the precise power inequality in the
paper, both before and after normalization, and prove its Lipschitz
bound on the coefficient simplex.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials Approximation CoeffSpace

variable {n d s : ℕ} {i j : Fin n} {h : ℝ} {c e : Coefficients n d}

/-- Positive values violate Minkowski's first inequality. Our index counts
copies of the second variable, so index zero corresponds to M_d in §5.5. -/
def minkowskiDefect (i j : Fin n) (c : Coefficients n d) : ℝ :=
  M i j c 0 ^ (d - 1) * M i j c d - M i j c 1 ^ d

theorem minkowskiDefect_nonpos (hd : 0 < d) (hij : i ≠ j) (hc : c ∈ VolumeLocus n d) :
    minkowskiDefect i j c ≤ 0 := sub_nonpos.mpr (minkowski hd (M_criterion hd hij hc))

private theorem M_smul (t : ℝ) (i j : Fin n) (c : Coefficients n d) (k : ℕ) :
    M i j (t • c) k = t * M i j c k := by
  simp only [M, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum,
    mul_ite, mul_zero, mul_assoc]

theorem minkowskiDefect_smul (hd : 0 < d) (i j : Fin n) (c : Coefficients n d) (t : ℝ) :
    minkowskiDefect i j (t • c) = t ^ d * minkowskiDefect i j c := by
  simp only [minkowskiDefect, M_smul, mul_pow, mul_sub]
  rw [show t ^ d = t ^ (d - 1) * t from by rw [← pow_succ, Nat.sub_add_cancel hd]]
  ring

/-- The gap M_d − M_{d−1} gives a lower bound for the full power defect. -/
theorem form_defect (m : ℕ) (hh : 0 < h) (hij : i ≠ j) :
    defect m h ≤ minkowskiDefect i j (form m h i j) := by
  obtain ⟨hp, hb⟩ := defect_bounds m hh
  let A := a h - b h + defect m h
  have ha : 1 ≤ A := by unfold A a b; linarith
  have ha' : A ≤ a h := by unfold A; linarith
  have hn := zero_le_one.trans ha
  have hpos : 0 ≤ A + defect m h := add_nonneg hn hp.le
  rw [minkowskiDefect, M_zero _ hh hij, M_one _ hh hij, M_last _ hh hij,
    show a h - b h + 2 * defect m h = A + defect m h by unfold A; ring]
  change defect m h ≤ (A + defect m h) ^ (m + 1) * a h - A ^ (m + 2)
  have he : A ^ m * (A + defect m h) * A ≤ (A + defect m h) ^ (m + 1) * a h := by
    rw [pow_succ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn (le_add_of_nonneg_right hp.le) m) hpos)
        ha' hn (by positivity)
  have hu := le_mul_of_one_le_right hp.le (one_le_pow₀ ha (n := m + 1))
  rw [pow_succ A] at hu
  rw [pow_add A m 2]
  nlinarith only [hu, he]

/-- Quantitative power defect for the normalized example, uniformly in n. -/
theorem example_defect (m : ℕ) (hs : 0 < s) (hij : i ≠ j) :
    1 / (4 * (m + 2 : ℕ) * (16 * (2 : ℝ) ^ (m + 2)) ^ (m + 2)) / s ≤
      minkowskiDefect i j (exampleForm m s i j) := by
  obtain ⟨hp, hu⟩ := mass_bounds m (slope_pos hs) (slope_le hs) i j
  have hd := (defect_bounds m (slope_pos hs)).1
  rw [exampleForm, minkowskiDefect_smul (by omega)]
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ hp hu) (m + 2)) (form_defect m (slope_pos hs) hij)
      hd.le (by positivity))
  apply le_of_eq
  rw [inv_pow]
  unfold defect b slope
  field_simp

private theorem abs_M_le_one (i j : Fin n) (hc : InSimplex c) {k : ℕ} (hk : k ≤ d) :
    |M i j c k| ≤ 1 := by
  have h := M_gap i j c 0 hk
  have hz : M i j (0 : Coefficients n d) k = 0 := by simp [M]
  rw [hz, sub_zero, gap] at h
  simpa only [Pi.zero_apply, sub_zero, abs_of_nonneg (hc.1 _), hc.2] using h

/-- Lipschitz continuity for ordinary coefficients on the entire simplex. -/
theorem minkowski_lipschitz (hd : 0 < d) (i j : Fin n) (hc : InSimplex c) (he : InSimplex e) :
    |minkowskiDefect i j c - minkowskiDefect i j e| ≤ 2 * d * gap c e := by
  have hp (k : ℕ) (hk : k ≤ d) (m : ℕ) :
      |M i j c k ^ m - M i j e k ^ m| ≤ gap c e * m := by
    refine (abs_pow_sub_pow_le _ _ _).trans ((mul_le_of_le_one_right (by positivity) ?_).trans
      (mul_le_mul_of_nonneg_right (M_gap i j c e hk) (by positivity)))
    exact pow_le_one₀ (by positivity) (max_le (abs_M_le_one i j hc hk) (abs_M_le_one i j he hk))
  have h₀ : |(M i j c 0 ^ (d - 1) - M i j e 0 ^ (d - 1)) * M i j c d| ≤
      gap c e * ↑(d - 1) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_M_le_one i j hc le_rfl)).trans
      (hp 0 (Nat.zero_le d) _)
  have h₁ : |M i j e 0 ^ (d - 1) * (M i j c d - M i j e d)| ≤ gap c e := by
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (abs_M_le_one i j he (Nat.zero_le d)))).trans
        (M_gap i j c e le_rfl)
  have h₂ := hp 1 hd d
  rw [Nat.cast_sub hd, Nat.cast_one] at h₀
  unfold minkowskiDefect
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₀).1, (abs_le.mp h₁).1, (abs_le.mp h₂).2],
    by linarith [(abs_le.mp h₀).2, (abs_le.mp h₁).2, (abs_le.mp h₂).1]⟩

end Papers.HeineShephard.Comparison.Sharp

end
