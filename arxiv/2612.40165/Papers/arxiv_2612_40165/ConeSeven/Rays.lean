/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.DeformedCounts
public import Papers.arxiv_2612_40165.ConeSeven.FrustumCounts

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The Adin–Kalmanovich–Nevo inclusion in dimension seven

The quartic family approaches the third axis. In the quadratic family
the third coordinate is bounded above by a constant times the vertex
count. If that coordinate were negative, adding a multiple of the
already established third axis would make it zero. Thus this inclusion
is independent of the proof of the coordinate inequalities.
-/

open Set Cubical.ConeSeven
open PolytopeGeometry

noncomputable section

namespace Cubical.ConeSeven.AKN

/-- An unbounded integral ratio suffices for the closure argument. -/
theorem ray {K : PointedCone ℝ Triple} (hc : IsClosed (K : Set Triple)) {i : Fin 3}
    (h : ∀ k : ℕ, ∃ x ∈ K, 0 < x i ∧ ∀ j, j ≠ i → (k : ℝ) * |x j| < x i) :
    axis i ∈ K := by
  apply (closedHull_le hc).mpr (Set.Subset.refl _)
  apply axis_mem_of_dominating_coordinate
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have he : 1 < ε * k := by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hk
  obtain ⟨x, hx, hi, hsmall⟩ := h k
  refine ⟨x, hx, hi, fun j hj => ?_⟩
  calc
    |x j| ≤ ε * k * |x j| := le_mul_of_one_le_left (abs_nonneg _) he.le
    _ = ε * (k * |x j|) := mul_assoc _ _ _
    _ < ε * x i := mul_lt_mul_of_pos_left (hsmall j hj) hε

private theorem choose_lower (k : ℕ) :
    (k + 7) * (4 * k + 64 + 7) ≤ (4 * k + 64).choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2),
    show 4 * k + 64 - 1 = 4 * k + 63 by omega]
  nlinarith

private theorem count_lower {v r : ℕ} (h : v = 2 ^ (r + 7)) : (128 : ℝ) ≤ v := by
  have h' : 128 ≤ v := by
    rw [h]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ r + 7 by omega)
  exact_mod_cast h'

/-- The third coordinate dominates both others on actual generators. -/
theorem third_dominates (k : ℕ) :
    ∃ x ∈ cubicalGeneratorsSeven, 0 < x 2 ∧ ∀ j, j ≠ 2 → (k : ℝ) * |x j| < x 2 := by
  let r := 4 * k + 64
  obtain ⟨Q, hc, hd, hv, he, hs⟩ := quartic_family r
  have he' : 2 * (faceNumber Q 1 : ℝ) ≤ ((r : ℝ) + 7) * Q.vertices.card := by
    exact_mod_cast he
  have hs' : ((k : ℝ) + 7) * ((r : ℝ) + 7) * Q.vertices.card ≤
      4 * (faceNumber Q 2 : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right Q.vertices.card (choose_lower k)).trans hs
  have hn := count_lower hv
  have h0 : 0 ≤ gSeven Q 0 := by rw [gSeven_first]; exact sub_nonneg.mpr hn
  have hl : (k : ℝ) * (((r : ℝ) + 7) * Q.vertices.card) < gSeven Q 2 := by
    rw [gSeven_third]
    linarith
  have hu0 : gSeven Q 0 ≤ ((r : ℝ) + 7) * Q.vertices.card := by
    rw [gSeven_first]
    linarith only [hn, show 0 ≤ (r : ℝ) * Q.vertices.card by positivity]
  have hu1 : |gSeven Q 1| ≤ ((r : ℝ) + 7) * Q.vertices.card := by
    rw [gSeven_second, abs_le]
    have hr : (8 : ℝ) ≤ (r : ℝ) + 7 := by
      exact_mod_cast (show 8 ≤ r + 7 by unfold r; omega)
    have hmul := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg Q.vertices.card)
    have he0 : 0 ≤ (faceNumber Q 1 : ℝ) := by positivity
    constructor <;> linarith only [hmul, hn, he', he0]
  refine ⟨gSeven Q, hc.generator hd, lt_of_le_of_lt (by positivity) hl, ?_⟩
  intro j hj
  apply lt_of_le_of_lt _ hl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  fin_cases j
  · change |gSeven Q 0| ≤ _
    rwa [abs_of_nonneg h0]
  · exact hu1
  exact (hj rfl).elim

theorem third_axis : axis 2 ∈ cubicalConeSeven := by
  apply ray (closed_closedHull _)
  intro k
  obtain ⟨x, hx, h⟩ := third_dominates k
  exact ⟨x, subset_closedHull _ hx, h⟩

/-- The corrected quadratic generators tend in direction to the second
axis. The correction uses only the third ray, with nonnegative weight. -/
theorem second_dominates (k : ℕ) :
    ∃ x ∈ cubicalConeSeven, 0 < x 1 ∧ ∀ j, j ≠ 1 → (k : ℝ) * |x j| < x 1 := by
  let r := 29 * k + 2
  obtain ⟨Q, hc, hd, hv, he, hs⟩ := quadratic_family r
  have he' : 2 * (faceNumber Q 1 : ℝ) = ((r : ℝ) + 7) * Q.vertices.card := by
    exact_mod_cast he
  have hs' : 4 * (faceNumber Q 2 : ℝ) ≤ 7 * ((r : ℝ) + 7) * Q.vertices.card := by
    exact_mod_cast hs
  have h0 : 0 ≤ gSeven Q 0 := by rw [gSeven_first]; exact sub_nonneg.mpr (count_lower hv)
  have hu : gSeven Q 2 ≤ 29 * (Q.vertices.card : ℝ) := by
    rw [gSeven_third]
    linarith
  have hl : (k : ℝ) * (29 * Q.vertices.card) < gSeven Q 1 := by
    rw [gSeven_second, he']
    simp only [r, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) Q.vertices.card]
  let a := max (-gSeven Q 2) 0
  let x := gSeven Q + a • axis 2
  have hx : x ∈ cubicalConeSeven := cubicalConeSeven.add_mem
    (subset_closedHull _ (hc.generator hd))
    (PointedCone.smul_mem _ (le_max_right _ _) third_axis)
  have hx0 : x 0 = gSeven Q 0 := by simp [x]
  have hx1 : x 1 = gSeven Q 1 := by simp [x]
  have hx2 : x 2 = max (gSeven Q 2) 0 := by
    simp only [x, a, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis_apply, ite_true, mul_one]
    rw [add_max, add_neg_cancel, add_zero, max_comm]
  rw [← hx1] at hl
  refine ⟨x, hx, lt_of_le_of_lt (by positivity) hl, ?_⟩
  intro j hj
  apply lt_of_le_of_lt _ hl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  fin_cases j
  · change |x 0| ≤ _
    rw [hx0, abs_of_nonneg h0, gSeven_first]
    linarith [Nat.cast_nonneg (α := ℝ) Q.vertices.card]
  · exact (hj rfl).elim
  change |x 2| ≤ _
  rw [hx2, abs_of_nonneg (le_max_right _ _)]
  exact max_le hu (by positivity)

theorem second_axis : axis 1 ∈ cubicalConeSeven :=
  ray (closed_closedHull _) second_dominates

/-- The reverse inclusion of Corollary 5.4. -/
theorem orthant_le_cubicalConeSeven : orthant ≤ cubicalConeSeven := by
  apply orthant_le_iff_axes.mpr
  intro i
  fin_cases i
  · exact Frusta.first_axis
  · exact second_axis
  exact third_axis

end Cubical.ConeSeven.AKN

end
end Papers.arxiv_2612_40165
