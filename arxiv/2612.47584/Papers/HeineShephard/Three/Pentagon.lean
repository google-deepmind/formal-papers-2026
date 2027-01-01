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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.HeineShephard.Three.Box
public import Papers.HeineShephard.Three.Kernel

/-!
# The regular pentagon on pp. 10–11

The matrix with entries 1 − pᵢ · pⱼ for the vertices on the unit circle
has exactly one positive eigenvalue. Yet even before imposing the order or
the scalar mean condition, the bounds on the Gram columns are impossible.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Planar.Pentagon

open Finset Matrix Real

/-- Polar angles at the five vertices, measured from the first vertex. -/
def angle (i : Fin 5) : ℝ := i.val * (2 * π / 5)

/-- The entries are one minus the dot product of two unit vertices. -/
def matrix : Mat 5 := Matrix.of fun i j => 1 - cos (angle i - angle j)

theorem entries (i j : Fin 5) :
    matrix i j = 1 - (cos (angle i) * cos (angle j) + sin (angle i) * sin (angle j)) := by
  simp [matrix, Real.cos_sub]

private theorem symm : matrix.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [entries, entries, mul_comm (cos _), mul_comm (sin _)]

private theorem nonnegative : Nonnegative matrix :=
  fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)

private theorem diagonal (i) : matrix i i = 0 := by simp [matrix]

private theorem indexOne : IndexOne matrix := by
  refine ⟨∑ i : Fin 5, LinearMap.proj i, fun x hx => ?_⟩
  have hs : ∑ i, x i = 0 := by simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using hx
  let c := ∑ i, x i * cos (angle i)
  let s := ∑ i, x i * sin (angle i)
  have he : matrix.toBilin'Aux x x = (∑ i, x i) ^ 2 - c ^ 2 - s ^ 2 := by
    rw [pairing_sum]
    simp only [c, s, sq, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [entries]
    ring
  rw [he, hs]
  linarith only [sq_nonneg c, sq_nonneg s]

private def side : ℝ := (5 - √5) / 4
private def diagonalValue : ℝ := (5 + √5) / 4

private theorem side_entry (i j : Fin 5)
    (h : j.val = i.val + 1 ∨ i.val = j.val + 4) : matrix i j = side := by
  have he : cos (angle i - angle j) = cos (2 * (π / 5)) := by
    rcases h with h | h
    · have h' : (j.val : ℝ) = i.val + 1 := by exact_mod_cast h
      rw [show angle i - angle j = -(2 * (π / 5)) by unfold angle; rw [h']; ring, cos_neg]
    · have h' : (i.val : ℝ) = j.val + 4 := by exact_mod_cast h
      rw [show angle i - angle j = -(2 * (π / 5)) + 2 * π by unfold angle; rw [h']; ring,
        cos_add_two_pi, cos_neg]
  simp only [matrix, Matrix.of_apply, he, cos_two_mul, cos_pi_div_five, side]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem diagonal_entry (i j : Fin 5)
    (h : j.val = i.val + 2 ∨ i.val = j.val + 3) : matrix i j = diagonalValue := by
  have he : cos (angle i - angle j) = -cos (π / 5) := by
    rcases h with h | h
    · have h' : (j.val : ℝ) = i.val + 2 := by exact_mod_cast h
      rw [show angle i - angle j = -(π - π / 5) by unfold angle; rw [h']; ring,
        cos_neg, cos_pi_sub]
    · have h' : (i.val : ℝ) = j.val + 3 := by exact_mod_cast h
      rw [show angle i - angle j = π / 5 + π by unfold angle; rw [h']; ring,
        cos_add_pi]
  simp only [matrix, Matrix.of_apply, he, cos_pi_div_five, diagonalValue]
  ring

private theorem side_pos : 0 < side := by
  unfold side
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The diagonal entry between nonadjacent vertices divided by the entry
between adjacent vertices is (3 + √5)/2. -/
theorem ratio : matrix 0 2 / matrix 0 1 = (3 + √5) / 2 := by
  rw [diagonal_entry _ _ (by decide), side_entry _ _ (by decide), div_eq_iff side_pos.ne']
  unfold side diagonalValue
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The pentagon passes the index test. -/
theorem positive_count :
    ∃ h : matrix.IsHermitian, (univ.filter fun i => 0 < h.eigenvalues i).card = 1 := by
  apply indexOne.spectral_count symm
  apply nonnegative.total_pos
  intro he
  have hp : 0 < matrix 0 1 := by rw [side_entry _ _ (by decide)]; exact side_pos
  rw [he] at hp
  exact lt_irrefl (0 : ℝ) hp

/-- The box constraints cannot hold, even when both ordering and the
mean condition are omitted. Summing the five homogeneous triangle
inequalities avoids dividing by any of the row scales. -/
theorem no_bounded_gram {k : ℕ} (m : Vec 5) (h : Vec k) (v : Fin k → Vec 5) :
    ¬BoundedGram matrix m h v := by
  intro hb
  have hm := hb.1
  have hpos : 0 < m 0 := by
    rcases (hm 0).eq_or_lt with hz | hp
    · have he (t) : v t 0 = 0 := by
        rcases hb.extreme (diagonal 0) t with he | he <;> simp [he, ← hz]
      have h := hb.2.2.2.2 0 1
      rw [side_entry _ _ (by decide), ← hz] at h
      simp only [he, zero_mul, sum_const_zero, sub_zero] at h
      linarith only [h, side_pos]
    · exact hp
  have hsum : 0 < m 0 + m 1 + m 2 + m 3 + m 4 := by
    linarith only [hpos, hm 1, hm 2, hm 3, hm 4]
  have hratio : 2 * side < diagonalValue := by
    unfold side diagonalValue
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have htri (i j k : Fin 5)
      (hij : j.val = i.val + 1 ∨ i.val = j.val + 4)
      (hjk : k.val = j.val + 1 ∨ j.val = k.val + 4)
      (hik : k.val = i.val + 2 ∨ i.val = k.val + 3) :
      diagonalValue * m j ≤ side * m k + side * m i := by
    have hu := hb.triangle i k j (diagonal j)
    rwa [side_entry i j hij, side_entry j k hjk, diagonal_entry i k hik] at hu
  linarith only [mul_pos (sub_pos.mpr hratio) hsum,
    htri 4 0 1 (by decide) (by decide) (by decide),
    htri 0 1 2 (by decide) (by decide) (by decide),
    htri 1 2 3 (by decide) (by decide) (by decide),
    htri 2 3 4 (by decide) (by decide) (by decide),
    htri 3 4 0 (by decide) (by decide) (by decide)]

theorem not_realizable : ¬IsMixedArea matrix := by
  intro h
  obtain ⟨_, m, w, v, _, hm, hw, _, _, hs, hb, _, hg, _⟩ :=
    (ordered_gram_criterion (by decide) symm).mp h
  exact no_bounded_gram m w v ⟨hm, hw, hs, hb, hg⟩

end Papers.HeineShephard.Planar.Pentagon

end

end
