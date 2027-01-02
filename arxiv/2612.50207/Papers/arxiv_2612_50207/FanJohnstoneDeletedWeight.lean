/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeMaximum
public import Papers.arxiv_2612_50207.FiniteShiftedEdgeDerivative
import Mathlib.Tactic

/-! # Effect of removing the constant direction from the signed scalar edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set

/-- Replacing one signed weight by zero subtracts exactly its individual contribution to the
inverse Stieltjes transform, with the original divisor. -/
theorem finiteEdgeMap_sub_update_zero {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) (j : Fin n) (u : ℝ) :
    finiteEdgeMap γ r u - finiteEdgeMap γ (Function.update r j 0) u =
      (n : ℝ)⁻¹ * (r j / (1 + u * r j)) := by
  let r' := Function.update r j 0
  have hs : (∑ i, (r i / (1 + u * r i) - r' i / (1 + u * r' i))) =
      r j / (1 + u * r j) := by
    rw [Finset.sum_eq_single j]
    · simp [r']
    · intro i _ hij
      simp [r', Function.update_of_ne hij]
    · simp
  rw [Finset.sum_sub_distrib] at hs
  change (-γ / u + _ * _) - (-γ / u + _ * ∑ i, r' i / (1 + u * r' i)) = _
  linear_combination (n : ℝ)⁻¹ * hs

/-- At a fixed positive level, setting the hat eigenvalue on one coordinate to `t²` represents
deleting the signed weight on that coordinate. -/
theorem finiteSchurWeights_update_sq {n : ℕ} (h : Fin n → ℝ) (j : Fin n) {t : ℝ} (ht : 0 < t) :
    finiteSchurWeights (Function.update h j (t^2)) t =
      Function.update (finiteSchurWeights h t) j 0 := by
  funext i
  by_cases hij : i = j
  · subst i
    simp [finiteSchurWeights, sq, ht.ne']
  · simp [finiteSchurWeights, Function.update_of_ne hij]

/-- A coordinate strictly below the largest eigenvalue can be increased up to that eigenvalue
without changing the maximum. -/
theorem finiteSpectrumMax_update_eq {n : ℕ} (h : Fin n → ℝ) (j : Fin n) {a : ℝ}
    (hja : h j ≤ a) (ha : a ≤ ⨆ i, h i) : (⨆ i, Function.update h j a i) = ⨆ i, h i := by
  let _ : Nonempty (Fin n) := ⟨j⟩
  apply le_antisymm
  · apply ciSup_le
    intro i
    by_cases hij : i = j
    · simpa [hij] using ha
    · simpa [Function.update_of_ne hij] using le_ciSup (finite_range h).bddAbove i
  · apply ciSup_le
    intro i
    apply le_trans _ (le_ciSup (finite_range (Function.update h j a)).bddAbove i)
    by_cases hij : i = j
    · simpa [hij] using hja
    · simp [Function.update_of_ne hij]

/-- On the branch before the first pole, removing the positive signed weight carried by a
zero hat eigenvalue decreases the finite shifted edge by at most `t/n`. The two maxima
may occur at different critical points. -/
theorem finiteShiftedEdge_delete_zero_mode {n p : ℕ} (hp : 0 < p) (x : ℝ)
    (h : Fin n → ℝ) (j : Fin n) (hj : h j = 0) {t : ℝ} (ht : 0 < t)
    (htop : t < Real.sqrt (⨆ i, h i)) :
    let h' := Function.update h j (t^2)
    0 ≤ finiteShiftedEdge p x h t - finiteShiftedEdge p x h' t ∧
      finiteShiftedEdge p x h t - finiteShiftedEdge p x h' t ≤ t/n := by
  intro h'
  have hsq := (Real.lt_sqrt ht.le).mp htop
  have hmax : (⨆ i, h' i) = ⨆ i, h i :=
    finiteSpectrumMax_update_eq h j (hj ▸ sq_nonneg t) hsq.le
  have htop' : t < Real.sqrt (⨆ i, h' i) := by rwa [hmax]
  let u := finiteSchurCriticalPoint p h t
  let v := finiteSchurCriticalPoint p h' t
  have hu : u ∈ Set.Ioo 0 (t / ((⨆ i, h i) - t^2)) :=
    (finiteSchurCriticalPoint_spec j.pos hp h ht htop).1
  have hv : v ∈ Set.Ioo 0 (t / ((⨆ i, h' i) - t^2)) :=
    (finiteSchurCriticalPoint_spec j.pos hp h' ht htop').1
  have hvmax := finiteEdgeMap_le_at_criticalPoint j.pos hp h ht htop (v := v)
    (by simpa only [hmax] using hv)
  have humax := finiteEdgeMap_le_at_criticalPoint j.pos hp h' ht htop' (v := u)
    (by simpa only [hmax] using hu)
  let z (k : Fin n → ℝ) (w : ℝ) := finiteEdgeMap ((p : ℝ)/n) (finiteSchurWeights k t) w
  have hd (w : ℝ) : z h w - z h' w = (n : ℝ)⁻¹ * (t / (1 + w*t)) := by
    dsimp only [z, h']
    rw [finiteSchurWeights_update_sq h j ht, finiteEdgeMap_sub_update_zero]
    simp [finiteSchurWeights, hj]
  have hzv : 0 ≤ z h v - z h' v := by
    rw [hd]
    exact mul_nonneg (by positivity) (div_nonneg ht.le (by linarith [mul_pos hv.1 ht]))
  have hzu : z h u - z h' u ≤ t/n := by
    rw [hd, show t / (n : ℝ) = (n : ℝ)⁻¹ * t by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_iff₀ (by linarith [mul_pos hu.1 ht] : 0 < 1 + u*t)).mpr
    nlinarith [mul_nonneg ht.le (mul_pos hu.1 ht).le]
  change z h v ≤ z h u at hvmax
  change z h' u ≤ z h' v at humax
  change 0 ≤ t*x + z h u - (t*x + z h' v) ∧ t*x + z h u - (t*x + z h' v) ≤ t/n
  constructor <;> linarith

end Papers.arxiv_2612_50207
