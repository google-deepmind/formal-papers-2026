/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteSchurScalarEdge
import Mathlib.Tactic

/-! # The finite-sample scalar critical point as a function of the spectral parameter -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set

/-- The signed weights obtained by conditioning on the second view. -/
noncomputable def finiteSchurWeights {n : ℕ} (h : Fin n → ℝ) (t : ℝ) (j : Fin n) : ℝ :=
  t - h j / t

/-- The unique solution on the interval before the first pole. We use the function on
the open interval where the existence and uniqueness theorem applies. -/
noncomputable def finiteSchurCriticalPoint {n : ℕ} (p : ℕ) (h : Fin n → ℝ)
    (t : ℝ) : ℝ :=
  sInf {u : ℝ | u ∈ Ioo 0 (t / ((⨆ j, h j) - t^2)) ∧
    finiteEdgeEquation (finiteSchurWeights h t) u = (p : ℝ) / n}

/-- The selected critical point is in the open interval and solves the scalar equation. -/
theorem finiteSchurCriticalPoint_spec {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (h : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) :
    let u := finiteSchurCriticalPoint p h t
    u ∈ Ioo 0 (t / ((⨆ j, h j) - t^2)) ∧
      finiteEdgeEquation (finiteSchurWeights h t) u = (p : ℝ) / n := by
  let D := {u : ℝ | u ∈ Ioo 0 (t / ((⨆ j, h j) - t^2)) ∧
    finiteEdgeEquation (finiteSchurWeights h t) u = (p : ℝ) / n}
  obtain ⟨u, hu, huniq⟩ := (finiteSchurEdge_unique_before_pole hn hp h ht htop).1
  have hleast : IsLeast D u := ⟨hu, fun v hv ↦ (huniq v hv).ge⟩
  change sInf D ∈ D
  rwa [hleast.csInf_eq]

/-- A largest eigenvalue supplies a strictly negative weight on the open branch. -/
theorem finiteSchurWeights_exists_neg {n : ℕ} (hn : 0 < n) (h : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) : ∃ j, finiteSchurWeights h t j < 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, h j = ⨆ k, h k := exists_eq_ciSup_of_finite
  refine ⟨j, ?_⟩
  change t - h j / t < 0
  rw [hj, sub_neg, lt_div_iff₀ ht]
  simpa only [sq] using (Real.lt_sqrt ht.le).mp htop

/-- All denominators at the selected solution are positive, including those of zero weights. -/
theorem finiteSchurCriticalPoint_denominator_pos {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) (j : Fin n) :
    0 < 1 + finiteSchurCriticalPoint p h t * finiteSchurWeights h t j := by
  let u := finiteSchurCriticalPoint p h t
  have hu := (finiteSchurCriticalPoint_spec hn hp h ht htop).1
  have hsq := (Real.lt_sqrt ht.le).mp htop
  have hbound := (lt_div_iff₀ (sub_pos.mpr hsq)).mp hu.2
  have hj := le_ciSup (finite_range h).bddAbove j
  have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right hj (t^2)) hu.1.le
  calc
    0 < (t - u * (h j - t^2)) / t := div_pos (sub_pos.mpr (hle.trans_lt hbound)) ht
    _ = 1 + u * finiteSchurWeights h t j := by
      unfold finiteSchurWeights
      field_simp [ht.ne']
      ring

end Papers.arxiv_2612_50207
