/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Mean square transfer between bounded overlap pairs -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

/-- Squared overlaps and their targets belong to the unit interval in each view. -/
theorem overlapPair_dist_le_one {x t : ℝ × ℝ} (hx : x.1 ∈ Icc 0 1 ∧ x.2 ∈ Icc 0 1)
    (ht : t.1 ∈ Icc 0 1 ∧ t.2 ∈ Icc 0 1) : dist x t ≤ 1 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  constructor
  · exact abs_le.mpr ⟨by linarith only [hx.1.1, ht.1.2], by linarith only [hx.1.2, ht.1.1]⟩
  · exact abs_le.mpr ⟨by linarith only [hx.2.1, ht.2.2], by linarith only [hx.2.2, ht.2.1]⟩

/-- If two estimators become arbitrarily close on events of probability tending to
one, a mean square limit transfers when both distances to the target are at most one. -/
theorem overlapPair_mean_square_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (A L : ∀ n, Ω n → ℝ × ℝ) (t : ℝ × ℝ)
    (hA : ∀ n, Measurable (A n)) (hL : ∀ n, Measurable (L n))
    (hA₁ : ∀ n z, dist (A n z) t ≤ 1) (hL₁ : ∀ n z, dist (L n z) t ≤ 1)
    (hl : Tendsto (fun n ↦ ∫ z, dist (L n z) t ^ 2 ∂P n) atTop (𝓝 0))
    (hc : ∀ δ > (0 : ℝ), ∃ G : ∀ n, Set (Ω n),
      Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0) ∧
        ∀ n z, z ∈ G n → dist (A n z) (L n z) ≤ δ) :
    Tendsto (fun n ↦ ∫ z, dist (A n z) t ^ 2 ∂P n) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G,hG,hcomp⟩ := hc (ε/8) (by positivity)
  have hreal : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top _ _)).2 hG
  have hsmall := hl.add hreal
  rw [zero_add] at hsmall
  filter_upwards [hsmall.eventually_lt_const (show 0 < ε/2 by positivity)] with n hn
  let B := toMeasurable (P n) (G n)ᶜ
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  let I := B.indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable I (P n) := (integrable_const _).indicator hB
  have intsq (f : Ω n → ℝ × ℝ) (hm : Measurable f) (hu : ∀ z, dist (f z) t ≤ 1) :
      Integrable (fun z ↦ dist (f z) t ^ 2) (P n) := by
    apply Integrable.of_bound (((hm.dist measurable_const).pow_const 2).aestronglyMeasurable) 1
    refine .of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).2 ((abs_of_nonneg dist_nonneg).trans_le (hu z))
  have hli := intsq (L n) (hL n) (hL₁ n)
  have hadd : Integrable (fun z ↦ dist (L n z) t ^ 2 + 2*(ε/8)) (P n) :=
    hli.add (integrable_const _)
  have hb : (∫ z, dist (A n z) t ^ 2 ∂P n) ≤
      ∫ z, dist (L n z) t ^ 2 + 2*(ε/8) + I z ∂P n := by
    apply integral_mono (intsq (A n) (hA n) (hA₁ n)) (hadd.add hi)
    intro z
    change dist (A n z) t ^ 2 ≤ dist (L n z) t ^ 2 + 2*(ε/8) + I z
    by_cases hz : z ∈ B
    · rw [show I z = 1 from indicator_of_mem hz _]
      have h := (sq_le_one_iff_abs_le_one _).2
        ((abs_of_nonneg dist_nonneg).trans_le (hA₁ n z))
      linarith only [h, sq_nonneg (dist (L n z) t), hε]
    · rw [show I z = 0 from indicator_of_notMem hz _, add_zero]
      have hg : z ∈ G n := not_not.mp (fun h ↦ hz (subset_toMeasurable (P n) (G n)ᶜ h))
      have hd : dist (A n z) t - dist (L n z) t ≤ ε/8 :=
        sub_le_iff_le_add.mpr ((dist_triangle _ (L n z) _).trans (add_le_add (hcomp n z hg) le_rfl))
      have hs : dist (A n z) t + dist (L n z) t ≤ 2 := by linarith only [hA₁ n z,hL₁ n z]
      have hprod := mul_le_mul hd hs (add_nonneg dist_nonneg dist_nonneg) (show 0 ≤ ε/8 by positivity)
      nlinarith only [hprod]
  rw [integral_add hadd hi, integral_add hli (integrable_const (2*(ε/8)))] at hb
  have hI : (∫ z, I z ∂P n) = (P n).real (G n)ᶜ := by
    simp [I, B, integral_indicator hB, measureReal_def]
  rw [hI, integral_const, probReal_univ, one_smul] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith only [hb, hn, hε]

end Papers.arxiv_2612_50207
