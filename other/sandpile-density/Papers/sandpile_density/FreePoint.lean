module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.FreeLower
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Differentiating a measure on rational cubes

Each cube contains a ball of radius one quarter of its side length
around the point of differentiation. A ball of radius `d` times the
side length contains the cube. Dilating the inner ball by `12d` gives
a ball with three times the outer radius. This uniform comparison
places the cubes in one Vitali family for Lebesgue measure.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Metric
open scoped NNReal ENNReal

namespace SandpileIntegration

variable {d : ℕ}

private noncomputable def cubeFactor (d : ℕ) : ℝ≥0 :=
  ((12 * (d : ℝ)) ^ Module.finrank ℝ (Space d)).toNNReal

private theorem scale_ball (hd : 2 ≤ d) (x : Space d) (r : ℝ) :
    volume (closedBall x (12 * (d : ℝ) * r)) =
      (cubeFactor d : ℝ≥0∞) * volume (closedBall x r) := by
  have hp : 0 < 12 * (d : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  rw [Measure.addHaar_closedBall_mul_of_pos volume x hp r,
    Measure.addHaar_closedBall_center volume x r]
  rfl

private noncomputable def cubeFamily (hd : 2 ≤ d) :
    VitaliFamily (volume : Measure (Space d)) := by
  refine Vitali.vitaliFamily volume (fun _ => cubeFactor d) fun x => ?_
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [← scale_ball hd]
  apply measure_mono
  apply closedBall_subset_closedBall
  exact mul_le_mul_of_nonneg_right (by
    have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith) hr'.le

private theorem cube_mem_family (hd : 2 ≤ d) (x : Space d)
    {a : Fin d → ℚ} {l : ℚ} (hl : 0 < l)
    (hi : closedBall x ((l : ℝ) / 4) ⊆ rationalCube a l)
    (ho : rationalCube a l ⊆ closedBall x ((d : ℝ) * (l : ℝ))) :
    rationalCube a l ∈ (cubeFamily hd).setsAt x := by
  have hp : (0 : ℝ) < l := by exact_mod_cast hl
  have hc : IsClosed (rationalCube a l) :=
    (compact_real_box (fun i => (a i : ℝ)) (fun i => ((a i + l : ℚ) : ℝ))).1.isClosed
  have hm : x ∈ interior (rationalCube a l) :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds x (by positivity)) hi)
  refine ⟨hc, ⟨x, hm⟩, (d : ℝ) * (l : ℝ), ho, ?_⟩
  rw [show 3 * ((d : ℝ) * (l : ℝ)) = 12 * (d : ℝ) * ((l : ℝ) / 4) by ring,
    scale_ball hd]
  grw [measure_mono hi]

/-- Almost every point admits a shrinking sequence of closed cubes with rational
vertices whose ratios of mass to volume recover the Radon–Nikodym derivative. -/
theorem ae_cube_ratio (hd : 2 ≤ d) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂(volume : Measure (Space d)), ∃ (a : ℕ → Fin d → ℚ) (l : ℕ → ℚ),
      (∀ n, 0 < l n) ∧
      (∀ O : Set (Space d), IsOpen O → x ∈ O → ∀ᶠ n in atTop, rationalCube (a n) (l n) ⊆ O) ∧
      Tendsto (fun n => μ.real (rationalCube (a n) (l n)) /
        volume.real (rationalCube (a n) (l n))) atTop (𝓝 ((μ.rnDeriv volume x).toReal)) := by
  filter_upwards [(cubeFamily hd).ae_tendsto_rnDeriv μ, μ.rnDeriv_lt_top volume] with x hx hfin
  obtain ⟨a, l, hl, ht, hi, ho⟩ := rational_cube_sequence hd x
  have hs : Tendsto (fun n => rationalCube (a n) (l n)) atTop ((cubeFamily hd).filterAt x) := by
    refine (cubeFamily hd).tendsto_filterAt_iff.mpr ⟨Eventually.of_forall
      (fun n => cube_mem_family hd x (hl n) (hi n) (ho n)), ?_⟩
    intro ε hε
    have ht' := ht.const_mul (d : ℝ)
    rw [mul_zero] at ht'
    filter_upwards [ht'.eventually (gt_mem_nhds hε)] with n hn
    exact (ho n).trans (closedBall_subset_closedBall (le_of_lt hn))
  refine ⟨a, l, hl, ?_, ?_⟩
  · intro O hO hxo
    exact hs.eventually ((cubeFamily hd).eventually_filterAt_subset_of_nhds (hO.mem_nhds hxo))
  · simpa only [Function.comp_def, ENNReal.toReal_div, measureReal_def] using
      (ENNReal.tendsto_toReal hfin.ne).comp (hx.comp hs)

end SandpileIntegration

end

end Papers.sandpile_density
