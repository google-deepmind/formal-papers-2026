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

public import Papers.sandpile_density.Foundations.PercolationErgodic
public import Papers.sandpile_density.Foundations.PercolationLocal
public import Papers.sandpile_density.Foundations.PercolationRiemannSum

/-!
# Controlling translated tests by centered cube averages

If the support of a continuous test lies in a fixed ball, all its translates
with centers of order s fit inside one cube of side O(s). This lets the
ergodic theorem for centered cubes control a weighted sum uniformly over
the permitted centers, even when the field has both signs.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall Filter Topology MeasureTheory Finset

namespace SandpileIntegration

/-- Only the test and the range of its centers enter the constant. -/
theorem eventually_abs_cube_test {d : ℕ} {φ : Space d → ℝ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : Site d → ℝ) (a : ℝ),
      Tendsto (fun n : ℕ => ((siteCube (d := d) n).card : ℝ)⁻¹ *
        ∑ x ∈ siteCube n, |f x|) atTop (𝓝 a) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) * (∑ᶠ x, f x * φ (s⁻¹ • (toEuclidean x - c)))| ≤ K * (a + δ) := by
  obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hφs.exists_bound_of_continuous hφ
  let B := |R| + |C| + 1
  have hB : 0 < B := by unfold B; positivity
  let L := |M| + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(2 * B + 3) ^ d * L, by positivity, ?_⟩
  intro f a ha δ hδ
  have hceil : Tendsto (fun s : ℝ => ⌈B * s⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hB)
  filter_upwards [hceil.eventually (ha.eventually_lt_const (lt_add_of_pos_right a hδ)),
    eventually_ge_atTop (1 : ℝ)] with s hmean hs c hc
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  set N := ⌈B * s⌉₊
  have hsupp : Function.support (fun x => f x * φ (s⁻¹ • (toEuclidean x - c))) ⊆
      (↑(siteCube (d := d) N) : Set (Site d)) := by
    intro x hx
    have hxφ : φ (s⁻¹ • (toEuclidean x - c)) ≠ 0 :=
      right_ne_zero_of_mul (show f x * φ (s⁻¹ • (toEuclidean x - c)) ≠ 0 from hx)
    have hdist := hR (subset_tsupport φ hxφ)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hs₀, inv_mul_le_iff₀ hs₀] at hdist
    refine mem_siteCube.mpr fun i => ?_
    have hcoord : |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
      simpa using PiLp.norm_apply_le (toEuclidean x) i
    have h : |(x i : ℝ)| ≤ (N : ℝ) := by
      refine hcoord.trans ((norm_le_norm_add_norm_sub' (toEuclidean x) c).trans
        ((add_le_add hc hdist).trans (le_trans ?_ (Nat.le_ceil _))))
      rw [mul_comm s R, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by unfold B; linarith [le_abs_self C, le_abs_self R]) hs₀.le
    exact_mod_cast h
  have hcard : ((siteCube (d := d) N).card : ℝ) ≤ ((2 * B + 3) * s) ^ d := by
    rw [card_siteCube]
    push_cast
    have h : (N : ℝ) < B * s + 1 := Nat.ceil_lt_add_one (mul_pos hB hs₀).le
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have havg : ∑ x ∈ siteCube N, |f x| ≤ ((siteCube (d := d) N).card : ℝ) * (a + δ) :=
    (inv_mul_lt_iff₀ (card_siteCube_pos N)).mp hmean |>.le
  have haδ : 0 ≤ a + δ :=
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans hmean.le
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp, abs_mul, Real.rpow_neg hs₀.le,
    Real.rpow_natCast, abs_of_pos (by positivity : 0 < (s ^ d)⁻¹)]
  calc
    _ ≤ (s ^ d)⁻¹ * ((∑ x ∈ siteCube N, |f x|) * L) := by
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, ← Real.norm_eq_abs (φ _)]
      exact mul_le_mul_of_nonneg_left ((hM _).trans
        ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _)
    _ ≤ (s ^ d)⁻¹ * ((((2 * B + 3) * s) ^ d * (a + δ)) * L) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (havg.trans (mul_le_mul_of_nonneg_right hcard haδ)) hL.le) (by positivity)
    _ = _ := by
      rw [mul_pow]
      field_simp

end SandpileIntegration

end

end Papers.sandpile_density
