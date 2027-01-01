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

public import Papers.sandpile_density.ShiftTest
public import Papers.sandpile_density.SpatialErgodic

/-! # Averaging the field over a fixed cube

The same scale threshold works for every translation in the cube. The
compact support of the test makes the interchange of the two sums finite.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Finset

namespace SandpileIntegration

theorem eventually_abs_smooth_test {d : ℕ} (F : Config d → ℝ) {M : ℝ} (hM : ∀ ω, |F ω| ≤ M)
    (ω : Config d) (m : ℕ) {φ : Space d → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
      |s ^ (-(d : ℝ)) * (∑ᶠ x, cubeAverage F m (shiftConfig x ω) * φ (s⁻¹ • (toEuclidean x - c))) -
        s ^ (-(d : ℝ)) * (∑ᶠ x, F (shiftConfig x ω) * φ (s⁻¹ • (toEuclidean x - c)))| ≤ ε := by
  let f (x : Site d) := F (shiftConfig x ω)
  let A (s : ℝ) (c : Space d) (g : Site d → ℝ) :=
    s ^ (-(d : ℝ)) * ∑ᶠ x, g x * φ (s⁻¹ • (toEuclidean x - c))
  let Q : Finset (Site d) := siteCube m
  have hall : ∀ᶠ s : ℝ in atTop, ∀ y ∈ Q, ∀ c : Space d, ‖c‖ ≤ C * s →
      |A s c (fun x => f (x + y)) - A s c f| ≤ ε :=
    (eventually_all_finset Q).mpr fun y _ =>
      eventually_abs_shift_test f (fun x => hM (shiftConfig x ω)) y hφ hφs C hε
  filter_upwards [hall, eventually_gt_atTop (0 : ℝ)] with s hst hs
  intro c hc
  obtain ⟨S,hS⟩ := exists_test_finset hφs hs c
  let u (x : Site d) := φ (s⁻¹ • (toEuclidean x - c))
  have ha (g : Site d → ℝ) : A s c g = s ^ (-(d : ℝ)) * ∑ x ∈ S, g x * u x := by
    unfold A
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
    exact fun x hx => hS x (right_ne_zero_of_mul hx)
  let B (y : Site d) := A s c (fun x => f (x + y))
  have hcube (x : Site d) :
      cubeAverage F m (shiftConfig x ω) = (Q.card : ℝ)⁻¹ * ∑ y ∈ Q, f (x + y) := by
    unfold cubeAverage
    congr 1
    exact sum_congr rfl fun y _ => by rw [shiftConfig_shiftConfig, add_comm]
  have havg : A s c (fun x => cubeAverage F m (shiftConfig x ω)) =
      (Q.card : ℝ)⁻¹ * ∑ y ∈ Q, B y := by
    unfold B
    simp_rw [ha, hcube, mul_assoc (Q.card : ℝ)⁻¹, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum, mul_left_comm]
  change |A s c (fun x => cubeAverage F m (shiftConfig x ω)) - A s c f| ≤ ε
  have hpos : 0 < (Q.card : ℝ) := card_siteCube_pos m
  have he : (Q.card : ℝ)⁻¹ * ∑ y ∈ Q, (B y - A s c f) =
      (Q.card : ℝ)⁻¹ * (∑ y ∈ Q, B y) - A s c f := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hpos.ne']
  rw [havg, ← he, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := Q) fun y hy => hst y hy c hc)

end SandpileIntegration

end

end Papers.sandpile_density
