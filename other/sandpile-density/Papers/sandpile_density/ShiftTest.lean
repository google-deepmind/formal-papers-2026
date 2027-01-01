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

public import Papers.sandpile_density.Foundations.PercolationRiemannSum

/-! # A fixed translation of the sampled field

Reindex the lattice to move the translation from the field to the test.
Both copies of the test vanish outside the same ball of radius proportional
to the scale. Uniform continuity then gives a bound for every allowed center.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall Filter Topology MeasureTheory

namespace SandpileIntegration

theorem eventually_abs_shift_test {d : ℕ} (f : Site d → ℝ) {M : ℝ} (hf : ∀ x, |f x| ≤ M)
    (y : Site d) {φ : Space d → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
      |s ^ (-(d : ℝ)) * (∑ᶠ x, f (x + y) * φ (s⁻¹ • (toEuclidean x - c))) -
        s ^ (-(d : ℝ)) * (∑ᶠ x, f x * φ (s⁻¹ • (toEuclidean x - c)))| ≤ ε := by
  obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  let K := |R| + |C| + 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  let η := ε / ((M + 1) * (2 * K + 3) ^ d)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (hφs.uniformContinuous_of_continuous hφ) η hη
  let Y := toEuclidean y
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ‖Y‖,
    eventually_gt_atTop (‖Y‖ / δ)] with s hs hY hYs
  intro c hc
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let u (b : Space d) (x : Site d) := φ (s⁻¹ • (toEuclidean x - b))
  have hsupp (b : Space d) (hb : ‖b‖ ≤ (|C| + 1) * s) (x : Site d) (hx : u b x ≠ 0) :
      dist (toEuclidean x) (toEuclidean (0 : Site d)) ≤ K * s := by
    have hh := hR (subset_tsupport φ (show φ (s⁻¹ • (toEuclidean x - b)) ≠ 0 from hx))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hs₀, inv_mul_le_iff₀ hs₀] at hh
    rw [toEuclidean_zero, dist_zero_right]
    unfold K
    have hr := mul_le_mul_of_nonneg_left (le_abs_self R) hs₀.le
    linarith [norm_sub_norm_le (toEuclidean x) b]
  have hc' : ‖c‖ ≤ |C| * s := hc.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hs₀.le)
  let g (x : Site d) := if u (c + Y) x = 0 ∧ u c x = 0 then 0 else f x
  have hg (x : Site d) : |g x| ≤ M + 1 := by
    unfold g
    split_ifs
    · simpa using (by linarith : 0 ≤ M + 1)
    · exact (hf x).trans (by linarith)
  have hgs (x : Site d) (hx : g x ≠ 0) :
      dist (toEuclidean x) (toEuclidean (0 : Site d)) ≤ K * s := by
    by_cases h : u (c + Y) x = 0
    · exact hsupp c (by linarith) x (fun h' => hx (by simp [g, h, h']))
    · exact hsupp (c + Y) (by linarith [norm_add_le c Y]) x h
  have hv (x : Site d) (_ : g x ≠ 0) : |u (c + Y) x - u c x| ≤ η := by
    rw [← Real.dist_eq]
    refine (hu ?_).le
    rw [dist_eq_norm, ← smul_sub,
      show toEuclidean x - (c + Y) - (toEuclidean x - c) = -Y by abel,
      norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos hs₀, inv_mul_lt_iff₀ hs₀]
    exact (div_lt_iff₀ hδ).mp hYs
  have hshift : (∑ᶠ x, f (x + y) * u c x) = ∑ᶠ x, f x * u (c + Y) x := by
    let G (x : Site d) := f x * u (c + Y) x
    have h : (∑ᶠ x, G ((Equiv.addRight y) x)) = ∑ᶠ x, G x :=
      finsum_comp_equiv (Equiv.addRight y)
    change (∑ᶠ x, G (x + y)) = ∑ᶠ x, G x at h
    simpa only [G, u, Y, toEuclidean_add, add_sub_add_right_eq_sub] using h
  have he₁ : (fun x => f x * u (c + Y) x) = (fun x => g x * u (c + Y) x) := by
    funext x
    unfold g
    split_ifs with h
    · simp [h.1]
    · rfl
  have he₂ : (fun x => f x * u c x) = (fun x => g x * u c x) := by
    funext x
    unfold g
    split_ifs with h
    · simp [h.2]
    · rfl
  change |s ^ (-(d : ℝ)) * (∑ᶠ x, f (x + y) * u c x) -
    s ^ (-(d : ℝ)) * (∑ᶠ x, f x * u c x)| ≤ ε
  rw [hshift, he₁, he₂, Real.rpow_neg hs₀.le, Real.rpow_natCast, ← inv_pow]
  refine (abs_inv_pow_mul_finsum_sub_le hs hK hη.le hg hgs hv).trans ?_
  unfold η
  rw [mul_div_cancel₀ _ (by positivity)]

end SandpileIntegration

end

end Papers.sandpile_density
