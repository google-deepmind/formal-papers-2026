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

public import Papers.sandpile_density.SmoothTest
public import Papers.sandpile_density.CubeTest

/-!
# Weighted spatial averages of a percolation observable

The observable may depend on the entire collection of open bonds. For a fixed
averaging radius, shifting the field through the averaging cube changes the
pairing by little. The resulting average is close to the mean in the pairing
by cube ergodicity applied to its absolute error. All test functions and
all centers in the indicated range are covered on the same event.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Finset

namespace SandpileIntegration

variable {d : ℕ}

private theorem subtract_test_mean {φ : Space d → ℝ} (hφs : HasCompactSupport φ)
    {s : ℝ} (hs : 0 < s) (c : Space d) (f : Site d → ℝ) (a : ℝ) :
    s ^ (-(d : ℝ)) * (∑ᶠ x, (f x - a) * φ (s⁻¹ • (toEuclidean x - c))) =
      s ^ (-(d : ℝ)) * (∑ᶠ x, f x * φ (s⁻¹ • (toEuclidean x - c))) -
      a * (s ^ (-(d : ℝ)) * ∑ᶠ x, φ (s⁻¹ • (toEuclidean x - c))) := by
  obtain ⟨S, hS⟩ := exists_test_finset hφs hs c
  have he (g : Site d → ℝ) :
      (∑ᶠ x, g x * φ (s⁻¹ • (toEuclidean x - c))) =
        ∑ x ∈ S, g x * φ (s⁻¹ • (toEuclidean x - c)) :=
    finsum_eq_finsetSum_of_support_subset _ fun x hx => hS x (right_ne_zero_of_mul hx)
  rw [he (fun x => f x - a), he f, finsum_eq_finsetSum_of_support_subset _ hS]
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← mul_sum]
  ring

private theorem lattice_mean_test {φ : Space d → ℝ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) (C : ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
      |a * (s ^ (-(d : ℝ)) * ∑ᶠ x, φ (s⁻¹ • (toEuclidean x - c))) -
        a * ∫ X, φ X| ≤ ε := by
  have hp : 0 < |a| + 1 := by positivity
  filter_upwards [full_lattice_density.eventually_abs_finsum_sub_integral_le
    hφ hφs C (div_pos hε hp)] with s h
  intro c hc
  have hm := h c hc
  simp only [finsum_mem_def, Set.indicator_univ, one_mul] at hm
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_right (show |a| ≤ |a| + 1 by linarith)
    (abs_nonneg _)).trans (by rw [mul_comm]; exact (le_div_iff₀ hp).mp hm)

/-- Smoothing at a fixed radius chosen before the observations places the
pairings arbitrarily close to their deterministic limit. -/
theorem ae_smooth_test (p : unitInterval) {F : Config d → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ ω, |F ω| ≤ M) :
    ∀ᵐ ω ∂percolation d p, ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ C : ℝ, ∀ ε > 0, ∃ m : ℕ, ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) * (∑ᶠ x, cubeAverage F m (shiftConfig x ω) *
            φ (s⁻¹ • (toEuclidean x - c))) -
          (∫ η, F η ∂percolation d p) * ∫ X, φ X| ≤ ε := by
  filter_upwards [ae_cube_error p hF hM] with ω hw
  intro φ hφ hφs C ε hε
  obtain ⟨K, hK, hbound⟩ := eventually_abs_cube_test hφ hφs C
  let a := ∫ η, F η ∂percolation d p
  let δ := ε / 4 / K
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨m, hm⟩ := ((tendsto_mean_cube_error p hF hM).eventually_lt_const hδ).exists
  let g (x : Site d) := cubeAverage F m (shiftConfig x ω)
  refine ⟨m, ?_⟩
  filter_upwards [hbound (fun x => g x - a) _ (hw m) δ hδ,
    lattice_mean_test hφ hφs C a (half_pos hε), eventually_gt_atTop (0 : ℝ)] with s he hu hs
  intro c hc
  have h := he c hc
  rw [subtract_test_mean hφs hs c g a] at h
  have hδK : K * (δ + δ) = ε / 2 := by unfold δ; field_simp; ring
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (h.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hm.le δ) hK.le).trans_eq hδK))
    (hu c hc)).trans_eq (add_halves ε))

/-- Spatial ergodic theorem for a bounded measurable observable of the open
bonds. The centers may be chosen after the bonds have been observed. -/
theorem ae_spatial_observable (p : unitInterval) {F : Config d → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ ω, |F ω| ≤ M) :
    ∀ᵐ ω ∂percolation d p, ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) * (∑ᶠ x, F (shiftConfig x ω) * φ (s⁻¹ • (toEuclidean x - c))) -
          (∫ η, F η ∂percolation d p) * ∫ X, φ X| ≤ ε := by
  filter_upwards [ae_smooth_test p hF hM] with ω hw
  intro φ hφ hφs C ε hε
  obtain ⟨m, hm⟩ := hw φ hφ hφs C (ε / 2) (half_pos hε)
  filter_upwards [hm, eventually_abs_smooth_test F hM ω m hφ hφs C (half_pos hε)]
    with s h₁ h₂ c hc
  have hh := h₂ c hc
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add hh (h₁ c hc)).trans_eq (add_halves ε))

/-- The event at the origin need only be measurable. In particular, its
definition may require an open path to infinity. -/
theorem ae_spatial_event (p : unitInterval) {A : Set (Config d)} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂percolation d p, ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) * (∑ᶠ x, A.indicator (fun _ => (1 : ℝ)) (shiftConfig x ω) *
            φ (s⁻¹ • (toEuclidean x - c))) -
          (percolation d p).real A * ∫ X, φ X| ≤ ε := by
  have hM : ∀ ω, |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
    intro ω
    by_cases hw : ω ∈ A <;> simp [hw]
  simpa only [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] using
    ae_spatial_observable p (measurable_const.indicator hA) hM

end SandpileIntegration

end

end Papers.sandpile_density
