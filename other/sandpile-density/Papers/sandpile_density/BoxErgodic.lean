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

public import Papers.sandpile_density.ErgodicTest
public import Papers.sandpile_density.CountTest
public import Papers.sandpile_density.BoxCutoffs
public import Papers.sandpile_density.RealBox

/-!
# Spatial averages over translated windows

Averages against continuous tests give the same conclusion for indicators
of compact sets with null boundary. The almost sure event is independent
of the window, so the box endpoints need not be rational.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

variable {d : ℕ}

/-- A bounded nonnegative observable averaged over a moving window. -/
theorem ae_window_observable (p : unitInterval) {F : Config d → ℝ}
    (hF : Measurable F) {M : ℝ} (h0 : ∀ ω, 0 ≤ F ω) (hM : ∀ ω, F ω ≤ M) :
    ∀ᵐ ω ∂percolation d p, ∀ J : Set (Space d), IsCompact J → volume (frontier J) = 0 →
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) * (∑ᶠ x, F (shiftConfig x ω) *
          J.indicator (fun _ => (1 : ℝ)) (s⁻¹ • (toEuclidean x - c))) -
          (∫ η, F η ∂percolation d p) * volume.real J| ≤ ε := by
  have hM' : ∀ ω, |F ω| ≤ M := fun ω => (abs_of_nonneg (h0 ω)).trans_le (hM ω)
  filter_upwards [ae_spatial_observable p hF hM'] with ω hw
  intro J hJ hb C ε hε
  let a := ∫ η, F η ∂percolation d p
  have ha : 0 ≤ a := integral_nonneg h0
  let δ := ε / (a + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδa : δ + a * δ = ε := by
    change ε / (a + 1) + a * (ε / (a + 1)) = ε
    field_simp
    ring
  obtain ⟨f, g, hf, hfs, hg, hgs, hlo, hhi, hfi, hgi⟩ := box_cutoffs hJ hb hδ
  filter_upwards [hw f hf hfs C δ hδ, hw g hg hgs C δ hδ,
    eventually_gt_atTop (0 : ℝ)] with s h₁ h₂ hs c hc
  let w (x : Site d) := F (shiftConfig x ω)
  have hw0 : ∀ x, 0 ≤ w x := fun x => h0 (shiftConfig x ω)
  have hl := nonneg_test_mono w hw0 hfs (compact_support_indic hJ) hlo hs c
  have hu := nonneg_test_mono w hw0 (compact_support_indic hJ) hgs hhi hs c
  have vl := (abs_le.mp (h₁ c hc)).1
  have vu := (abs_le.mp (h₂ c hc)).2
  have il := mul_le_mul_of_nonneg_left hfi ha
  have iu := mul_le_mul_of_nonneg_left hgi ha
  unfold w at hl hu
  unfold a at hδa il iu
  exact abs_le.mpr ⟨by linarith only [hl, vl, il, hδa], by linarith only [hu, vu, iu, hδa]⟩

/-- Count sites where a translated event occurs. No hypothesis of local
dependence is used. -/
theorem ae_window_count (p : unitInterval) {A : Set (Config d)} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂percolation d p, ∀ J : Set (Space d), IsCompact J → volume (frontier J) = 0 →
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) *
          ({x : Site d | shiftConfig x ω ∈ A ∧ s⁻¹ • (toEuclidean x - c) ∈ J}.ncard : ℝ) -
          (percolation d p).real A * volume.real J| ≤ ε := by
  let F := A.indicator (fun _ => (1 : ℝ))
  have h₀ : ∀ ω, 0 ≤ F ω := fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have h₁ : ∀ ω, F ω ≤ 1 := by intro ω; by_cases h : ω ∈ A <;> simp [F, h]
  filter_upwards [ae_window_observable p (measurable_const.indicator hA) h₀ h₁] with ω hw
  intro J hJ hb C ε hε
  filter_upwards [hw J hJ hb C ε hε, eventually_gt_atTop (0 : ℝ)] with s h hs c hc
  have hh := h c hc
  rw [event_count_test A ω hJ hs c, integral_indicator hA, setIntegral_const,
    smul_eq_mul, mul_one] at hh
  exact hh

/-- Every closed axis-parallel box, with one event for all endpoints. -/
theorem ae_box_count (p : unitInterval) {A : Set (Config d)} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂percolation d p, ∀ a b : Fin d → ℝ,
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) * ({x : Site d | shiftConfig x ω ∈ A ∧
          ∀ i, a i ≤ (s⁻¹ • (toEuclidean x - c)) i ∧
            (s⁻¹ • (toEuclidean x - c)) i ≤ b i}.ncard : ℝ) -
          (percolation d p).real A * ∏ i, max (b i - a i) 0| ≤ ε := by
  filter_upwards [ae_window_count p hA] with ω hw
  intro a b
  obtain ⟨hc, hb⟩ := compact_real_box a b
  have h := hw _ hc hb
  rw [volume_real_box] at h
  exact h

end SandpileIntegration

end

end Papers.sandpile_density
