/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeTruncationBandwidth
import Mathlib.Tactic

/-! # Polynomial bandwidths for Appendix C -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Asymptotics
open scoped Topology

private theorem powerRatio_tendsto_zero {b κ c : ℝ} (hb : b < -κ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^b / (c*(n : ℝ)^(-κ))) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop).div_const c
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (n : ℝ)^(-(-κ-b)) / c = (n : ℝ)^b / (c*(n : ℝ)^(-κ))
  rw [show -(-κ-b) = b-(-κ) by ring, Real.rpow_sub (Nat.cast_pos.mpr hn)]
  ring

/-- For a positive constant times a power with exponent between −2/3 and zero,
the bandwidth exceeds the edge scale and makes the additive count error negligible
for every ε < 1−κ. It also satisfies the logarithmic growth bound. -/
theorem powerEdgeBandwidth {c κ R₀ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hκ₂ : κ < 2/3)
    (hR₀ : 0 < R₀) :
    let η := fun n : ℕ ↦ c*(n : ℝ)^(-κ)
    (∀ᶠ n in atTop, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0) ∧
      (∀ ε : ℝ, ε < 1-κ → Tendsto (fun n : ℕ ↦ (n : ℝ)^(ε-1) / η n) atTop (𝓝 0)) ∧
      (∀ᶠ n : ℕ in atTop, (n : ℝ)^(-1+(1/3:ℝ)) ≤ η n) ∧
      (fun n : ℕ ↦ Real.log (1 / η n)) =O[atTop] (fun n : ℕ ↦ Real.log n) ∧
      (∀ᶠ n in atTop, η n ≤ R₀) := by
  intro η
  have hpos : ∀ᶠ n in atTop, 0 < η n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hlim : Tendsto η atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)^(-κ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop
    simpa only [η, mul_zero] using hn.const_mul c
  have hband : Tendsto (fun n : ℕ ↦ (n : ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0) :=
    powerRatio_tendsto_zero (neg_lt_neg hκ₂)
  have hrem (ε : ℝ) (hε : ε < 1-κ) :
      Tendsto (fun n : ℕ ↦ (n:ℝ)^(ε-1) / η n) atTop (𝓝 0) :=
    powerRatio_tendsto_zero (by linarith)
  have cert : EdgeTruncationBandwidth η (1/8) :=
    ⟨by norm_num, hpos, hlim, hband, hrem _ (by linarith)⟩
  obtain ⟨hscale, hlog⟩ := cert.scale_and_log
  exact ⟨hpos, hlim, hband, hrem, hscale, hlog, (hlim.eventually_lt_const hR₀).mono
    fun _ h ↦ h.le⟩

/-- A power bandwidth satisfies the bandwidth assumptions for Gaussian edge truncation. -/
theorem EdgeTruncationBandwidth.power {c κ ε : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hκ₂ : κ < 2/3) (hε : 0 < ε) (hεκ : ε < 1-κ) :
    EdgeTruncationBandwidth (fun n : ℕ ↦ c*(n:ℝ)^(-κ)) ε := by
  obtain ⟨hpos, hlim, hband, hrem, _⟩ := powerEdgeBandwidth hc hκ hκ₂ zero_lt_one
  exact ⟨hε, hpos, hlim, hband, hrem ε hεκ⟩

end Papers.arxiv_2612_50207
