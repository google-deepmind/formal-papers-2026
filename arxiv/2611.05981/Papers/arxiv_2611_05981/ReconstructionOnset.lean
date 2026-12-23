module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.ReconstructionAbove

/-!
# Theorem 1.2, reconstruction onset
-/

namespace Papers.arxiv_2611_05981.Reconstruction

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw LocalLaw

open Filter
open scoped Topology

open SoftField

variable {k : ℕ} {ε : ℝ}

/-- Satisfiable with high probability and reconstructible. -/
@[expose] def reconstructible (k : ℕ) : Set ℝ :=
  {α | 0 ≤ α ∧ Tendsto (unsat k α) atTop (𝓝 0) ∧ 0 < R k α}

/-- First onset of reconstruction among densities with high probability of
satisfiability. No monotonicity in density is built into this definition. -/
@[expose] def clustering (k : ℕ) := sInf (reconstructible k)

theorem onset_bounds (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (reconstructible k).Nonempty ∧
      Connectivity.endpoint k ≤ clustering k ∧ clustering k ≤ line k ε := by
  filter_upwards [non_reconstruction, reconstruction he, line_range ε] with k hl hu hr
  have h := hu _ le_rfl hr.2
  have hx : line k ε ∈ reconstructible k := ⟨hr.1, h.1, h.2.1⟩
  have hs : (reconstructible k).Nonempty := ⟨_, hx⟩
  have hb : Connectivity.endpoint k ∈ lowerBounds (reconstructible k) := by
    intro α hα
    by_contra! h'
    exact hα.2.2.ne' (hl α hα.1 h'.le).2
  exact ⟨hs, le_csInf hs hb, csInf_le ⟨_, hb⟩ hx⟩

/-- The remainder on the scale of the additive constant. -/
@[expose] def offset (k : ℕ) := (k : ℝ) * clustering k / 2 ^ k - center k

theorem offset_zero : Tendsto offset atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [eventually_ge_atTop 3, onset_bounds (half_pos he),
    margin_zero.eventually (gt_mem_nhds he)] with k hk h hm
  have hp : 0 < k := by omega
  have hl := h.2.1
  rw [endpoint_eq hk, line_iff hp] at hl
  have hu := (le_line hp).mp h.2.2
  change margin k < ε at hm
  rw [Real.dist_eq, sub_zero, offset, abs_lt]
  constructor <;> linarith

theorem clustering_asymptotic :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      clustering k = (2 : ℝ) ^ k / k * (log k + log (log k) + gammaStar + e k) := by
  refine ⟨offset, offset_zero, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hp : 0 < (k : ℝ) := by positivity
  rw [offset, center, add_sub_cancel]
  field_simp

/-- Theorem 1.2. The first limit is over the formula size with the stated floor
convention. The radius limit exists by `radius_limit`. The final conjunct uses
the infimum of densities with high-probability satisfiability and positive R. -/
theorem reconstruction_onset :
    (∀ᶠ k : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ Connectivity.endpoint k →
      Tendsto (unsat k α) atTop (𝓝 0) ∧ R k α = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ α : ℝ,
      (2 : ℝ) ^ k / k * (log k + log (log k) + gammaStar + ε) ≤ α → α ≤ countDensity k →
      Tendsto (unsat k α) atTop (𝓝 0) ∧ 0 < R k α ∧ 1 / 4 - risk k ≤ R k α ∧
        ∀ r : ℕ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
          ∀ n, 0 ≤ e n ∧ predictionError k α r n ≤ 1 / (k * log k) + e n) ∧
    (∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      clustering k = (2 : ℝ) ^ k / k * (log k + log (log k) + gammaStar + e k)) := by
  refine ⟨non_reconstruction, fun ε he ↦ ?_, clustering_asymptotic⟩
  filter_upwards [reconstruction he] with k hk α hl hu
  obtain ⟨hs, hp, hg, ht⟩ := hk α hl hu
  exact ⟨hs, hp, hg, fun r ↦ error_remainder (ht r)⟩

end

end

end Papers.arxiv_2611_05981.Reconstruction
