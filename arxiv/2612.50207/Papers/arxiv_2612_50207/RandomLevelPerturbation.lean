/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # Convergence in probability at a random evaluation point -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory
open scoped Topology

/-- A local perturbation bound transfers the fixed-level limit to a random level.
The displacement and the fixed-level error may be computed from the same observations. -/
theorem randomLevelPerturbation_tendsToZero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) {E E₀ Z : ∀ n, Ω n → ℝ} {η : ℕ → ℝ} {g M : ℝ}
    (hg : 0 < g) (hM : 0 ≤ M) (hη : Tendsto η atTop (𝓝 0))
    (hfixed : TendsToZeroInProbability P E₀) (hZ : TendsToZeroInProbability P Z)
    (hcompare : ∀ᶠ n in atTop, ∀ ω, |Z n ω| ≤ g →
      |E n ω| ≤ |E₀ n ω| + M * (η n ^ 2 / g ^ 3 + |Z n ω| / g ^ 2)) :
    TendsToZeroInProbability P E := by
  intro ε hε
  let L := M / g^2
  have hL : 0 ≤ L := div_nonneg hM (sq_nonneg g)
  let δ := min g (ε / (3*(1+L)))
  have hden : 0 < 3*(1+L) := by linarith
  have hδ : 0 < δ := lt_min hg (div_pos hε hden)
  have hscale : Tendsto (fun n ↦ M*(η n^2/g^3)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul ((hη.pow 2).div_const (g^3))
  have hthird : 0 < ε/3 := by linarith
  have htail := (hfixed (ε/3) hthird).add (hZ δ hδ)
  rw [zero_add] at htail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hcompare, hscale.eventually_lt_const hthird] with n hc hs
  apply (measure_mono (t := {ω : Ω n | ε/3 ≤ |E₀ n ω|} ∪ {ω : Ω n | δ ≤ |Z n ω|}) ?_).trans
    (measure_union_le _ _)
  intro ω hω
  change ε ≤ |E n ω| at hω
  change ε/3 ≤ |E₀ n ω| ∨ δ ≤ |Z n ω|
  by_contra! h
  have hgω := h.2.trans_le (min_le_left _ _)
  have hδω := (lt_div_iff₀ hden).mp (h.2.trans_le (min_le_right _ _))
  have hZω : |Z n ω| * L < ε/3 := by nlinarith only [hδω, abs_nonneg (Z n ω)]
  have hsplit : M*(η n^2/g^3 + |Z n ω| / g^2) = M*(η n^2/g^3) + |Z n ω| * L := by
    dsimp [L]; ring
  have hE := hc ω hgω.le
  rw [hsplit] at hE
  linarith only [hω, hE, hs, hZω, h.1]

end Papers.arxiv_2612_50207
