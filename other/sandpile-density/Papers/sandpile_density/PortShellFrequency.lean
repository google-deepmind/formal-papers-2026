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

public import Papers.sandpile_density.PortShellWindow

/-!
# Frequencies of the excess and deficit

Each rooted type contributes its gain times its observed frequency. Since
there are finitely many rooted types, convergence for the individual counts
suffices for convergence of both total gains per unit volume.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology

namespace Sandpile.Density.Shell

private theorem weighted_gain_limit {d : ℕ} (p : unitInterval) (ω : Bond d → Bool)
    (W : ℕ → Finset (Vertex d)) (v : ℕ → ℝ)
    (hf : ∀ i : AttachmentIndex d,
      Tendsto (fun n => ((completeSites ω (W n) i).ncard : ℝ) / v n) atTop
        (𝓝 ((iidBonds (Bond d) p).real i.atOrigin)))
    (weight : AttachmentIndex d → ℕ) :
    Tendsto (fun n => ((∑ j ∈ completePlacements ω (W n), weight j.1 : ℕ) : ℝ) / v n)
      atTop (𝓝 (∑ i : AttachmentIndex d, (weight i : ℝ) *
        (iidBonds (Bond d) p).real (inducedAttachment i.root i.nonroots))) := by
  simp only [sum_completePlacements, Nat.cast_sum, Nat.cast_mul, Finset.sum_div, mul_div_assoc]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hi := hf i
  rw [i.prob_atOrigin] at hi
  exact hi.const_mul (weight i : ℝ)

/-- The excess and deficit converge to the weighted sums of the four
attachment intensities, counting only placements wholly inside the window. -/
theorem complete_gain_limits {d : ℕ} (p : unitInterval) (ω : Bond d → Bool)
    (W : ℕ → Finset (Vertex d)) (v : ℕ → ℝ)
    (hf : ∀ i : AttachmentIndex d,
      Tendsto (fun n => ((completeSites ω (W n) i).ncard : ℝ) / v n) atTop
        (𝓝 ((iidBonds (Bond d) p).real i.atOrigin))) :
    Tendsto (fun n => ((∑ j ∈ completePlacements ω (W n), j.1.excess : ℕ) : ℝ) / v n)
      atTop (𝓝 (leafIntensity d p + (2 * cornerIntensity d p + interiorIntensity d p))) ∧
    Tendsto (fun n => ((∑ j ∈ completePlacements ω (W n), j.1.deficit : ℕ) : ℝ) / v n)
      atTop (𝓝 (bareIntensity d p + (cornerIntensity d p + 2 * interiorIntensity d p))) := by
  rw [← AttachmentIndex.sum_excess_probability, ← AttachmentIndex.sum_deficit_probability]
  exact ⟨weighted_gain_limit p ω W v hf AttachmentIndex.excess,
    weighted_gain_limit p ω W v hf AttachmentIndex.deficit⟩

end Sandpile.Density.Shell

end

end Papers.sandpile_density
