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

public import Papers.sandpile_density.BallBulk
public import Papers.sandpile_density.BallTotals
public import Papers.sandpile_density.LocalRatio

/-!
# The cost of untoppled sites in an arbitrary observation box

The complete-attachment counts, the capacity and the edge count all use
the same window. We pass to the requested subsequence before taking the
lower limit so that its correction uses precisely the untoppled sites
seen on that subsequence.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell)

namespace SandpileIntegration

variable {d : ℕ}

/-- The fraction, in units of ambient volume, of cluster sites with zero odometer. -/
noncomputable def untoppledRatio (ω : Config d) (o : Site d) (u : ℕ → Site d → ℕ)
    (a b : Fin d → ℝ) (n : ℕ) : ℝ :=
  (((boxCluster ω a b o n).filter (fun x => u n x = 0)).card : ℝ) /
    (n * volume.real (axisBox a b))

/-- The box estimate only requires convergence of the grain averages along
the indicated subsequence. It applies to boxes that cross the limiting sphere. -/
theorem ae_local_box (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂percolation d p, ∀ o ∈ infiniteCluster ω, ∀ u : ℕ → Site d → ℕ,
    (∀ᶠ n in atTop, IsOdometer ω o n (u n)) →
    ∀ (a b : Fin d → ℝ), (∀ i, a i < b i) → (0 : Space d) ∉ axisBox a b →
    ∀ s : ℕ → ℕ, StrictMono s → ∀ M : ℝ,
      Tendsto (fun n => (∑ x ∈ boxCluster ω a b o (s n),
        ((heights ω o (s n) (u (s n)) x).toNat : ℝ)) /
        (s n * volume.real (axisBox a b))) atTop (𝓝 M) →
      percolationProbability d p * lower d p (clusterHalfDegree d p) ≤
        M + (d : ℝ) * liminf (fun n => untoppledRatio ω o u a b (s n)) atTop ∧
      M ≤ percolationProbability d p * upper d p (clusterHalfDegree d p) := by
  have hc : 0 ≤ criticalProbability d := Real.sSup_nonneg fun _ ⟨hq, _⟩ => hq.1
  have hθ : 0 < percolationProbability d p :=
    percolationProbability_pos hpc
  filter_upwards [ae_ball_bulk hd p hpc, ae_bounded_untoppled hd p] with ω hbulk hz
  intro o ho u hu a b hab h0 s hs M hM
  have hst : Tendsto s atTop atTop := hs.tendsto_atTop
  obtain ⟨hf, hk, hb⟩ := hbulk a b hab 1 (fun _ => o) (fixed_source_scale hd o)
  let σ := (readShell d).symm ω
  let W := fun n => boxSites a b o (s n)
  let Z := fun n => (boxCluster ω a b o (s n)).filter (fun x => u (s n) x = 0)
  let H := fun n x => (heights ω o (s n) (u (s n)) x).toNat
  let v := fun n : ℕ => (s n : ℝ) * volume.real (axisBox a b)
  have hv : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [hst.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_pos (Nat.cast_pos.mpr hn) (volume_real_box_pos a b hab)
  have hz' : IsBoundedUnder (· ≤ ·) atTop (fun n => ((Z n).card : ℝ) / v n) := by
    obtain ⟨B, hB⟩ := hz o u a b hab
    exact ⟨B, hst.eventually hB⟩
  have hh : Tendsto (fun n => ((∑ x ∈ Shell.percolatingSites σ (W n), H n x : ℕ) : ℝ) / v n)
      atTop (𝓝 M) := by
    simpa only [σ, W, H, v, percolating_box, Nat.cast_sum] using hM
  rw [ball_escape] at hθ ⊢
  refine (Shell.local_of_complete_windows hd p (hc.trans_lt hpc) hp hθ σ W Z H v
    hv ?_ (fun i => (hf i).comp hst) hh (hk.comp hst) (hb.comp hst) hz')
  filter_upwards [hst.eventually hu, hst.eventually (eventually_gt_atTop 0)] with n hn hnpos
  have how : o ∉ W n := by
    intro how
    have hh := (mem_boxSites hnpos).mp how
    exact h0 (by simpa [scaledPosition] using hh)
  have eqZ : Z n = (Shell.percolatingSites σ (W n)).filter (fun x => u (s n) x = 0) := by
    simp only [Z, σ, W, percolating_box]
  rw [eqZ]
  exact odometer_window_bounds hd ho hn (W n) how

end SandpileIntegration

end

end Papers.sandpile_density
