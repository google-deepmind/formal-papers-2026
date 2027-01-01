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

public import Papers.sandpile_density.PortClusterProof
public import Papers.sandpile_density.PortClusterLimits

/-!
# Leading contributions of the three attachments

The prescribed bonds already determine the leading term. The reflected
escape estimate bounds the remaining probability from below by a
quantity tending to one. The independent upper estimate drops the
escape requirement. The ladder's corner roots have one fewer closure,
so only they contribute at order C/q.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Filter Topology Sandpile.ClusterExpansion

variable {d : ℕ}

private theorem squeeze_rate {I K θ L U : ℝ → ℝ}
    (hθ : Tendsto θ (𝓝[<] 1) (𝓝 1)) (hL : Tendsto L (𝓝[<] 1) (𝓝 4))
    (hU : Tendsto U (𝓝[<] 1) (𝓝 4))
    (hK : ∀ᶠ p in 𝓝[<] (1 : ℝ), 0 < K p)
    (hb : ∀ᶠ p in 𝓝[<] (1 : ℝ), θ p * (L p * K p) ≤ I p ∧ I p ≤ U p * K p) :
    Tendsto (fun p => I p / θ p / K p) (𝓝[<] 1) (𝓝 4) := by
  have ht := (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hθ zero_lt_one
  have hu : Tendsto (fun p => U p / θ p) (𝓝[<] 1) (𝓝 4) := by
    have h := hU.div hθ one_ne_zero
    rw [div_one] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hu ?_ ?_
  · filter_upwards [ht, hK, hb] with p ht hk h
    rw [le_div_iff₀ hk, le_div_iff₀ ht, mul_comm _ (θ p)]
    exact h.1
  · filter_upwards [ht, hK, hb] with p ht hk h
    rw [div_le_iff₀ hk, div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right ht).mpr h.2

private theorem scale_pos (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    0 < A d p ∧ 0 < B d p ∧ 0 < C d p ∧ 0 < C d p / (1 - p) := by
  have hc : 0 < d.choose 2 := Nat.choose_pos hd
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  have hn : 0 < 2 * d - 2 := by omega
  have h₁ : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have h₂ := sub_pos.mpr h₁
  unfold A B C
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

private theorem opening_limit : Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem opening_range : ∀ᶠ p in 𝓝[<] (1 : ℝ), 0 < p ∧ p < 1 :=
  ((tendsto_const_nhds (x := (0 : ℝ))).eventually_lt opening_limit zero_lt_one).and
    self_mem_nhdsWithin

private theorem square_exit_limit (hd : 2 ≤ d) :
    Tendsto (fun p => 4 * beta d p / p) (𝓝[<] 1) (𝓝 4) := by
  have h := ((beta_limit hd).const_mul 4).div opening_limit one_ne_zero
  rw [mul_one, div_one] at h
  exact h

private theorem ladder_exit_limit (hd : 2 ≤ d) :
    Tendsto (fun p => 4 * beta d p) (𝓝[<] 1) (𝓝 4) := by
  simpa only [mul_one] using (beta_limit hd).const_mul 4

private theorem rate_per_vertex (hd : 2 ≤ d) (I : unitInterval → ℝ) (K L U : ℝ → ℝ)
    (hK : ∀ p : ℝ, 0 < p → p < 1 → 0 < K p)
    (hL : Tendsto L (𝓝[<] 1) (𝓝 4)) (hU : Tendsto U (𝓝[<] 1) (𝓝 4))
    (hb : ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
      escape p (0 : Vertex d) ∅ * (L p * K p) ≤ I p ∧ I p ≤ U p * K p) :
    Tendsto (fun p : ℝ => I (asProbability p) /
      escape (asProbability p) (0 : Vertex d) ∅ / K p) (𝓝[<] 1) (𝓝 4) := by
  refine squeeze_rate (I := fun p => I (asProbability p)) (K := K)
    (escape_limit hd) hL hU ?_ ?_
  · filter_upwards [opening_range] with p hp
    exact hK p hp.1 hp.2
  · filter_upwards [opening_range, asProbability_eventually] with p hp he
    have h := hb (asProbability p) (by rw [he]; exact hp.1) (by rw [he]; exact hp.2)
    rwa [he] at h

/-- The expected deficit due to bare squares, per cluster vertex,
is asymptotic to four times A. -/
theorem bare_contribution (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => bareIntensity d (asProbability p) /
      escape (asProbability p) (0 : Vertex d) ∅ / A d p) (𝓝[<] 1) (𝓝 4) := by
  refine rate_per_vertex hd (bareIntensity d) (A d) _ _
    (fun _ hp h => (scale_pos hd hp h).1)
    (square_exit_limit hd) tendsto_const_nhds ?_
  exact fun p hp h => ⟨(orientation_bounds hd p hp h).2.2.2.1, (orientation_upper hd p hp h).1⟩

/-- The extra escape bond in B has probability tending to one.
The actual excess due to decorated squares is asymptotic to four times B. -/
theorem leaf_contribution (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => leafIntensity d (asProbability p) /
      escape (asProbability p) (0 : Vertex d) ∅ / B d p) (𝓝[<] 1) (𝓝 4) := by
  have hu : Tendsto (fun p : ℝ => 4 / p) (𝓝[<] 1) (𝓝 4) := by
    have h := (tendsto_const_nhds (x := (4 : ℝ))).div opening_limit one_ne_zero
    rw [div_one] at h
    exact h
  refine rate_per_vertex hd (leafIntensity d) (B d) _ _
    (fun _ hp h => (scale_pos hd hp h).2.1)
    (square_exit_limit hd) hu ?_
  exact fun p hp h => ⟨(orientation_bounds hd p hp h).2.2.2.2.1, (orientation_upper hd p hp h).2.1⟩

theorem corner_contribution (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => cornerIntensity d (asProbability p) /
      escape (asProbability p) (0 : Vertex d) ∅ / (C d p / (1 - p))) (𝓝[<] 1) (𝓝 4) := by
  refine rate_per_vertex hd (cornerIntensity d) (fun p => C d p / (1 - p)) _ _
    (fun _ hp h => (scale_pos hd hp h).2.2.2)
    (ladder_exit_limit hd) tendsto_const_nhds ?_
  intro p hp h
  refine ⟨?_, (orientation_upper hd p hp h).2.2.1⟩
  rw [← mul_div_assoc]
  exact (orientation_bounds hd p hp h).2.2.2.2.2.1

theorem interior_contribution (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => interiorIntensity d (asProbability p) /
      escape (asProbability p) (0 : Vertex d) ∅ / C d p) (𝓝[<] 1) (𝓝 4) := by
  refine rate_per_vertex hd (interiorIntensity d) (C d) _ _
    (fun _ hp h => (scale_pos hd hp h).2.2.1)
    (ladder_exit_limit hd) tendsto_const_nhds ?_
  exact fun p hp h =>
    ⟨(orientation_bounds hd p hp h).2.2.2.2.2.2, (orientation_upper hd p hp h).2.2.2⟩

private theorem ladder_combination (hd : 2 ≤ d) (x y : ℝ) :
    Tendsto (fun p : ℝ =>
      (x * cornerIntensity d (asProbability p) + y * interiorIntensity d (asProbability p)) /
        escape (asProbability p) (0 : Vertex d) ∅ / (C d p / (1 - p)))
      (𝓝[<] 1) (𝓝 (x * 4)) := by
  have hq : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub opening_limit
    rw [sub_self] at h
    exact h
  have h := ((corner_contribution hd).const_mul x).add
    (((interior_contribution hd).const_mul y).mul hq)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards with p
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- A corner contributes two grains of excess and one of deficit.
For an interior root the roles reverse, but the interior term vanishes
after normalization by C/q. -/
theorem ladder_contributions (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ =>
      (2 * cornerIntensity d (asProbability p) + interiorIntensity d (asProbability p)) /
        escape (asProbability p) (0 : Vertex d) ∅ / (C d p / (1 - p)))
      (𝓝[<] 1) (𝓝 8) ∧
    Tendsto (fun p : ℝ =>
      (cornerIntensity d (asProbability p) + 2 * interiorIntensity d (asProbability p)) /
        escape (asProbability p) (0 : Vertex d) ∅ / (C d p / (1 - p)))
      (𝓝[<] 1) (𝓝 4) := by
  constructor
  · simpa only [one_mul, show (2 : ℝ) * 4 = 8 by norm_num] using ladder_combination hd 2 1
  · simpa only [one_mul] using ladder_combination hd 1 2

/-- The four leading contributions per cluster vertex. These are
the contributions of the specified shapes, without a claim about the
remaining vertices. -/
theorem shape_contributions (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => bareIntensity d (asProbability p) /
      escape (asProbability p) (0 : Vertex d) ∅ / A d p) (𝓝[<] 1) (𝓝 4) ∧
    Tendsto (fun p : ℝ => leafIntensity d (asProbability p) /
      escape (asProbability p) (0 : Vertex d) ∅ / B d p) (𝓝[<] 1) (𝓝 4) ∧
    Tendsto (fun p : ℝ =>
      (2 * cornerIntensity d (asProbability p) + interiorIntensity d (asProbability p)) /
        escape (asProbability p) (0 : Vertex d) ∅ / (C d p / (1 - p)))
      (𝓝[<] 1) (𝓝 8) ∧
    Tendsto (fun p : ℝ =>
      (cornerIntensity d (asProbability p) + 2 * interiorIntensity d (asProbability p)) /
        escape (asProbability p) (0 : Vertex d) ∅ / (C d p / (1 - p)))
      (𝓝[<] 1) (𝓝 4) :=
  ⟨bare_contribution hd, leaf_contribution hd, ladder_contributions hd⟩

end Sandpile.Density.Shell

end

end Papers.sandpile_density
