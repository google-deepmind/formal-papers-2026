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

public import Papers.sandpile_density.DensityFinal

/-!
# The endpoints as the opening probability tends to one

The ladder corrections are of smaller order than the corresponding
square corrections, even in dimension two. Dividing by the leading
power of the probability of closure therefore gives the coefficients
of the full improvements at the two endpoints.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology Sandpile.Density
open Sandpile.ClusterExpansion (asProbability)

namespace SandpileIntegration

variable {d : ℕ}

private theorem opening_tendsto :
    Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem closure_pow_tendsto (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun p : ℝ => (1 - p) ^ k) (𝓝[<] 1) (𝓝 0) := by
  simpa only [sub_self, zero_pow hk] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub opening_tendsto).pow k

theorem clusterHalfDegree_limit (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => clusterHalfDegree d (asProbability p)) (𝓝[<] 1) (𝓝 (d : ℝ)) := by
  have hr := (clusterHalfDegree_expansion hd).trans_tendsto (closure_pow_tendsto _ (by omega))
  have hs := opening_tendsto.const_mul (d : ℝ)
  have hc := (tendsto_const_nhds (x := (1 : ℝ))).sub opening_tendsto
  have ht := ((opening_tendsto.pow 2).const_mul (d : ℝ)).mul
    ((tendsto_const_nhds (x := 2 * (d : ℝ) - 1)).sub hc)
  have ha := (hs.add (hs.mul (closure_pow_tendsto (2*d) (by omega)))).add
    (ht.mul (closure_pow_tendsto (4*d-2) (by omega)))
  simpa only [sub_add_cancel, zero_add, mul_zero, add_zero, mul_one] using hr.add ha

private theorem lower_order {f : ℝ → ℝ} {a : ℝ} {k l : ℕ}
    (h : Tendsto (fun p : ℝ => f p / (1 - p) ^ l) (𝓝[<] 1) (𝓝 a)) (hkl : k < l) :
    Tendsto (fun p : ℝ => f p / (1 - p) ^ k) (𝓝[<] 1) (𝓝 0) := by
  have ht := h.mul (closure_pow_tendsto (l - k) (by omega))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hq : 0 < 1 - p := sub_pos.mpr hp
  rw [show (1 - p)^l = (1 - p)^k * (1 - p)^(l - k) by
        rw [← pow_add, Nat.add_sub_of_le hkl.le]]
  field_simp

/-- The leading terms of the two improvements. The half-degree cancels,
so the statement is uniform in the chosen function m. -/
theorem density_endpoint_gains (hd : 2 ≤ d) (m : ℝ → ℝ) :
    Tendsto (fun p : ℝ => (lower d p (m p) - m p) / (1 - p) ^ (8*d - 8))
      (𝓝[<] 1) (𝓝 (4 * ((d.choose 2 : ℝ) * (2*d - 2 : ℕ)))) ∧
    Tendsto (fun p : ℝ => (2 * m p - 1 - upper d p (m p)) / (1 - p) ^ (6*d - 6))
      (𝓝[<] 1) (𝓝 (4 * (d.choose 2 : ℝ))) := by
  obtain ⟨hl, hu⟩ := ladder_coefficients hd
  constructor
  · have hs := (square_factor_limit hd).mul
      ((opening_tendsto.pow 6).const_mul ((d.choose 2 : ℝ) * (2*d - 2 : ℕ)))
    have ht := hs.add (lower_order (k := 8*d - 8) hl (by omega))
    rw [add_zero, one_pow, mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hq : 0 < 1 - p := sub_pos.mpr hp
    unfold Sandpile.Density.lower B
    field_simp
    ring
  · have hs := (square_factor_limit hd).mul
      ((opening_tendsto.pow 4).const_mul (d.choose 2 : ℝ))
    have ht := hs.add (lower_order (k := 6*d - 6) hu (by omega))
    rw [add_zero, one_pow, mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hq : 0 < 1 - p := sub_pos.mpr hp
    unfold Sandpile.Density.upper A
    field_simp
    ring

private theorem vanish_of_scaled {f : ℝ → ℝ} {a : ℝ} {k : ℕ}
    (h : Tendsto (fun p : ℝ => f p / (1 - p) ^ k) (𝓝[<] 1) (𝓝 a)) (hk : 0 < k) :
    Tendsto f (𝓝[<] 1) (𝓝 0) := by
  simpa only [pow_zero, div_one] using lower_order h hk

/-- The sharp bounds do not determine the limiting grain density. -/
theorem density_endpoint_limits (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => lower d p (clusterHalfDegree d (asProbability p)))
      (𝓝[<] 1) (𝓝 (d : ℝ)) ∧
    Tendsto (fun p : ℝ => upper d p (clusterHalfDegree d (asProbability p)))
      (𝓝[<] 1) (𝓝 (2 * (d : ℝ) - 1)) := by
  obtain ⟨hl, hu⟩ := density_endpoint_gains hd (fun p => clusterHalfDegree d (asProbability p))
  have hm := clusterHalfDegree_limit hd
  constructor
  · simpa only [sub_add_cancel, zero_add] using (vanish_of_scaled hl (by omega)).add hm
  · have ht := (hm.const_mul 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [sub_sub_cancel, sub_zero] using ht.sub (vanish_of_scaled hu (by omega))

/-- The two last-visit estimates have the same limits as the refined
endpoints, even though their leading corrections differ. -/
theorem density_last_visit_limits (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => clusterHalfDegree d (asProbability p) +
      g d 4 p * B d p + g d 8 p * C d p) (𝓝[<] 1) (𝓝 (d : ℝ)) ∧
    Tendsto (fun p : ℝ => 2 * clusterHalfDegree d (asProbability p) - 1 -
      g d 4 p * A d p - min 2 (1 - p)⁻¹ * g d 8 p * C d p)
      (𝓝[<] 1) (𝓝 (2 * (d : ℝ) - 1)) := by
  have hm := clusterHalfDegree_limit hd
  have hu := (hm.const_mul 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have ht : Tendsto (fun p : ℝ => min 2 (1 - p)⁻¹) (𝓝[<] 1) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) / 2 < 1 by norm_num)] with p hp
    symm
    rw [← one_div, min_eq_left ((le_div_iff₀ (sub_pos.mpr hp.2)).mpr (by linarith [hp.1]))]
  have ha := ((opening_tendsto.pow 4).const_mul (d.choose 2 : ℝ)).mul
    (closure_pow_tendsto (6*d - 6) (by omega))
  have hb := ((opening_tendsto.pow 6).const_mul ((d.choose 2 : ℝ) * (2*d - 2 : ℕ))).mul
    (closure_pow_tendsto (8*d - 8) (by omega))
  have hc := ((opening_tendsto.pow 10).const_mul ((d : ℝ) * (d - 1))).mul
    (closure_pow_tendsto (14*d - 17) (by omega))
  constructor
  · simpa only [B, C, mul_zero, add_zero] using
      (hm.add ((g_limit hd 4).mul hb)).add ((g_limit hd 8).mul hc)
  · simpa only [A, C, mul_zero, sub_zero] using
      (hu.sub ((g_limit hd 4).mul ha)).sub ((ht.mul (g_limit hd 8)).mul hc)

end SandpileIntegration

end

end Papers.sandpile_density
