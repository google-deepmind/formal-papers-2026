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
public import Papers.sandpile_density.GrainBox
public import Papers.sandpile_density.GrainLimit
public import Papers.sandpile_density.Foundations.SandpileTermination

/-!
# Sharp bounds for the grain density under Bou-Rabee's ball conclusions

Proposition 1 of Hexagon 2612.02621v1 assumes the two conclusions of Bou-Rabee's ball
theorem on an open ball `B(0, R)` (`ρ > 0`, `R > 0`): weak convergence of the rescaled
grain measures to `ρ · 1_{B(0, R)} dy`, and eventual toppling of all cluster sites in
closed cubes strictly inside `B(0, R)`. Using a deterministic box inside `B(0, R / 2)`
away from the source, the finite attachment bounds pass to the limiting density `ρ / θ`.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Sandpile.Density BoundedContinuousFunction
open Sandpile.ClusterExpansion (readShell)

namespace SandpileIntegration

/-- Two constant densities on concentric open balls of positive radius, agreeing on every
bounded continuous test function, must be equal. -/
theorem density_eq_of_ball_tests {d : ℕ} {a b ρ σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ φ : Space d →ᵇ ℝ, ρ * (∫ x in Metric.ball 0 a, φ x) =
      σ * (∫ x in Metric.ball 0 b, φ x)) : ρ = σ := by
  let r := min a b / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  let f (x : Space d) := max 0 (r - ‖x‖)
  have hn : 0 ≤ f := fun _ => le_max_left _ _
  have hc : Continuous f := by unfold f; fun_prop
  have hz (x : Space d) (hx : r ≤ ‖x‖) : f x = 0 := max_eq_left (sub_nonpos.mpr hx)
  have hs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space d) r) ?_
    intro x hx
    by_contra hxr
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxr
    exact hx (hz x hxr.le)
  have hp : 0 < ∫ x, f x := by
    apply hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hn (x := 0)
    simp [f, hr.ne', max_eq_right hr.le]
  let φ : Space d →ᵇ ℝ := ofNormedAddCommGroup f hc r (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact max_le hr.le (sub_le_self _ (norm_nonneg _)))
  have he (s : ℝ) (hrs : r ≤ s) : (∫ x in Metric.ball 0 s, φ x) = ∫ x, f x := by
    change (∫ x in Metric.ball 0 s, f x) = ∫ x, f x
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
    exact hz x (hrs.trans hx)
  have hm := (half_lt_self (lt_min ha hb)).le
  specialize h φ
  rw [he a (hm.trans (min_le_left _ _)), he b (hm.trans (min_le_right _ _))] at h
  exact mul_right_cancel₀ hp.ne' h

/-- The two conclusions of Bou-Rabee's ball theorem assumed in Proposition 1 of
Hexagon 2612.02621v1: weak convergence of the rescaled grain measures to `ρ · 1_{B(0, R)} dy`
and eventual toppling of all cluster sites strictly inside `B(0, R)`. -/
def HasBallLimit (d : ℕ) (p : unitInterval) (ρ R : ℝ) : Prop :=
  0 < ρ ∧ 0 < R ∧
  ∀ᵐ ω ∂percolation d p, ∀ o ∈ infiniteCluster ω, ∀ u : ℕ → Site d → ℕ,
    (∀ᶠ n in atTop, IsOdometer ω o n (u n)) →
    (∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o n (u n) x : ℝ) * φ (scaledPosition d o n x))
        atTop (𝓝 (ρ * ∫ X in Metric.ball 0 R, φ X))) ∧
    (∀ ε : ℝ, 0 < ε → ε < R → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
      ‖scaledPosition d o n x‖ < R - ε → 0 < u n x)

/-- The limiting interior grain density `ρ` is uniquely determined whenever `θ(p) > 0`. -/
theorem HasBallLimit.unique_density {d : ℕ} {p : unitInterval}
    (hpc : criticalProbability d < p) {ρ R ρ' R' : ℝ}
    (h : HasBallLimit d p ρ R) (h' : HasBallLimit d p ρ' R') : ρ = ρ' := by
  have hθ : 0 < percolationProbability d p := percolationProbability_pos hpc
  obtain ⟨ω, ⟨o, ho⟩, hw, hw'⟩ :=
    ((ae_infiniteCluster_nonempty p hθ).and (h.2.2.and h'.2.2)).exists
  choose u hu using fun n => exists_isOdometer ω o n
  have h1 := (hw o ho u (Eventually.of_forall hu)).1
  have h2 := (hw' o ho u (Eventually.of_forall hu)).1
  exact density_eq_of_ball_tests h.2.1 h'.2.1 fun φ => tendsto_nhds_unique (h1 φ) (h2 φ)

/-- A deterministic interior box strictly inside `B(0, R / 2)` where all cluster sites
eventually topple and the normalized grain count tends to `ρ`. -/
theorem HasBallLimit.grain_window {d : ℕ} (hd : 2 ≤ d) {p : unitInterval} {ρ R : ℝ}
    (h : HasBallLimit d p ρ R) :
    ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ (0 : Space d) ∉ axisBox a b ∧
      axisBox a b ⊆ Metric.ball (0 : Space d) (R / 2) ∧
      ∀ᵐ ω ∂percolation d p, ∀ o ∈ infiniteCluster ω, ∀ u : ℕ → Site d → ℕ,
        (∀ᶠ n in atTop, IsOdometer ω o n (u n)) →
        ∃ U : ℕ → Finset (Site d),
          (∀ n x, x ∈ U n ↔ x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b) ∧
          (∀ n, o ∉ U n) ∧ (∀ᶠ n in atTop, ∀ x ∈ U n, 0 < u n x) ∧
          Tendsto (fun n : ℕ => (∑ x ∈ U n, ((heights ω o n (u n) x).toNat : ℝ)) /
            (n * volume.real (axisBox a b))) atTop (𝓝 ρ) := by
  obtain ⟨hρ, hR, ha⟩ := h
  obtain ⟨a, b, hab, h0, hsub⟩ := exists_grain_box hd hR
  refine ⟨a, b, hab, h0, hsub, ?_⟩
  filter_upwards [ha] with ω hw
  intro o ho u hu
  obtain ⟨ht, htopp⟩ := hw o ho u hu
  obtain ⟨hc, hb⟩ := compact_real_box a b
  obtain ⟨U, hU, hoU⟩ := exists_grain_window (by omega) ω o hc h0
  refine ⟨U, hU, hoU, ?_, tendsto_grain_window ho hu hρ ht hc hb
    (hsub.trans (Metric.ball_subset_ball (half_lt_self hR).le))
    (volume_real_box_pos a b hab) hU⟩
  filter_upwards [htopp _ (half_pos hR) (half_lt_self hR)] with n hn x hx
  obtain ⟨hxV, hxJ⟩ := (hU n x).mp hx
  refine hn x hxV ?_
  have hdist := hsub hxJ
  rw [Metric.mem_ball, dist_zero_right] at hdist
  linarith only [hdist]

/-- Under the two conclusions of Bou-Rabee's ball theorem, the density per cluster vertex
`ρ / θ` lies between the sharp lower and upper bounds `λ_-^*` and `λ_+^*`. -/
theorem HasBallLimit.sharp {d : ℕ} (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) {ρ R : ℝ}
    (h : HasBallLimit d p ρ R) :
    let m := clusterHalfDegree d p
    m + g d 4 p * B d p + g d 8 p * C d p ≤ lower d p m ∧
    lower d p m ≤ ρ / percolationProbability d p ∧
    ρ / percolationProbability d p ≤ upper d p m ∧
    upper d p m ≤ 2 * m - 1 - g d 4 p * A d p -
      min 2 (1 - (p : ℝ))⁻¹ * g d 8 p * C d p := by
  have hc : 0 ≤ criticalProbability d := Real.sSup_nonneg fun _ ⟨hq, _⟩ => hq.1
  have hp0 := hc.trans_lt hpc
  have hθ : 0 < percolationProbability d p := percolationProbability_pos hpc
  obtain ⟨a, b, hab, _, _, ha⟩ := h.grain_window hd
  obtain ⟨ω, ⟨o, ho⟩, hw, hbulk⟩ := ((ae_infiniteCluster_nonempty p hθ).and
    (ha.and (ae_ball_bulk hd p hpc))).exists
  choose u hu using fun n => exists_isOdometer ω o n
  obtain ⟨U, hU, hoU, htop, hlim⟩ := hw o ho u (Eventually.of_forall hu)
  have hscale : ∀ᶠ n in atTop, ‖toEuclidean o‖ ≤ 1 * scale d n := by
    simpa only [one_mul] using
      (tendsto_scale_atTop (d := d) (by omega)).eventually_ge_atTop ‖toEuclidean o‖
  obtain ⟨hf, hk, hb⟩ := hbulk a b hab 1 (fun _ => o) hscale
  let σ := (readShell d).symm ω
  let W := boxSites a b o
  let H := fun n x => (heights ω o n (u n) x).toNat
  let v := fun n : ℕ => (n : ℝ) * volume.real (axisBox a b)
  have he : ∀ᶠ n in atTop, U n = Shell.percolatingSites σ (W n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp only [σ, W]
    rw [percolating_box]
    ext x
    rw [hU, mem_boxCluster hn]
  have hv : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact mul_pos (Nat.cast_pos.mpr hn) (volume_real_box_pos a b hab)
  rw [ball_escape] at hθ ⊢
  refine Shell.sharp_of_complete_windows hd p hp0 hp hθ σ W (fun _ => ∅) H v
    hv ?_ hf ?_ hk hb ?_
  · filter_upwards [he, htop] with n hen ht
    rw [hen] at ht
    have how : o ∉ W n := by
      intro hom
      apply hoU n
      rw [hen]
      exact Shell.mem_percolatingSites.mpr ⟨hom, (shell_ball_infinite ω o).mpr ho⟩
    have hz : (Shell.percolatingSites σ (W n)).filter (fun x => u n x = 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxu, hx0⟩ := Finset.mem_filter.mp hx
      exact (ht x hxu).ne' hx0
    have hfin := odometer_window_bounds hd ho (hu n) (W n) how
    dsimp only at hfin
    rw [hz] at hfin
    exact hfin
  · refine hlim.congr' ?_
    filter_upwards [he] with n hen
    rw [hen, Nat.cast_sum]
  · simp

end SandpileIntegration

end

end Papers.sandpile_density
