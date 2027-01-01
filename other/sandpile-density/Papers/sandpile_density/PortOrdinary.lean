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

public import Papers.sandpile_density.PortTimes
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Ordinary addition time in the toppling record

The spatial test in a row of the triangular array may depend on the final
sample size. For tests of position in units of the radius at each addition,
a single cumulative sequence suffices at a fixed source. Its power asymptotic
gives all subcritical weighted time rectangles, even for signed tests.
No cluster estimates or spatial convergence are proved here.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology Asymptotics Finset

namespace Sandpile.Ordinary

/-- The indices are zero-based, so this is precisely the event
`s < (i+1)/n ≤ t` written as a finite interval. -/
theorem mem_rectangle {i n : ℕ} (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    i ∈ Ico ⌊s * n⌋₊ ⌊t * n⌋₊ ↔ s < ((i : ℝ) + 1) / n ∧ ((i : ℝ) + 1) / n ≤ t := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mem_Ico, lt_div_iff₀ hp, div_le_iff₀ hp, ← Nat.succ_le_iff,
    Nat.le_floor_iff (mul_nonneg ht hp.le), Nat.cast_succ]
  exact and_congr_left' (by
    rw [← not_lt, ← Nat.succ_le_iff, Nat.le_floor_iff (mul_nonneg hs hp.le),
      Nat.cast_succ, not_le])

/-- Spatial tests at final scale can vary with the row `n`. The two cumulative
limits and the total mass give the sampled time rectangle. -/
theorem row_rectangle (W : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (α c s t a b : ℝ)
    (hc : 0 < c) (hst : s ≤ t)
    (hs : Tendsto (fun n : ℕ ↦ W n ⌊s * n⌋₊ / (n : ℝ) ^ α) atTop (𝓝 a))
    (ht : Tendsto (fun n : ℕ ↦ W n ⌊t * n⌋₊ / (n : ℝ) ^ α) atTop (𝓝 b))
    (hL : Tendsto (fun n : ℕ ↦ L n / (n : ℝ) ^ α) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Ico ⌊s * n⌋₊ ⌊t * n⌋₊,
      (W n (i + 1) - W n i)) / L n) atTop (𝓝 ((b - a) / c)) := by
  refine ((ht.sub hs).div hL hc.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : ⌊s * n⌋₊ ≤ ⌊t * n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _))
  rw [Pi.div_apply, sum_Ico_eq_sub _ h, sum_range_sub, sum_range_sub, sub_sub_sub_cancel_right,
    ← sub_div, div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne']

/-- Linear cutoffs rescale an arbitrary cumulative power asymptotic. -/
theorem linear_cutoff (W : ℕ → ℝ) (β A : ℝ) (hβ : 0 < β) (h0 : W 0 = 0)
    (h : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ β) atTop (𝓝 A))
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ W ⌊t * n⌋₊ / (n : ℝ) ^ β) atTop (𝓝 (A * t ^ β)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [Real.zero_rpow hβ.ne', h0]
  have hp : Tendsto (fun n : ℕ ↦ t * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ht
  have hk : Tendsto (fun n : ℕ ↦ ⌊t * n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hp
  have hr : Tendsto (fun n : ℕ ↦ (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝 t) := by
    have hh := (tendsto_nat_floor_div_atTop.comp hp).mul_const t
    rw [one_mul] at hh
    refine hh.congr fun n => ?_
    simp only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev]
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  refine ((h.comp hk).mul (hr.rpow_const (Or.inr hβ.le))).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  have hpos : 0 < (⌊t * n⌋₊ : ℝ) := Nat.cast_pos.mpr hn
  simp only [Function.comp_apply, Real.div_rpow hpos.le (Nat.cast_nonneg _),
    ← mul_div_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos β).ne']

/-- A mean with weights equal to increments of a positive power. -/
theorem power_mean (a : ℕ → ℝ) (β A : ℝ) (hβ : 0 < β)
    (h : Tendsto (fun j : ℕ ↦ a j / (((j + 1 : ℕ) : ℝ) ^ β - (j : ℝ) ^ β))
      atTop (𝓝 A)) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ range n, a j) / (n : ℝ) ^ β) atTop (𝓝 A) := by
  let d (j : ℕ) := ((j + 1 : ℕ) : ℝ) ^ β - (j : ℝ) ^ β
  have hd : ∀ j, 0 < d j := fun j => sub_pos.mpr
    (Real.rpow_lt_rpow (Nat.cast_nonneg _) (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hβ)
  have hs : ∀ n : ℕ, ∑ j ∈ range n, d j = (n : ℝ) ^ β := by
    intro n
    simpa only [d, Nat.cast_zero, Real.zero_rpow hβ.ne', sub_zero]
      using sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ β) n
  have hc : (fun j ↦ a j - A * d j) =o[atTop] d := by
    refine (isLittleO_iff_tendsto (fun j hj => ((hd j).ne' hj).elim)).mpr ?_
    refine (tendsto_sub_nhds_zero_iff.mpr h).congr fun j => ?_
    change a j / d j - A = (a j - A * d j) / d j
    rw [sub_div, mul_div_cancel_right₀ _ (hd j).ne']
  have ht : Tendsto (fun n ↦ ∑ j ∈ range n, d j) atTop atTop := by
    simp only [hs]
    exact (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  rw [← tendsto_sub_nhds_zero_iff]
  refine (hc.sum_range (fun j => (hd j).le) ht).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sum_sub_distrib, ← mul_sum, hs, sub_div,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) β).ne']

/-- Local power ratios on the logarithmic scale. -/
theorem exp_step (r : ℝ) :
    Tendsto (fun j : ℕ ↦
      (Real.exp ((Real.log ((j : ℝ) + 1) - Real.log j) * r) - 1) /
        (Real.log ((j : ℝ) + 1) - Real.log j)) atTop (𝓝 r) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (x * r)) r 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const r).exp
  have st : Tendsto (fun j : ℕ ↦ Real.log ((j : ℝ) + 1) - Real.log j)
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_log_nat_add_one_sub_log, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with j hj using
      sub_pos.mpr (Real.log_lt_log (Nat.cast_pos.mpr hj) (lt_add_one _))
  simpa only [Function.comp_def, zero_add, zero_mul, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
    using hd.tendsto_slope_zero_right.comp st

/-- Abel summation for subcritical weights. No sign hypothesis on the
cumulative observable or its increments is needed. -/
theorem subcritical (W : ℕ → ℝ) (α γ A : ℝ) (hγ : γ < α) (h0 : W 0 = 0)
    (h : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ range n, ((i : ℝ) + 1) ^ (-γ) * (W (i + 1) - W i)) /
        (n : ℝ) ^ (α - γ)) atTop (𝓝 (A * α / (α - γ))) := by
  let w (j : ℕ) := (j : ℝ) ^ (-γ)
  have hβ := sub_pos.mpr hγ
  have hw : Tendsto (fun j : ℕ ↦ W j * w j / (j : ℝ) ^ (α - γ)) atTop (𝓝 A) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hp : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    dsimp only [w]
    rw [Real.rpow_sub hp, Real.rpow_neg hp.le]
    field_simp
  let a (j : ℕ) := W j * (w j - w (j + 1))
  have hs : Tendsto (fun j : ℕ ↦ a j /
      (((j + 1 : ℕ) : ℝ) ^ (α - γ) - (j : ℝ) ^ (α - γ)))
      atTop (𝓝 (A * (γ / (α - γ)))) := by
    have he := (exp_step (-γ)).neg.div (exp_step (α - γ)) hβ.ne'
    rw [neg_neg] at he
    refine (hw.mul he).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hp : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have hd := sub_pos.mpr (Real.log_lt_log hp (lt_add_one _))
    have e (r : ℝ) : ((j + 1 : ℕ) : ℝ) ^ r = (j : ℝ) ^ r *
        Real.exp ((Real.log ((j : ℝ) + 1) - Real.log j) * r) := by
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_def_of_pos (lt_trans hp (lt_add_one _)),
        Real.rpow_def_of_pos hp, ← Real.exp_add]
      congr 1
      ring
    dsimp only [a, w, Pi.div_apply]
    rw [e (-γ), e (α - γ), ← neg_div, neg_sub, div_div_div_cancel_right₀ hd.ne']
    simp only [div_eq_mul_inv, ← mul_sub_one, mul_inv_rev]
    ring
  have hh := hw.add (power_mean a _ _ hβ hs)
  rw [show A + A * (γ / (α - γ)) = A * α / (α - γ) by field_simp; ring] at hh
  refine hh.congr fun n => ?_
  dsimp only [a]
  rw [← add_div, ← Sandpile.Times.abel W w h0]
  simp only [w, Nat.cast_add, Nat.cast_one]

/-- Normalize by the observed total number of topplings and express the
weights in units of the final addition number. -/
theorem subcritical_cutoff (W L : ℕ → ℝ) (α γ c m : ℝ) (hγ : γ < α) (hc : 0 < c)
    (h0 : W 0 = 0)
    (hW : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α) atTop (𝓝 (c * m)))
    (hL : Tendsto (fun j : ℕ ↦ L j / (j : ℝ) ^ α) atTop (𝓝 c))
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ range ⌊t * n⌋₊,
      (((i : ℝ) + 1) / n) ^ (-γ) * (W (i + 1) - W i)) / L n)
      atTop (𝓝 (α / (α - γ) * m * t ^ (α - γ))) := by
  let S (k : ℕ) := ∑ i ∈ range k, ((i : ℝ) + 1) ^ (-γ) * (W (i + 1) - W i)
  have hs := linear_cutoff S _ _ (sub_pos.mpr hγ) (by simp [S])
    (subcritical W α γ _ hγ h0 hW) t ht
  have hh := hs.div hL hc.ne'
  rw [show (c * m * α / (α - γ) * t ^ (α - γ)) / c =
    α / (α - γ) * m * t ^ (α - γ) by field_simp] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [S, Pi.div_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.div_rpow (by positivity) hp.le, Real.rpow_neg hp.le, Real.rpow_sub hp]
  field_simp

/-- Joint rectangle law for ordinary time and any spatial observable with
cumulative mean `m`. The time factor is independent of the observable. -/
theorem subcritical_rectangle (W L : ℕ → ℝ) (α γ c m : ℝ) (hγ : γ < α) (hc : 0 < c)
    (h0 : W 0 = 0)
    (hW : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α) atTop (𝓝 (c * m)))
    (hL : Tendsto (fun j : ℕ ↦ L j / (j : ℝ) ^ α) atTop (𝓝 c))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Ico ⌊s * n⌋₊ ⌊t * n⌋₊,
      (((i : ℝ) + 1) / n) ^ (-γ) * (W (i + 1) - W i)) / L n)
      atTop (𝓝 (α / (α - γ) * m * (t ^ (α - γ) - s ^ (α - γ)))) := by
  rw [mul_sub (α / (α - γ) * m)]
  refine ((subcritical_cutoff W L α γ c m hγ hc h0 hW hL t (hs.trans hst)).sub
    (subcritical_cutoff W L α γ c m hγ hc h0 hW hL s hs)).congr fun n => ?_
  have h : ⌊s * n⌋₊ ≤ ⌊t * n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _))
  rw [sum_Ico_eq_sub _ h, sub_div]

/-- Unweighted time and space factorize on each rectangle. -/
theorem rectangle (W L : ℕ → ℝ) (α c m : ℝ) (hα : 0 < α) (hc : 0 < c)
    (h0 : W 0 = 0)
    (hW : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α) atTop (𝓝 (c * m)))
    (hL : Tendsto (fun j : ℕ ↦ L j / (j : ℝ) ^ α) atTop (𝓝 c))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Ico ⌊s * n⌋₊ ⌊t * n⌋₊,
      (W (i + 1) - W i)) / L n) atTop (𝓝 (m * (t ^ α - s ^ α))) := by
  simpa only [neg_zero, Real.rpow_zero, one_mul, sub_zero, div_self hα.ne']
    using subcritical_rectangle W L α 0 c m hα hc h0 hW hL s t hs hst

/-- The addition time alone has limiting distribution function `t ^ α`
on the unit interval. -/
theorem time_cdf (L : ℕ → ℝ) (α c : ℝ) (hα : 0 < α) (hc : 0 < c) (h0 : L 0 = 0)
    (hL : Tendsto (fun j : ℕ ↦ L j / (j : ℝ) ^ α) atTop (𝓝 c))
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ L ⌊t * n⌋₊ / L n) atTop (𝓝 (t ^ α)) := by
  have hh := (linear_cutoff L α c hα h0 hL t ht).div hL hc.ne'
  rw [mul_div_cancel_left₀ _ hc.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne' _ _

/-- The critical and supercritical expectations diverge when the spatial
increments are nonnegative and their cumulative mean is positive. -/
theorem divergent (W L : ℕ → ℝ) (α γ c m : ℝ) (hα : 0 < α) (hγ : α ≤ γ)
    (hc : 0 < c) (hm : 0 < m) (h0 : W 0 = 0) (hmono : Monotone W)
    (hW : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α) atTop (𝓝 (c * m)))
    (hL : Tendsto (fun j : ℕ ↦ L j / (j : ℝ) ^ α) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ range n,
      (((i : ℝ) + 1) / n) ^ (-γ) * (W (i + 1) - W i)) / L n) atTop atTop := by
  have hcrit : Tendsto (fun n : ℕ ↦ (∑ i ∈ range n,
      (((i : ℝ) + 1) / n) ^ (-α) * (W (i + 1) - W i)) / L n / Real.log n)
      atTop (𝓝 (α * m)) := by
    simpa using Sandpile.Times.criticalShift W L α c m hc h0 hW hL 1 zero_le_one le_rfl 0
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ (hlog.atTop_mul_pos (mul_pos hα hm) hcrit)
  filter_upwards [eventually_gt_atTop 1, hL.eventually (lt_mem_nhds hc)] with n hn hln
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hpos : 0 < L n := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hp α)).mp hln
  rw [mul_div_cancel₀ _ (Real.log_pos hn').ne']
  apply div_le_div_of_nonneg_right _ hpos.le
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hi))
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge
    (div_pos (by positivity) hp) ((div_le_one hp).mpr hi') (neg_le_neg hγ))
    (sub_nonneg.mpr (hmono (Nat.le_succ i)))

/-- Convert a cumulative, unscaled homogeneous observable to current-radius
units. For the radial power `s`, take `q = s / d` and absorb `b ^ (-s)` in
`Y`. The unscaled cumulative limit is a separate spatial input. -/
theorem homogeneous_rectangle (Y L : ℕ → ℝ) (α γ q c A : ℝ) (hα : 0 < α)
    (hγ : γ < α) (hc : 0 < c) (h0 : Y 0 = 0)
    (hY : Tendsto (fun j : ℕ ↦ Y j / (j : ℝ) ^ (α + q)) atTop (𝓝 A))
    (hL : Tendsto (fun j : ℕ ↦ L j / (j : ℝ) ^ α) atTop (𝓝 c))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Ico ⌊s * n⌋₊ ⌊t * n⌋₊,
      (((i : ℝ) + 1) / n) ^ (-γ) * (((i : ℝ) + 1) ^ (-q) * (Y (i + 1) - Y i))) / L n)
      atTop (𝓝 (α / (α - γ) * (A * (α + q) / α / c) *
        (t ^ (α - γ) - s ^ (α - γ)))) := by
  let W (j : ℕ) := ∑ i ∈ range j, ((i : ℝ) + 1) ^ (-q) * (Y (i + 1) - Y i)
  have hw : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α)
      atTop (𝓝 (c * (A * (α + q) / α / c))) := by
    rw [mul_div_cancel₀ _ hc.ne']
    simpa only [add_sub_cancel_right] using
      subcritical Y (α + q) q A (by linarith) h0 hY
  refine (subcritical_rectangle W L α γ c _ hγ hc (by simp [W]) hw hL s t hs hst).congr
    fun n => ?_
  simp only [W, sum_range_succ, add_sub_cancel_left]

/-- The records of addition `i+1` have distinct tags in `S i`, so their
distances `r i x` may repeat. Distances are measured in units of `b`.
Starting with the total count and the moment at the scale of the final
radius, this gives the mixed moment at the radius of each addition. -/
theorem radial_moment {ι : Type*} (S : ℕ → Finset ι) (r : ℕ → ι → ℝ)
    (d s γ c : ℝ) (hd : 0 < d) (hs : 0 ≤ s) (hγ : γ < 1 + 2 / d) (hc : 0 < c)
    (hr : ∀ i, ∀ x ∈ S i, 0 ≤ r i x)
    (hY : Tendsto (fun j : ℕ ↦
      (∑ i ∈ range j, ∑ x ∈ S i, r i x ^ s) / (j : ℝ) ^ (1 + 2 / d + s / d))
      atTop (𝓝 (c * (d + 2) / (d + 2 + s) * (2 * d / ((2 + s) * (d + s))))))
    (hL : Tendsto (fun j : ℕ ↦
      (∑ i ∈ range j, ((S i).card : ℝ)) / (j : ℝ) ^ (1 + 2 / d)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, (((i : ℝ) + 1) / n) ^ (-γ) *
        ∑ x ∈ S i, (r i x / ((i : ℝ) + 1) ^ (1 / d)) ^ s) /
      (∑ i ∈ range n, ((S i).card : ℝ)))
      atTop (𝓝 ((1 + 2 / d) / (1 + 2 / d - γ) * (2 * d / ((2 + s) * (d + s))))) := by
  let Y (j : ℕ) := ∑ i ∈ range j, ∑ x ∈ S i, r i x ^ s
  let L (j : ℕ) := ∑ i ∈ range j, ((S i).card : ℝ)
  have hα : 0 < 1 + 2 / d := by positivity
  have ha : c * (d + 2) / (d + 2 + s) * (2 * d / ((2 + s) * (d + s))) *
      (1 + 2 / d + s / d) / (1 + 2 / d) / c = 2 * d / ((2 + s) * (d + s)) := by
    field_simp
  have hh := homogeneous_rectangle Y L (1 + 2 / d) γ (s / d) c _ hα hγ hc
    (by simp [Y]) hY hL 0 1 le_rfl zero_le_one
  rw [ha] at hh
  simp only [zero_mul, one_mul, Nat.floor_zero, Nat.floor_natCast, Nat.Ico_zero_eq_range,
    Real.one_rpow, Real.zero_rpow (sub_pos.mpr hγ).ne', sub_zero, mul_one] at hh
  refine hh.congr fun n => ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Y, sum_range_succ, add_sub_cancel_left]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hp : 0 ≤ (i : ℝ) + 1 := by positivity
  rw [Real.div_rpow (hr i x hx) (Real.rpow_nonneg hp _), ← Real.rpow_mul hp,
    show 1 / d * s = s / d by ring, Real.rpow_neg hp, div_eq_mul_inv (r i x ^ s), mul_comm]

end Sandpile.Ordinary

end

end Papers.sandpile_density
