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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Critical weights in the toppling record

Take `W j` to be the sum of an observable through the first `j` grain additions.
A power law for this cumulative sum suffices for the critical logarithmic
limit, even when the increments are signed. The proof uses the increments
of the logarithm directly in place of a harmonic-sum equivalent.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology Asymptotics Finset

namespace Sandpile.Times

/-- Summation by parts, indexed so the first weight belongs to addition one. -/
theorem abel (W w : ℕ → ℝ) (h0 : W 0 = 0) (k : ℕ) :
    ∑ i ∈ range k, w (i + 1) * (W (i + 1) - W i) =
      W k * w k + ∑ i ∈ range k, W i * (w i - w (i + 1)) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

private noncomputable def step (j : ℕ) : ℝ := Real.log ((j : ℝ) + 1) - Real.log j

private theorem step_pos {j : ℕ} (hj : 0 < j) : 0 < step j := by
  exact sub_pos.mpr (Real.log_lt_log (Nat.cast_pos.mpr hj) (lt_add_one _))

private theorem sum_step (n : ℕ) : ∑ j ∈ range n, step j = Real.log n := by
  simpa only [step, Nat.cast_add, Nat.cast_zero, Nat.cast_one, Real.log_zero, sub_zero]
    using sum_range_sub (fun j : ℕ ↦ Real.log j) n

private theorem log_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem log_mean (a : ℕ → ℝ) (b : ℝ)
    (h : Tendsto (fun j ↦ a j / step j) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ range n, a j) / Real.log n) atTop (𝓝 b) := by
  have hc : (fun j ↦ a j - b * step j) =o[atTop] step := by
    refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [eventually_gt_atTop 0] with j hj using
        fun eq => ((step_pos hj).ne' eq).elim
    · refine (tendsto_sub_nhds_zero_iff.mpr h).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with j hj
      rw [sub_div, mul_div_cancel_right₀ _ (step_pos hj).ne']
  have hn : 0 ≤ step := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [step]
    · exact (step_pos hj).le
  have hd : Tendsto (fun n ↦ ∑ j ∈ range n, step j) atTop atTop := by
    simpa only [sum_step] using log_top
  rw [← tendsto_sub_nhds_zero_iff]
  refine (hc.sum_range hn hd).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [sum_sub_distrib, ← mul_sum, sum_step, sub_div, mul_div_cancel_right₀ _ hn'.ne']

private theorem weight_ratio (α : ℝ) :
    Tendsto (fun j ↦ (1 - Real.exp (step j * -α)) / step j) atTop (𝓝 α) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (x * -α)) α 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (-α)).exp.const_sub 1)
  have st : Tendsto step atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_log_nat_add_one_sub_log, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with j hj using step_pos hj
  simpa only [Function.comp_def, zero_add, zero_mul, Real.exp_zero, sub_self, sub_zero,
    smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right.comp st

/-- A signed cumulative observable with power growth has a logarithmic
critical average. The value of the limit requires no monotonicity of `W`. -/
theorem critical (W : ℕ → ℝ) (α A : ℝ) (h0 : W 0 = 0)
    (h : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ range n, ((i : ℝ) + 1) ^ (-α) * (W (i + 1) - W i)) / Real.log n)
      atTop (𝓝 (A * α)) := by
  let w (i : ℕ) := (i : ℝ) ^ (-α)
  have hw : Tendsto (fun j ↦ W j * w j) atTop (𝓝 A) := by
    refine h.congr fun j => ?_
    dsimp only [w]
    rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  have hs : Tendsto (fun j ↦ W j * (w j - w (j + 1)) / step j) atTop (𝓝 (A * α)) := by
    refine (hw.mul (weight_ratio α)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have he : w (j + 1) = w j * Real.exp (step j * -α) := by
      dsimp only [w, step]
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_def_of_pos (by linarith : 0 < (j : ℝ) + 1),
          Real.rpow_def_of_pos hj', ← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  have hh := (hw.div_atTop log_top).add (log_mean _ _ hs)
  rw [zero_add] at hh
  refine hh.congr fun n => ?_
  rw [← add_div, ← abel W w h0]
  simp only [w, Nat.cast_add, Nat.cast_one]

private theorem log_cutoff (v : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ ↦ Real.log (⌊(n : ℝ) ^ v⌋₊ : ℝ) / Real.log n)
      atTop (𝓝 v) := by
  have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ v) atTop atTop :=
    (tendsto_rpow_atTop hv).comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) ^ v⌋₊ : ℝ) / (n : ℝ) ^ v)
      atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hp
  have ht := ((hr.log one_ne_zero).div_atTop log_top).add_const v
  rw [zero_add] at ht
  refine ht.congr' ?_
  have hfloor : Tendsto (fun n : ℕ ↦ ⌊(n : ℝ) ^ v⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hp
  filter_upwards [eventually_gt_atTop 1, hfloor.eventually (eventually_gt_atTop 0),
    hp.eventually (eventually_gt_atTop 0)] with n hn hpn hp'
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.log_div (Nat.cast_pos.mpr hpn).ne' hp'.ne',
      Real.log_rpow (lt_trans zero_lt_one hn'), sub_div,
      mul_div_cancel_right₀ _ (Real.log_pos hn').ne', sub_add_cancel]

/-- At every exponent `v ≥ 0`, including zero, the weighted record up to
`⌊n ^ v⌋` contributes `A * α * v` on the scale `log n`. -/
theorem criticalCutoff (W : ℕ → ℝ) (α A : ℝ) (h0 : W 0 = 0)
    (h : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α) atTop (𝓝 A))
    (v : ℝ) (hv : 0 ≤ v) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ range ⌊(n : ℝ) ^ v⌋₊, ((i : ℝ) + 1) ^ (-α) * (W (i + 1) - W i)) /
        Real.log n) atTop (𝓝 (A * α * v)) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp only [Real.rpow_zero, mul_zero]
    exact tendsto_const_nhds.div_atTop log_top
  have hk : Tendsto (fun n : ℕ ↦ ⌊(n : ℝ) ^ v⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hv).comp tendsto_natCast_atTop_atTop)
  refine (((critical W α A h0 h).comp hk).mul (log_cutoff v hv)).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 1)] with n hn
  have ht : 0 < Real.log (⌊(n : ℝ) ^ v⌋₊ : ℝ) :=
    Real.log_pos (by exact_mod_cast hn)
  simp only [Function.comp_apply, ← mul_div_assoc, div_mul_cancel₀ _ ht.ne']

open MeasureTheory

private theorem scale_bound (B : ℕ → ℝ) (A : ℝ)
    (h : Tendsto (fun n : ℕ ↦ B n / Real.log n) atTop (𝓝 A)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ n → ‖B k / Real.log n‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.norm.bddAbove_range
  refine ⟨max C ‖B 1‖, ?_⟩
  filter_upwards [log_top.eventually (eventually_ge_atTop 1)] with n hn
  intro k hk hkn
  rw [norm_div, Real.norm_of_nonneg (zero_le_one.trans hn)]
  rcases hk.eq_or_lt with rfl | hk
  · exact (div_le_self (norm_nonneg _) hn).trans (le_max_right _ _)
  have hk' : 1 < (k : ℝ) := by exact_mod_cast hk
  have ht := Real.log_pos hk'
  have hc : ‖B k / Real.log k‖ ≤ C := hC ⟨k, rfl⟩
  rw [norm_div, Real.norm_of_nonneg ht.le] at hc
  have hlog := Real.log_le_log (zero_lt_one.trans hk') (Nat.cast_le.mpr hkn)
  exact (div_le_div_of_nonneg_left (norm_nonneg _) ht hlog).trans (hc.trans (le_max_left _ _))

private noncomputable def clock (n i : ℕ) := Real.log ((i : ℝ) + 1) / Real.log n

private theorem mem_cut {n i : ℕ} (hn : 1 < (n : ℝ)) (x : ℝ) :
    i ∈ range ⌊(n : ℝ) ^ x⌋₊ ↔ clock n i ≤ x := by
  have hn' := zero_lt_one.trans hn
  rw [mem_range, ← Nat.succ_le_iff, Nat.le_floor_iff (Real.rpow_nonneg hn'.le _),
    Nat.cast_succ, ← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hn' _),
    Real.log_rpow hn', clock, div_le_iff₀ (Real.log_pos hn)]

private theorem indicator_int (g : ℝ → ℝ) (hg : Continuous g) (t a b : ℝ) :
    IntervalIntegrable ((Set.Ici t).indicator g) volume a b :=
  intervalIntegrable_iff.mpr ((hg.intervalIntegrable a b).def'.indicator measurableSet_Ici)

private theorem indicator_eval (g g' : ℝ → ℝ) (hd : ∀ x, HasDerivAt g (g' x) x)
    (hg : Continuous g') {t v : ℝ} (ht : 0 ≤ t) (htv : t ≤ v) :
    (∫ x in (0 : ℝ)..v, (Set.Ici t).indicator g' x) = g v - g t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (indicator_int g' hg t 0 t) (indicator_int g' hg t t v)]
  have he : (∫ x in (0 : ℝ)..t, (Set.Ici t).indicator g' x) = ∫ _x in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le ht fun x hx => ?_
    exact Set.indicator_of_notMem (not_le.mpr hx.2) _
  rw [he, intervalIntegral.integral_zero, zero_add]
  refine (intervalIntegral.integral_congr_Ioo_of_le (g := g') htv ?_).trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hg.intervalIntegrable _ _))
  exact fun x hx => Set.indicator_of_mem hx.1.le _

private noncomputable def partialLaw (a : ℕ → ℝ) (n : ℕ) (u : ℝ) :=
  (∑ i ∈ range ⌊(n : ℝ) ^ u⌋₊, a i) / Real.log n

private theorem prefix_integral (a : ℕ → ℝ) (g g' : ℝ → ℝ) (hd : ∀ x, HasDerivAt g (g' x) x)
    (hg : Continuous g') {n : ℕ} (hn : 1 < (n : ℝ)) {v : ℝ} (hv : 0 ≤ v) :
    (∑ i ∈ range ⌊(n : ℝ) ^ v⌋₊, a i * g (clock n i)) / Real.log n =
      partialLaw a n v * g v - ∫ x in (0 : ℝ)..v, partialLaw a n x * g' x := by
  let d (i : ℕ) (x : ℝ) := (a i / Real.log n) * (Set.Ici (clock n i)).indicator g' x
  let s := range ⌊(n : ℝ) ^ v⌋₊
  have hdint : ∀ i ∈ s, IntervalIntegrable (d i) volume 0 v := by
    exact fun i _ => (indicator_int g' hg (clock n i) 0 v).const_mul _
  have split : (∫ x in (0 : ℝ)..v, partialLaw a n x * g' x) =
      ∫ x in (0 : ℝ)..v, ∑ i ∈ s, d i x := by
    apply intervalIntegral.integral_congr_Ioo_of_le hv
    intro x hx
    dsimp only [partialLaw]
    rw [Finset.sum_div, Finset.sum_mul]
    have sub : range ⌊(n : ℝ) ^ x⌋₊ ⊆ s :=
      range_mono (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn.le hx.2.le))
    refine Eq.trans ?_ (Finset.sum_subset (f := fun i => d i x) sub ?_)
    · refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [d]
      rw [Set.indicator_of_mem (show x ∈ Set.Ici (clock n i) from (mem_cut hn x).mp hi)]
    · intro i _ hi
      dsimp only [d]
      rw [Set.indicator_of_notMem
        (show x ∉ Set.Ici (clock n i) from mt (mem_cut hn x).mpr hi), mul_zero]
  rw [split, intervalIntegral.integral_finsetSum hdint]
  dsimp only [partialLaw, s, d]
  rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h0 : 0 ≤ clock n i := div_nonneg
    (Real.log_nonneg (by simp)) (Real.log_pos hn).le
  rw [intervalIntegral.integral_const_mul, indicator_eval g g' hd hg h0 ((mem_cut hn v).mp hi)]
  ring

private theorem prefix_DCT (a : ℕ → ℝ) (A : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, a i) / Real.log n) atTop (𝓝 A))
    (hf : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n ↦ partialLaw a n x) atTop (𝓝 (A * x)))
    (g' : ℝ → ℝ) (hg : Continuous g') {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..v, partialLaw a n x * g' x)
      atTop (𝓝 (∫ x in (0 : ℝ)..v, A * x * g' x)) := by
  obtain ⟨C, hC⟩ := scale_bound (fun k ↦ ∑ i ∈ range k, a i) A h
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ C * ‖g' x‖) ?_ ?_ ((continuous_const.mul hg.norm).intervalIntegrable _ _) ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hc : Continuous (fun x : ℝ ↦ (n : ℝ) ^ x) :=
      Real.continuous_const_rpow (by exact_mod_cast (Nat.ne_of_gt hn))
    have hm : Measurable (fun k : ℕ ↦ ∑ i ∈ range k, a i) := Measurable.of_discrete
    exact (((hm.comp hc.measurable.nat_floor).div_const _).mul hg.measurable).aestronglyMeasurable
  · filter_upwards [hC, eventually_gt_atTop 1] with n hn hn'
    have ho : (1 : ℝ) ≤ n := (show (1 : ℝ) < n by exact_mod_cast hn').le
    refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le hv] at hx
    have h1 : 1 ≤ ⌊(n : ℝ) ^ x⌋₊ :=
      (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
        (by simpa using Real.one_le_rpow ho hx.1.le)
    have h2 : ⌊(n : ℝ) ^ x⌋₊ ≤ n := by
      have hh := Real.rpow_le_rpow_of_exponent_le ho (hx.2.trans hv')
      rw [Real.rpow_one] at hh
      simpa using Nat.floor_mono hh
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hn _ h1 h2) (norm_nonneg _)
  · refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le hv] at hx
    exact (hf x hx.1.le).mul_const (g' x)

/-- Any continuously differentiable tilt of logarithmic time is admissible.
Only the growth of the cumulative sum is assumed, even for signed records. -/
theorem criticalTest (W : ℕ → ℝ) (α A : ℝ) (h0 : W 0 = 0)
    (h : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α) atTop (𝓝 A))
    (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (g g' : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt g (g' x) x) (hg : Continuous g') :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ range ⌊(n : ℝ) ^ v⌋₊,
        ((i : ℝ) + 1) ^ (-α) * (W (i + 1) - W i) *
        g (Real.log ((i : ℝ) + 1) / Real.log n)) / Real.log n)
      atTop (𝓝 (A * α * ∫ x in (0 : ℝ)..v, g x)) := by
  let a (i : ℕ) := ((i : ℝ) + 1) ^ (-α) * (W (i + 1) - W i)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have he := prefix_DCT a (A * α) (critical W α A h0 h) (criticalCutoff W α A h0 h) g' hg hv hv'
  have ht := ((criticalCutoff W α A h0 h v hv).mul_const (g v)).sub he
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := v) (u := fun x ↦ A * α * x) (u' := fun _ ↦ A * α)
    (v := g) (v' := g') (continuous_const.mul continuous_id).continuousOn hc.continuousOn
    (fun x _ => by simpa using (hasDerivAt_id' x).const_mul (A * α))
    (fun x _ => hd x) intervalIntegrable_const (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, mul_zero, zero_mul, sub_zero] at H
  rw [H, sub_sub_cancel] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact (prefix_integral a g g' hd hg (show 1 < (n : ℝ) by exact_mod_cast hn) hv).symm

private theorem shifted_weight (α z : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 1 < y) :
    (x / y) ^ (-(α + z / Real.log y)) =
    x ^ (-α) * Real.exp (z * (1 - Real.log x / Real.log y)) * y ^ α := by
  have hp := zero_lt_one.trans hy
  have hlog := (Real.log_pos hy).ne'
  rw [Real.rpow_def_of_pos (div_pos hx hp), Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos hp, Real.log_div hx.ne' hp.ne', ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- After normalization by the total record `L n`, the critical weight
shifted by `z / log n` has the exponential density in logarithmic time.
Here `W` is the cumulative value of a possibly signed observable. -/
theorem criticalShift (W L : ℕ → ℝ) (α c m : ℝ) (hc : 0 < c) (h0 : W 0 = 0)
    (hW : Tendsto (fun j : ℕ ↦ W j / (j : ℝ) ^ α) atTop (𝓝 (c * m)))
    (hL : Tendsto (fun j : ℕ ↦ L j / (j : ℝ) ^ α) atTop (𝓝 c))
    (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (z : ℝ) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ range ⌊(n : ℝ) ^ v⌋₊,
        (((i : ℝ) + 1) / n) ^ (-(α + z / Real.log n)) * (W (i + 1) - W i)) /
        L n / Real.log n) atTop (𝓝 (α * m * ∫ x in (0 : ℝ)..v, Real.exp (z * (1 - x)))) := by
  let g (x : ℝ) := Real.exp (z * (1 - x))
  let g' (x : ℝ) := g x * (-z)
  have hd : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    simpa [g', g] using (((hasDerivAt_id' x).const_sub 1).const_mul z).exp
  have hg : Continuous g' := by
    exact (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).mul continuous_const
  have hh := (criticalTest W α (c * m) h0 hW v hv hv' g g' hd hg).div hL hc.ne'
  rw [show (c * m * α * ∫ x in (0 : ℝ)..v, g x) / c =
      α * m * ∫ x in (0 : ℝ)..v, g x by field_simp] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  simp only [Pi.div_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [shifted_weight α z (by positivity) (show 1 < (n : ℝ) by exact_mod_cast hn)]
  simp only [g, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end Sandpile.Times

end

end Papers.sandpile_density
