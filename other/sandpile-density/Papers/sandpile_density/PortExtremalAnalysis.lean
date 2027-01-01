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
public import Papers.sandpile_density.PortOrdinary
public import Papers.sandpile_density.PortTip

/-! # Finite superlevel sets and dyadic estimates for topplings

Section 7 of *Where and when does a typical toppling occur?* groups the
superlevel sets by their cardinality. The sorted values below count strict
superlevels even in the presence of ties. A finite grid then captures all
levels needed for the coarea sum. The estimates on powers and exponential
tilts are used for critical time weights and the early dyadic blocks.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology Asymptotics Finset MeasureTheory

namespace Sandpile.Extremal

/-- Finite Cauchy–Schwarz inequality proved directly via Lagrange's identity. -/
theorem cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∀ i, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      a i ^ 2 * (∑ j ∈ s, b j ^ 2) - 2 * (a i * b i) * (∑ j ∈ s, a j * b j) +
        b i ^ 2 * (∑ j ∈ s, a j ^ 2) := by
    intro i
    have hexp : ∀ j, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 - 2 * (a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2 := by
      intro j; ring
    rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hid : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Finite Cauchy–Schwarz against the constant function `1`. -/
theorem sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have h := cauchy_schwarz_finset s a (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  linarith

/-- Shifted telescoping upper bound for nonnegative sequences:
`∑_{k=0}^K (a (k + b) - a k) ≤ ∑_{j=0}^{b-1} a (K + 1 + j)`. -/
theorem shifted_telescope_le (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (K b : ℕ) :
    ∑ k ∈ range (K + 1), (a (k + b) - a k) ≤ ∑ j ∈ range b, a (K + 1 + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hsplit : ∑ k ∈ range (K + 1), (a (k + (b + 1)) - a k) =
        (∑ k ∈ range (K + 1), (a (k + b + 1) - a (k + b))) +
          ∑ k ∈ range (K + 1), (a (k + b) - a k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : k + (b + 1) = k + b + 1 := by omega
      rw [this]
      ring
    have htel : ∑ k ∈ range (K + 1), (a (k + b + 1) - a (k + b)) =
        a (K + 1 + b) - a b := by
      simpa only [Nat.zero_add,
        show ∀ i : ℕ, i + 1 + b = i + b + 1 from fun i => by omega] using
        sum_range_sub (fun k : ℕ => a (k + b)) (K + 1)
    rw [hsplit, htel, Finset.sum_range_succ (n := b)]
    linarith [ha b]

/-- Dyadic geometric sum for a positive exponent `r > 0`. -/
theorem geom_sum_rpow_pos {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∑ k ∈ range (K + 1), ((2 ^ k : ℕ) : ℝ) ^ r ≤
      (2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1) * ((2 ^ K : ℕ) : ℝ) ^ r := by
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ r := by
    rw [← Real.one_rpow r]
    exact Real.rpow_lt_rpow zero_le_one one_lt_two hr
  have hden : 0 < (2 : ℝ) ^ r - 1 := sub_pos.mpr h2gt
  induction K with
  | zero =>
    simp only [Nat.zero_add, range_one, sum_singleton, pow_zero, Nat.cast_one,
      Real.one_rpow, mul_one]
    rw [le_div_iff₀ hden]
    linarith
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hstep : ((2 ^ (K + 1) : ℕ) : ℝ) ^ r = (2 : ℝ) ^ r * ((2 ^ K : ℕ) : ℝ) ^ r := by
      have hcast : ((2 ^ (K + 1) : ℕ) : ℝ) = (2 : ℝ) * ((2 ^ K : ℕ) : ℝ) := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
      rw [hcast, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
        Real.rpow_def_of_pos (by positivity),
        Real.log_mul (by positivity) (by positivity), add_mul, Real.exp_add]
    have halg : (2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1) * ((2 ^ K : ℕ) : ℝ) ^ r +
        (2 : ℝ) ^ r * ((2 ^ K : ℕ) : ℝ) ^ r =
        (2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1) * ((2 : ℝ) ^ r * ((2 ^ K : ℕ) : ℝ) ^ r) := by
      field_simp [hden.ne']
      ring
    rw [hstep]
    linarith

/-- Dyadic geometric sum for a negative exponent `-r` (`r > 0`). -/
theorem geom_sum_rpow_neg {r : ℝ} (hr : 0 < r) (a b : ℕ) :
    ∑ k ∈ Ico a b, ((2 ^ k : ℕ) : ℝ) ^ (-r) ≤
      (1 / (1 - (2 : ℝ) ^ (-r))) * ((2 ^ a : ℕ) : ℝ) ^ (-r) := by
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ r := by
    rw [← Real.one_rpow r]
    exact Real.rpow_lt_rpow zero_le_one one_lt_two hr
  have h2neg : (2 : ℝ) ^ (-r) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ h2gt
  have hden : 0 < 1 - (2 : ℝ) ^ (-r) := sub_pos.mpr h2neg
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty_of_le hab, Finset.sum_empty]
    exact mul_nonneg (div_nonneg zero_le_one hden.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · push Not at hab
    obtain ⟨m, rfl⟩ : ∃ m, b = a + (m + 1) := ⟨b - a - 1, by omega⟩
    induction m generalizing a with
    | zero =>
      simp only [Nat.zero_add]
      have hico : Ico a (a + 1) = {a} := by
        ext x; simp
      rw [hico, Finset.sum_singleton]
      have h1 : (1 : ℝ) ≤ 1 / (1 - (2 : ℝ) ^ (-r)) := by
        rw [le_div_iff₀ hden]
        have : 0 < (2 : ℝ) ^ (-r) := Real.rpow_pos_of_pos zero_lt_two _
        linarith
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (2 ^ a)) (-r)]
    | succ m ih =>
      have hsplit : Ico a (a + (m + 1 + 1)) = insert a (Ico (a + 1) (a + 1 + (m + 1))) := by
        ext x; simp [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : a ∉ Ico (a + 1) (a + 1 + (m + 1)) := by simp [Finset.mem_Ico]
      rw [hsplit, Finset.sum_insert hnot]
      have hih := ih (a + 1) (by omega)
      have hstep : ((2 ^ (a + 1) : ℕ) : ℝ) ^ (-r) =
          (2 : ℝ) ^ (-r) * ((2 ^ a : ℕ) : ℝ) ^ (-r) := by
        have hcast : ((2 ^ (a + 1) : ℕ) : ℝ) = (2 : ℝ) * ((2 ^ a : ℕ) : ℝ) := by
          rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        rw [hcast, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
          Real.rpow_def_of_pos (by positivity),
          Real.log_mul (by positivity) (by positivity), add_mul, Real.exp_add]
      have halg : ((2 ^ a : ℕ) : ℝ) ^ (-r) +
          (1 / (1 - (2 : ℝ) ^ (-r))) * ((2 : ℝ) ^ (-r) * ((2 ^ a : ℕ) : ℝ) ^ (-r)) =
          (1 / (1 - (2 : ℝ) ^ (-r))) * ((2 ^ a : ℕ) : ℝ) ^ (-r) := by
        field_simp [hden.ne']
        ring
      rw [hstep] at hih
      linarith

/-- Self-contained monotonicity of `rpow` for nonpositive exponents. -/
theorem rpow_nonpos_antitone {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  have hy : 0 < y := hx.trans_le hxy
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Real.log_le_log hx hxy) hz)

/-- Elementary interpolation `r ^ s ≤ q ^ s + q ^ (s - 2) * r ^ 2` for `0 ≤ s ≤ 2`. -/
theorem rpow_interp_le {r q s : ℝ} (hr : 0 ≤ r) (hq : 0 < q) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    r ^ s ≤ q ^ s + q ^ (s - 2) * r ^ 2 := by
  rcases le_or_gt r q with hrq | hqr
  · have h1 : r ^ s ≤ q ^ s := Real.rpow_le_rpow hr hrq hs0
    have h2 : 0 ≤ q ^ (s - 2) * r ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hq.le _) (sq_nonneg r)
    linarith
  · have hrpos : 0 < r := hq.trans hqr
    have h2s : 0 ≤ 2 - s := by linarith
    have h1 : q ^ (2 - s) ≤ r ^ (2 - s) := Real.rpow_le_rpow hq.le hqr.le h2s
    have h2 : q ^ (s - 2) * (q ^ (2 - s) * r ^ s) ≤ q ^ (s - 2) * (r ^ (2 - s) * r ^ s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr _))
        (Real.rpow_nonneg hq.le _)
    have hqprod : q ^ (s - 2) * q ^ (2 - s) = 1 := by
      rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hq, ← Real.exp_add]
      have : Real.log q * (s - 2) + Real.log q * (2 - s) = 0 := by ring
      rw [this, Real.exp_zero]
    have hrprod : r ^ (2 - s) * r ^ s = r ^ 2 := by
      rw [Real.rpow_def_of_pos hrpos, Real.rpow_def_of_pos hrpos, ← Real.exp_add]
      have : Real.log r * (2 - s) + Real.log r * s = Real.log r * 2 := by ring
      rw [this, ← Real.rpow_def_of_pos hrpos, Real.rpow_two]
    have h3 : r ^ s ≤ q ^ (s - 2) * r ^ 2 := by
      calc r ^ s = (q ^ (s - 2) * q ^ (2 - s)) * r ^ s := by rw [hqprod, one_mul]
        _ = q ^ (s - 2) * (q ^ (2 - s) * r ^ s) := by ring
        _ ≤ q ^ (s - 2) * (r ^ (2 - s) * r ^ s) := h2
        _ = q ^ (s - 2) * r ^ 2 := by rw [hrprod]
    linarith [Real.rpow_nonneg hq.le s]

/-- Elementary exponential lower bound `1 + u ≤ exp u` for `u ≥ 0`. -/
theorem one_add_le_exp {u : ℝ} (_hu : 0 ≤ u) : 1 + u ≤ Real.exp u := by
  simpa only [add_comm] using Real.add_one_le_exp u

/-- Explicit polynomial domination of any nonnegative power of `log q` for `q ≥ 1`. -/
theorem log_rpow_le_const_rpow {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → (Real.log q) ^ s ≤ C * q ^ ε := by
  rcases hs.eq_or_lt with rfl | hspos
  · refine ⟨1, zero_lt_one, fun q hq => ?_⟩
    rw [Real.rpow_zero, one_mul]
    exact Real.one_le_rpow hq hε.le
  · let δ := ε / s
    have hδ : 0 < δ := div_pos hε hspos
    refine ⟨δ ^ (-s), Real.rpow_pos_of_pos hδ _, fun q hq => ?_⟩
    have hqpos : 0 < q := zero_lt_one.trans_le hq
    have hlognn : 0 ≤ Real.log q := Real.log_nonneg hq
    have hlin : δ * Real.log q ≤ q ^ δ := by
      have h1 := one_add_le_exp (mul_nonneg hδ.le hlognn)
      rw [Real.rpow_def_of_pos hqpos, mul_comm (Real.log q) δ]
      linarith
    have hbound : Real.log q ≤ δ⁻¹ * q ^ δ := by
      rw [← mul_le_mul_iff_right₀ hδ, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      exact hlin
    have hpow := Real.rpow_le_rpow hlognn hbound hs
    have hrhs : (δ⁻¹ * q ^ δ) ^ s = δ ^ (-s) * q ^ ε := by
      have h1 : 0 < δ⁻¹ := inv_pos.mpr hδ
      have h2 : 0 < q ^ δ := Real.rpow_pos_of_pos hqpos δ
      rw [Real.rpow_def_of_pos (mul_pos h1 h2), Real.log_mul h1.ne' h2.ne', add_mul,
        Real.exp_add, ← Real.rpow_def_of_pos h1, ← Real.rpow_def_of_pos h2,
        ← Real.rpow_mul hqpos.le, show δ * s = ε by unfold δ; field_simp,
        Real.rpow_neg hδ.le, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos hδ,
        Real.log_inv, neg_mul, Real.exp_neg]
    exact hpow.trans_eq hrhs

/-- Convex Lipschitz bound for `t ↦ t ^ p` (`p ≥ 1`) on `0 ≤ x ≤ y`. -/
theorem rpow_sub_le_lip {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ p - x ^ p ≤ p * y ^ (p - 1) * (y - x) := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  rcases hx.eq_or_lt with rfl | hxpos
  · have hypos : 0 < y := hlt
    rw [Real.zero_rpow hppos.ne', sub_zero, sub_zero]
    have hmul : y ^ (p - 1) * y = y ^ p := by
      rw [Real.rpow_def_of_pos hypos, Real.rpow_def_of_pos hypos]
      conv_lhs => rhs; rw [← Real.exp_log hypos]
      rw [← Real.exp_add]
      congr 1; ring
    rw [mul_assoc, hmul]
    nlinarith [Real.rpow_pos_of_pos hypos p]
  · have hypos : 0 < y := hxpos.trans hlt
    let a := Real.log x
    let b := Real.log y
    have hab : a ≤ b := Real.log_le_log hxpos hlt.le
    let F : ℝ → ℝ := fun u => p * y ^ (p - 1) * Real.exp u - Real.exp (u * p)
    let F' : ℝ → ℝ := fun u => p * y ^ (p - 1) * Real.exp u - Real.exp (u * p) * p
    have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F (F' u) u := fun u _ => by
      have h1 : HasDerivAt (fun t : ℝ => p * y ^ (p - 1) * Real.exp t)
          (p * y ^ (p - 1) * Real.exp u) u := by
        simpa only [mul_one] using ((hasDerivAt_id' u).exp).const_mul (p * y ^ (p - 1))
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * p)) (Real.exp (u * p) * p) u := by
        simpa only [one_mul] using ((hasDerivAt_id' u).mul_const p).exp
      exact h1.sub h2
    have hcont : Continuous F' := by
      have ce : Continuous Real.exp :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_id' t).exp.continuousAt
      exact (continuous_const.mul ce).sub ((ce.comp (continuous_id.mul continuous_const)).mul
        continuous_const)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ u in a..b, F' u := by
      refine intervalIntegral.integral_nonneg hab fun u hu => ?_
      dsimp only [F']
      have hsplit : Real.exp (u * p) = Real.exp u * Real.exp (u * (p - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hle : Real.exp (u * (p - 1)) ≤ y ^ (p - 1) := by
        rw [Real.rpow_def_of_pos hypos]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.2 (by linarith))
      rw [hsplit]
      have h1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hppos.le (Real.exp_pos u).le)
      linarith
    rw [heq] at hnn
    dsimp only [F, a, b] at hnn
    rw [Real.exp_log hxpos, Real.exp_log hypos, ← Real.rpow_def_of_pos hxpos,
      ← Real.rpow_def_of_pos hypos] at hnn
    linarith

/-- Uniform Lipschitz estimate for the exponential tilt `z ↦ exp (z * (1 - x))`. -/
theorem exp_lip_on_Icc {Λ z₁ z₂ x : ℝ} (hΛ : 0 ≤ Λ) (hz₁ : |z₁| ≤ Λ) (hz₂ : |z₂| ≤ Λ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp (z₁ * (1 - x)) - Real.exp (z₂ * (1 - x))| ≤ Real.exp Λ * |z₁ - z₂| := by
  have aux : ∀ a b : ℝ, a ≤ b → |a| ≤ Λ → |b| ≤ Λ →
      Real.exp (b * (1 - x)) - Real.exp (a * (1 - x)) ≤ Real.exp Λ * (b - a) := by
    intro a b hab ha hb
    let F : ℝ → ℝ := fun t => Real.exp Λ * t - Real.exp (t * (1 - x))
    let F' : ℝ → ℝ := fun t => Real.exp Λ - Real.exp (t * (1 - x)) * (1 - x)
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (F' t) t := fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp Λ * u) (Real.exp Λ) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (Real.exp Λ)
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (u * (1 - x)))
          (Real.exp (t * (1 - x)) * (1 - x)) t := by
        simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (1 - x)).exp
      exact h1.sub h2
    have hcont : Continuous F' := by
      have ce : Continuous Real.exp :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_id' t).exp.continuousAt
      exact continuous_const.sub
        ((ce.comp (continuous_id.mul continuous_const)).mul continuous_const)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ t in a..b, F' t := by
      refine intervalIntegral.integral_nonneg hab fun t ht => ?_
      dsimp only [F']
      have htΛ : t ≤ Λ := ht.2.trans (le_abs_self b |>.trans hb)
      have hmul : t * (1 - x) ≤ Λ := by nlinarith
      have hexp : Real.exp (t * (1 - x)) ≤ Real.exp Λ := Real.exp_le_exp.mpr hmul
      nlinarith [Real.exp_pos (t * (1 - x))]
    rw [heq] at hnn
    dsimp only [F] at hnn
    linarith
  rcases le_total z₁ z₂ with h | h
  · have hge : Real.exp (z₁ * (1 - x)) ≤ Real.exp (z₂ * (1 - x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by linarith))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux z₁ z₂ h hz₁ hz₂
  · have hge : Real.exp (z₂ * (1 - x)) ≤ Real.exp (z₁ * (1 - x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by linarith))
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux z₂ z₁ h hz₂ hz₁

/-- Finite-set version of `Filter.Eventually`: simultaneous eventual validity
over all elements of a `Finset`. -/
theorem eventually_ball_finset {α β : Type*} {l : Filter α} (s : Finset β)
    (P : β → α → Prop) (h : ∀ b ∈ s, ∀ᶠ a in l, P b a) :
    ∀ᶠ a in l, ∀ b ∈ s, P b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hb => absurd hb (by simp)
  | @insert x s hx ih =>
    have hx' := h x (Finset.mem_insert_self x s)
    have hs' := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    filter_upwards [hx', hs'] with a hxa hsa b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hxa
    · exact hsa b hb'

/-- Helper: splitting a `Finset` sum by a predicate `p`. -/
theorem sum_filter_split {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) :
    (∑ x ∈ s.filter p, f x) + ∑ x ∈ s.filter (fun x => ¬ p x), f x = ∑ x ∈ s, f x := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x <;> simp [hx]

/-- Helper: splitting a `Finset` cardinality by a predicate `p`. -/
theorem card_filter_split {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h : (∑ x ∈ s.filter p, (1 : ℕ)) + ∑ x ∈ s.filter (fun x => ¬ p x), (1 : ℕ) =
      ∑ x ∈ s, (1 : ℕ) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : p x <;> simp [hx]
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h

/-- Monotonicity of a sequence from adjacent comparisons. -/
theorem antitone_of_succ_le (v : ℕ → ℝ) (h : ∀ i, v (i + 1) ≤ v i) {i j : ℕ} (hij : i ≤ j) :
    v j ≤ v i := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => exact (h m).trans ih

/-- Monotonicity (nondecreasing) on an initial segment `0..r`. -/
theorem monotone_on_prefix (s : ℕ → ℝ) (r : ℕ) (h : ∀ i < r, s i ≤ s (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : s i ≤ s j := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih => exact (ih (by omega)).trans (h m (by omega))

/-- Abel summation identity for a sequence vanishing at `M`:
`∑_{i < M} v i = ∑_{i < M} (i + 1) * (v i - v (i + 1))`. -/
theorem sum_eq_sum_mul_diff (v : ℕ → ℝ) (M : ℕ) (hM : v M = 0) :
    ∑ i ∈ range M, v i = ∑ i ∈ range M, ((i : ℝ) + 1) * (v i - v (i + 1)) := by
  have aux : ∀ n : ℕ, ∑ i ∈ range n, ((i : ℝ) + 1) * (v i - v (i + 1)) =
      (∑ i ∈ range n, v i) - (n : ℝ) * v n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [aux M, hM, mul_zero, sub_zero]

private lemma sorted_desc_insert_anti {v : ℕ → ℝ} {p : ℕ} {x : ℝ}
    (hanti : ∀ i, v (i + 1) ≤ v i)
    (hlt_p : ∀ i < p, x < v i) (hge_p : ∀ i, p ≤ i → v i ≤ x) (i : ℕ) :
    (if i + 1 < p then v (i + 1) else if i + 1 = p then x else v (i + 1 - 1)) ≤
      (if i < p then v i else if i = p then x else v (i - 1)) := by
  by_cases h1 : i + 1 < p
  · have h2 : i < p := by omega
    rw [ite_eq_left h1, ite_eq_left h2]
    exact hanti i
  · by_cases h2 : i + 1 = p
    · have h3 : i < p := by omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      exact (hlt_p i h3).le
    · by_cases h3 : i = p
      · have h4 : ¬ i < p := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h4, ite_eq_left h3]
        have : i + 1 - 1 = p := by omega
        rw [this]
        exact hge_p p le_rfl
      · have h4 : ¬ i < p := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h4, ite_eq_right h3]
        have : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [this]
        exact hanti (i - 1)

/-- Self-contained decreasing sort of positive values on a finite set `D`,
characterized by its exact superlevel cardinalities and sum preservation. -/
theorem exists_sorted_desc {α : Type*} (D : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ D, 0 < f x) :
    ∃ v : ℕ → ℝ,
      (∀ i, v (i + 1) ≤ v i) ∧
      (∀ i ≥ D.card, v i = 0) ∧
      (∑ x ∈ D, f x = ∑ i ∈ range D.card, v i) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ k : ℕ,
        k ≤ (D.filter (fun x => t < f x)).card ↔ k = 0 ∨ (k ≤ D.card ∧ t < v (k - 1))) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp, fun t ht k => ?_⟩
    simp only [Finset.filter_empty, Finset.card_empty, Nat.le_zero]
    constructor
    · intro hk; exact Or.inl hk
    · rintro (rfl | ⟨hk, hlt⟩)
      · rfl
      · linarith
  | @insert a D ha ih =>
    have hfD : ∀ x ∈ D, 0 < f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a D)
    obtain ⟨v, hanti, hzero, hsum, hcard⟩ := ih hfD
    let x := f a
    let p := (D.filter (fun y => x < f y)).card
    have hpM : p ≤ D.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hlt_p : ∀ i < p, x < v i := by
      intro i hi
      have h1 := (hcard x hfa.le (i + 1)).mp (by omega)
      rcases h1 with h0 | ⟨_, hv⟩
      · omega
      · simpa using hv
    have hge_p : ∀ i, p ≤ i → v i ≤ x := by
      intro i hi
      by_contra hlt
      push Not at hlt
      have hiM : i < D.card := by
        by_contra hge
        push Not at hge
        rw [hzero i hge] at hlt
        linarith
      have h1 := (hcard x hfa.le (i + 1)).mpr (Or.inr ⟨by omega, by simpa using hlt⟩)
      omega
    let v' : ℕ → ℝ := fun i => if i < p then v i else if i = p then x else v (i - 1)
    have hcard_ins : (insert a D).card = D.card + 1 := by
      have : (∑ _ ∈ insert a D, (1 : ℕ)) = 1 + ∑ _ ∈ D, (1 : ℕ) := Finset.sum_insert ha
      simpa only [Finset.sum_const, smul_eq_mul, mul_one, add_comm] using this
    refine ⟨v', sorted_desc_insert_anti hanti hlt_p hge_p, ?_, ?_, ?_⟩
    · intro i hi
      rw [hcard_ins] at hi
      dsimp only [v']
      have h1 : ¬ i < p := by omega
      have h2 : i ≠ p := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      exact hzero (i - 1) (by omega)
    · rw [Finset.sum_insert ha, hsum, hcard_ins]
      have hsplit : ∑ i ∈ range (D.card + 1), v' i =
          (∑ i ∈ range p, v' i) + v' p + ∑ i ∈ Ico (p + 1) (D.card + 1), v' i := by
        have h1 : range (D.card + 1) = range (p + 1) ∪ Ico (p + 1) (D.card + 1) := by
          ext j; simp [Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (range (p + 1)) (Ico (p + 1) (D.card + 1)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
          omega
        rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hleft : ∑ i ∈ range p, v' i = ∑ i ∈ range p, v i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only [v']
        rw [ite_eq_left (Finset.mem_range.mp hi)]
      have hmid : v' p = x := by
        dsimp only [v']
        rw [ite_eq_right (lt_irrefl p), ite_eq_left rfl]
      have hright : ∑ i ∈ Ico (p + 1) (D.card + 1), v' i = ∑ j ∈ Ico p D.card, v j := by
        have hbij : ∑ j ∈ Ico p D.card, v j = ∑ j ∈ Ico p D.card, v' (j + 1) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := (Finset.mem_Ico.mp hj).1
          dsimp only [v']
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp
        rw [hbij]
        have hshift : ∀ m : ℕ, ∑ i ∈ Ico (p + 1) (p + 1 + m), v' i =
            ∑ j ∈ Ico p (p + m), v' (j + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have hA : Ico (p + 1) (p + 1 + (m + 1)) =
                insert (p + 1 + m) (Ico (p + 1) (p + 1 + m)) := by
              ext j; simp [Finset.mem_Ico]; omega
            have hB : Ico p (p + (m + 1)) = insert (p + m) (Ico p (p + m)) := by
              ext j; simp [Finset.mem_Ico]; omega
            rw [hA, Finset.sum_insert (by simp [Finset.mem_Ico]),
              hB, Finset.sum_insert (by simp [Finset.mem_Ico]), ihm]
            have : p + 1 + m = p + m + 1 := by omega
            rw [this]
        have heq : D.card = p + (D.card - p) := by omega
        have heq1 : D.card + 1 = p + 1 + (D.card - p) := by omega
        conv_lhs => rw [heq1]
        conv_rhs => rw [heq]
        exact hshift (D.card - p)
      have hDsplit : ∑ i ∈ range D.card, v i = (∑ i ∈ range p, v i) + ∑ j ∈ Ico p D.card, v j := by
        have h1 : range D.card = range p ∪ Ico p D.card := by
          ext j; simp [Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (range p) (Ico p D.card) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
          omega
        rw [h1, Finset.sum_union hdisj]
      rw [hsplit, hleft, hmid, hright, hDsplit]
      ring
    · intro t ht k
      rw [hcard_ins]
      let c := (D.filter (fun y => t < f y)).card
      have hcM : c ≤ D.card := Finset.card_le_card (Finset.filter_subset _ _)
      by_cases htx : t < x
      · have hfilt : ((insert a D).filter (fun y => t < f y)).card = c + 1 := by
          rw [Finset.filter_insert, ite_eq_left htx]
          have hna : a ∉ D.filter (fun y => t < f y) := fun h => ha (Finset.mem_filter.mp h).1
          have : (∑ _ ∈ insert a (D.filter (fun y => t < f y)), (1 : ℕ)) =
              1 + ∑ _ ∈ D.filter (fun y => t < f y), (1 : ℕ) := Finset.sum_insert hna
          simpa only [Finset.sum_const, smul_eq_mul, mul_one, add_comm] using this
        have hpc : p ≤ c := by
          refine Finset.card_le_card fun y hy => ?_
          have hy' := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hy'.1, htx.trans hy'.2⟩
        rw [hfilt]
        constructor
        · intro hk
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact Or.inl rfl
          · refine Or.inr ⟨by omega, ?_⟩
            dsimp only [v']
            by_cases h1 : k - 1 < p
            · rw [ite_eq_left h1]; exact htx.trans (hlt_p (k - 1) h1)
            · by_cases h2 : k - 1 = p
              · rw [ite_eq_right h1, ite_eq_left h2]; exact htx
              · rw [ite_eq_right h1, ite_eq_right h2]
                have hk' : k - 1 ≤ c := by omega
                rcases (hcard t ht (k - 1)).mp hk' with h0 | ⟨_, hv⟩
                · omega
                · exact hv
        · rintro (rfl | ⟨hkM, htv⟩)
          · exact Nat.zero_le _
          · rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · exact Nat.zero_le _
            · dsimp only [v'] at htv
              by_cases h1 : k - 1 < p
              · omega
              · by_cases h2 : k - 1 = p
                · omega
                · rw [ite_eq_right h1, ite_eq_right h2] at htv
                  have hsub := (hcard t ht (k - 1)).mpr (Or.inr ⟨by omega, htv⟩)
                  omega
      · push Not at htx
        have hfilt : ((insert a D).filter (fun y => t < f y)).card = c := by
          rw [Finset.filter_insert, ite_eq_right (not_lt.mpr htx)]
        have hcp : c ≤ p := by
          refine Finset.card_le_card fun y hy => ?_
          have hy' := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hy'.1, lt_of_le_of_lt htx hy'.2⟩
        rw [hfilt]
        constructor
        · intro hk
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact Or.inl rfl
          · have h1 : k - 1 < p := by omega
            refine Or.inr ⟨by omega, ?_⟩
            dsimp only [v']
            rw [ite_eq_left h1]
            rcases (hcard t ht k).mp hk with h0 | ⟨_, hv⟩
            · omega
            · exact hv
        · rintro (rfl | ⟨hkM, htv⟩)
          · exact Nat.zero_le _
          · rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · exact Nat.zero_le _
            · dsimp only [v'] at htv
              by_cases h1 : k - 1 < p
              · rw [ite_eq_left h1] at htv
                exact (hcard t ht k).mpr (Or.inr ⟨by omega, htv⟩)
              · by_cases h2 : k - 1 = p
                · rw [ite_eq_right h1, ite_eq_left h2] at htv
                  linarith
                · rw [ite_eq_right h1, ite_eq_right h2] at htv
                  have := hge_p (k - 1 - 1) (by omega)
                  linarith

/-- Self-contained monotone grid on `[t₀, t₀ + h]` containing every value of `f` on `S`
lying strictly inside `(t₀, t₀ + h)`. -/
theorem exists_monotone_grid {α : Type*} (S : Finset α) (f : α → ℝ)
    (t₀ h : ℝ) (hh : 0 ≤ h) :
    ∃ (r : ℕ) (s : ℕ → ℝ),
      s 0 = t₀ ∧ s r = t₀ + h ∧
      (∀ i < r, s i ≤ s (i + 1)) ∧
      (∀ x ∈ S, t₀ < f x → f x < t₀ + h → ∃ j ≤ r, s j = f x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun i => if i = 0 then t₀ else t₀ + h, by simp, by simp, ?_, by simp⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [hh]
  | @insert a S ha ih =>
    obtain ⟨r, s, hs0, hsr, hmono, hmem⟩ := ih
    by_cases hrange : t₀ < f a ∧ f a < t₀ + h
    · let y := f a
      have hex : ∃ p ≤ r, y ≤ s p := ⟨r, le_rfl, hrange.2.le.trans_eq hsr.symm⟩
      let p := Nat.find hex
      have hp_spec : p ≤ r ∧ y ≤ s p := Nat.find_spec hex
      have hp_pos : 0 < p := by
        by_contra h0
        have : p = 0 := by omega
        have hle := hp_spec.2
        rw [this, hs0] at hle
        linarith [hrange.1]
      have hp_lt : ∀ i < p, s i < y := by
        intro i hi
        by_contra hge
        push Not at hge
        exact Nat.find_min hex hi ⟨by omega, hge⟩
      let s' : ℕ → ℝ := fun i => if i < p then s i else if i = p then y else s (i - 1)
      refine ⟨r + 1, s', ?_, ?_, ?_, ?_⟩
      · dsimp only [s']; rw [ite_eq_left hp_pos, hs0]
      · dsimp only [s']
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simpa using hsr
      · intro i hi
        dsimp only [s']
        by_cases h1 : i + 1 < p
        · rw [ite_eq_left (by omega), ite_eq_left h1]
          exact hmono i (by omega)
        · by_cases h2 : i + 1 = p
          · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2]
            exact (hp_lt i (by omega)).le
          · by_cases h3 : i = p
            · rw [ite_eq_right (by omega), ite_eq_left h3, ite_eq_right h1, ite_eq_right h2]
              have : i + 1 - 1 = p := by omega
              rw [this]
              exact hp_spec.2
            · rw [ite_eq_right (by omega), ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]
              have : i + 1 - 1 = (i - 1) + 1 := by omega
              rw [this]
              exact hmono (i - 1) (by omega)
      · intro x hx hlo hhi
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · refine ⟨p, by omega, ?_⟩
          dsimp only [s']
          rw [ite_eq_right (lt_irrefl p), ite_eq_left rfl]
        · obtain ⟨j, hjr, hsj⟩ := hmem x hxS hlo hhi
          by_cases hjp : j < p
          · refine ⟨j, by omega, ?_⟩
            dsimp only [s']; rw [ite_eq_left hjp, hsj]
          · refine ⟨j + 1, by omega, ?_⟩
            dsimp only [s']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            simpa using hsj
    · refine ⟨r, s, hs0, hsr, hmono, fun x hx hlo hhi => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact (hrange ⟨hlo, hhi⟩).elim
      · exact hmem x hxS hlo hhi

end Sandpile.Extremal

end

end Papers.sandpile_density
