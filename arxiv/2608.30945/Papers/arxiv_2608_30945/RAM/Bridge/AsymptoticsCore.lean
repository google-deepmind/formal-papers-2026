/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.AlmostLinearFlow

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Asymptotic lemmas for the almost-linear running-time proofs

This file develops the real-analysis tools that turn sums of per-call flow bounds
`MinCostFlow.timeBound K ε I = K · n + (m + 2) ^ (1 + ε m) · log (U + 2) · log (C + 2)`
into the target running-time bounds of Propositions 3.2, 3.6 and 5.9 in
`Papers.arxiv_2608_30945.Statement.RunningTime`.

Main components:
* **Sub-polynomial witnesses and tail suprema** (`SubpolyWitness`, `tailSup`): replace an
  arbitrary `ε → 0` (which may take large positive or negative values on small inputs) by a
  nonnegative, antitone upper bound `tailSup ε → 0`.
* **Change of variable** (`exists_rpow_change_of_var_gen`, `exists_rpow_change_of_var`,
  `exists_rpow_change_of_var_sq`): if `y ≤ a * x + b`, then
  `(y + 2) ^ (p + ε y) ≤ K' * (x + 2) ^ (p + ε' x)` for `p ≥ 1`, with `K' ≥ 1` and
  `0 ≤ ε' → 0` depending only on `ε, p, a, b`.
* **Logarithm absorption** (`logExp`, `log_add_two_le_rpow`, `log_poly_le_rpow`,
  `rpow_mul_log_le`, `rpow_mul_log_mul_log_le`): `log (y + 2)` for polynomially bounded `y` is
  absorbed into `(x + 2) ^ logExp x` where `logExp x = 1 / √(log (x + 2)) → 0`.
* **Closure lemmas**: finite maxima, sums, products, finite sums over `Finset` / `List`, and
  exponent shifts from `1 + ε` to `2 + ε`.

The per-instance and per-proposition bounds built from these tools live in
`Papers.arxiv_2608_30945.RAM.Bridge.Asymptotics`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Filter Topology Finset

/-! ## Sub-polynomial witnesses and tail suprema -/

/-- A witness `(K', ε')` for a predicate `P K' ε'`, bundling `1 ≤ K'`, nonnegativity of `ε'`,
`ε' → 0`, and the bound `P K' ε'`. -/
structure SubpolyWitness (P : ℝ → (ℕ → ℝ) → Prop) (K' : ℝ) (ε' : ℕ → ℝ) : Prop where
  /-- The constant multiplier is at least `1`. -/
  one_le : 1 ≤ K'
  /-- The sub-polynomial exponent is everywhere nonnegative. -/
  nonneg : ∀ x, 0 ≤ ε' x
  /-- The sub-polynomial exponent tends to `0`. -/
  tendsto : Tendsto ε' atTop (𝓝 0)
  /-- The bound itself holds for `K'` and `ε'`. -/
  bound : P K' ε'

/-- The constant factor of a `SubpolyWitness` is strictly positive. -/
theorem SubpolyWitness.pos {P : ℝ → (ℕ → ℝ) → Prop} {K' : ℝ} {ε' : ℕ → ℝ}
    (h : SubpolyWitness P K' ε') : 0 < K' :=
  lt_of_lt_of_le zero_lt_one h.one_le

/-- The constant factor of a `SubpolyWitness` is nonnegative. -/
theorem SubpolyWitness.nonneg_const {P : ℝ → (ℕ → ℝ) → Prop} {K' : ℝ} {ε' : ℕ → ℝ}
    (h : SubpolyWitness P K' ε') : 0 ≤ K' :=
  le_of_lt h.pos

/-- Nonnegative tail supremum of `ε`: `tailSup ε n = ⨆ k, max 0 (ε (n + k))`. -/
noncomputable def tailSup (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  ⨆ k : ℕ, max 0 (ε (n + k))

/-- If `ε → 0`, then `max 0 (ε ·)` is bounded above on all of `ℕ`. -/
private theorem exists_upper_bound_of_tendsto {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, max 0 (ε m) ≤ M := by
  have h1 : ∀ᶠ m in atTop, ε m < 1 := hε.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at h1
  obtain ⟨N, hN⟩ := h1
  let hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let B : ℝ := max 1 ((Finset.range (N + 1)).sup' hne (fun m => max 0 (ε m)))
  have h1B : 1 ≤ B := le_max_left _ _
  refine ⟨B, le_trans zero_le_one h1B, fun m => ?_⟩
  by_cases hm : m < N
  · have hmem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hm)
    exact le_trans (Finset.le_sup' (f := fun j => max 0 (ε j)) hmem) (le_max_right _ _)
  · have hge : N ≤ m := Nat.le_of_not_lt hm
    have hlt : ε m < 1 := hN m hge
    exact le_trans (max_le zero_le_one (le_of_lt hlt)) h1B

/-- The shifted tail `k ↦ max 0 (ε (n + k))` is bounded above whenever `ε → 0`. -/
theorem bddAbove_tailSup_range {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (n : ℕ) :
    BddAbove (Set.range fun k : ℕ => max 0 (ε (n + k))) := by
  obtain ⟨M, _, hM⟩ := exists_upper_bound_of_tendsto hε
  refine ⟨M, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hM (n + k)

/-- `tailSup ε n` is nonnegative whenever `ε → 0`. -/
theorem tailSup_nonneg {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (n : ℕ) :
    0 ≤ tailSup ε n := by
  have hbdd := bddAbove_tailSup_range hε n
  exact le_trans (le_max_left 0 (ε (n + 0))) (le_ciSup hbdd 0)

/-- `ε n ≤ tailSup ε n` whenever `ε → 0`. -/
theorem le_tailSup {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (n : ℕ) :
    ε n ≤ tailSup ε n := by
  have hbdd := bddAbove_tailSup_range hε n
  have h0 : max 0 (ε (n + 0)) ≤ tailSup ε n := le_ciSup hbdd 0
  rw [Nat.add_zero] at h0
  exact le_trans (le_max_right 0 (ε n)) h0

/-- `tailSup ε` is antitone (nonincreasing) whenever `ε → 0`. -/
theorem tailSup_antitone {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Antitone (tailSup ε) := by
  intro m n hmn
  have hbdd := bddAbove_tailSup_range hε m
  refine ciSup_le fun k => ?_
  have heq : n + k = m + (n - m + k) := by omega
  rw [heq]
  exact le_ciSup hbdd (n - m + k)

/-- Every value of `tailSup ε` is at most `tailSup ε 0`. -/
theorem tailSup_le_zero {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (n : ℕ) :
    tailSup ε n ≤ tailSup ε 0 :=
  tailSup_antitone hε (Nat.zero_le n)

/-- `tailSup ε n → 0` as `n → ∞` whenever `ε → 0`. -/
theorem tendsto_tailSup {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (tailSup ε) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hev : ∀ᶠ m in atTop, ε m < δ / 2 := hε.eventually (gt_mem_nhds (half_pos hδ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSup_nonneg hε n)]
  have hle : tailSup ε n ≤ δ / 2 := by
    refine ciSup_le fun k => ?_
    have hk : ε (n + k) < δ / 2 := hN (n + k) (le_trans hn (Nat.le_add_right n k))
    exact max_le (le_of_lt (half_pos hδ)) (le_of_lt hk)
  linarith

/-! ## Deliverable 1: Change of variable -/

/-- The slowly growing threshold `L(D, x) = 2 ^ (⌊log₂ (x + 2)⌋ / D) - 2` used to split small
versus large `y` in the change-of-variable proof. -/
private def slowThreshold (D x : ℕ) : ℕ :=
  2 ^ (Nat.log 2 (x + 2) / D) - 2

/-- Whenever `slowThreshold D x > 0`, `(slowThreshold D x + 2) ^ D ≤ x + 2`. -/
private theorem slowThreshold_pow_le {D x : ℕ} (hpos : 0 < slowThreshold D x) :
    (slowThreshold D x + 2) ^ D ≤ x + 2 := by
  have hge2 : 2 ≤ 2 ^ (Nat.log 2 (x + 2) / D) := by
    dsimp only [slowThreshold] at hpos
    omega
  have hadd : slowThreshold D x + 2 = 2 ^ (Nat.log 2 (x + 2) / D) := by
    dsimp only [slowThreshold]
    omega
  rw [hadd, ← pow_mul]
  have hmul : Nat.log 2 (x + 2) / D * D ≤ Nat.log 2 (x + 2) := Nat.div_mul_le_self _ _
  have h1 : 2 ^ (Nat.log 2 (x + 2) / D * D) ≤ 2 ^ Nat.log 2 (x + 2) :=
    Nat.pow_le_pow_right (by decide) hmul
  exact le_trans h1 (Nat.pow_log_le_self 2 (by omega))

/-- If `x + 2 < (y + 2) ^ D`, then `slowThreshold D x ≤ y`. -/
private theorem slowThreshold_le_of_lt_pow {D x y : ℕ}
    (hlt : x + 2 < (y + 2) ^ D) : slowThreshold D x ≤ y := by
  by_cases h0 : slowThreshold D x = 0
  · rw [h0]
    exact Nat.zero_le y
  · have hpos : 0 < slowThreshold D x := Nat.pos_of_ne_zero h0
    have hpow : (slowThreshold D x + 2) ^ D < (y + 2) ^ D :=
      lt_of_le_of_lt (slowThreshold_pow_le hpos) hlt
    have hlt2 : slowThreshold D x + 2 < y + 2 := by
      by_contra hge
      have hle : y + 2 ≤ slowThreshold D x + 2 := Nat.le_of_not_lt hge
      exact absurd (Nat.pow_le_pow_left hle D) (not_le_of_gt hpow)
    omega

/-- `slowThreshold D x → ∞` as `x → ∞` for every `D > 0`. -/
private theorem tendsto_slowThreshold {D : ℕ} (hD : 0 < D) :
    Tendsto (slowThreshold D) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨2 ^ ((B + 2) * D), fun x hx => ?_⟩
  have hx2 : 2 ^ ((B + 2) * D) ≤ x + 2 := le_trans hx (Nat.le_add_right x 2)
  have hlog : (B + 2) * D ≤ Nat.log 2 (x + 2) := Nat.le_log_of_pow_le (by decide) hx2
  have hdiv : B + 2 ≤ Nat.log 2 (x + 2) / D := by
    have h := Nat.div_le_div_right (c := D) hlog
    rw [Nat.mul_div_cancel _ hD] at h
    exact h
  have hpow : B + 2 ≤ 2 ^ (Nat.log 2 (x + 2) / D) :=
    le_trans (le_of_lt (Nat.lt_two_pow_self (n := B + 2))) (Nat.pow_le_pow_right (by decide) hdiv)
  dsimp only [slowThreshold]
  omega

/-- The linear bound `y + 2 ≤ (a + b + 1) * (x + 2)` from `y ≤ a * x + b`. -/
private theorem add_two_le_mul_add_two {x y a b : ℕ} (hy : y ≤ a * x + b) :
    y + 2 ≤ (a + b + 1) * (x + 2) := by
  have h1 : (a + b + 1) * (x + 2) = a * x + 2 * a + b * x + 2 * b + x + 2 := by ring
  omega

/-- Real-cast version of `add_two_le_mul_add_two`. -/
private theorem add_two_le_mul_add_two_real {x y a b : ℕ} (hy : y ≤ a * x + b) :
    (y : ℝ) + 2 ≤ ((a + b + 1 : ℕ) : ℝ) * ((x : ℝ) + 2) := by
  have h := add_two_le_mul_add_two hy
  exact_mod_cast h

/-- Exponent monotonicity for bases `x + 2 ≥ 1`. -/
theorem rpow_mono_exp (x : ℕ) {e₁ e₂ : ℝ} (h : e₁ ≤ e₂) :
    ((x : ℝ) + 2) ^ e₁ ≤ ((x : ℝ) + 2) ^ e₂ :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) x]) h

/-- Small-`y` branch of the change-of-variable lemma. -/
private theorem change_of_var_small {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {p : ℝ} (hp : 1 ≤ p) {D : ℕ} (hD : p + tailSup ε 0 ≤ (D : ℝ))
    {K' : ℝ} (hK' : 1 ≤ K') {ε' : ℕ → ℝ} (hε' : ∀ x, 0 ≤ ε' x)
    {x y : ℕ} (hsmall : (y + 2) ^ D ≤ x + 2) :
    ((y : ℝ) + 2) ^ (p + ε y) ≤ K' * ((x : ℝ) + 2) ^ (p + ε' x) := by
  have h1 : p + ε y ≤ (D : ℝ) :=
    le_trans (add_le_add le_rfl (le_trans (le_tailSup hε y) (tailSup_le_zero hε y))) hD
  have h2 : ((y : ℝ) + 2) ^ (p + ε y) ≤ ((y : ℝ) + 2) ^ (D : ℝ) := rpow_mono_exp y h1
  have h3 : ((y : ℝ) + 2) ^ (D : ℝ) ≤ (x : ℝ) + 2 := by
    rw [Real.rpow_natCast]
    exact_mod_cast hsmall
  have h4 : (x : ℝ) + 2 ≤ ((x : ℝ) + 2) ^ (p + ε' x) := by
    calc (x : ℝ) + 2 = ((x : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((x : ℝ) + 2) ^ (p + ε' x) := rpow_mono_exp x (by linarith [hε' x])
  have hpos : 0 ≤ ((x : ℝ) + 2) ^ (p + ε' x) := Real.rpow_nonneg (by positivity) _
  calc ((y : ℝ) + 2) ^ (p + ε y) ≤ (x : ℝ) + 2 := le_trans h2 h3
    _ ≤ ((x : ℝ) + 2) ^ (p + ε' x) := h4
    _ = 1 * ((x : ℝ) + 2) ^ (p + ε' x) := (one_mul _).symm
    _ ≤ K' * ((x : ℝ) + 2) ^ (p + ε' x) := mul_le_mul_of_nonneg_right hK' hpos

/-- Large-`y` branch of the change-of-variable lemma. -/
private theorem change_of_var_large {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {p : ℝ} (hp : 1 ≤ p) {a b D : ℕ}
    {x y : ℕ} (hy : y ≤ a * x + b) (hlarge : x + 2 < (y + 2) ^ D) :
    ((y : ℝ) + 2) ^ (p + ε y) ≤
      ((a + b + 1 : ℕ) : ℝ) ^ (p + tailSup ε 0) *
        ((x : ℝ) + 2) ^ (p + tailSup ε (slowThreshold D x)) := by
  let ε'x : ℝ := tailSup ε (slowThreshold D x)
  have hLy : slowThreshold D x ≤ y := slowThreshold_le_of_lt_pow hlarge
  have hεle : ε y ≤ ε'x := le_trans (le_tailSup hε y) (tailSup_antitone hε hLy)
  have hε'nonneg : 0 ≤ ε'x := tailSup_nonneg hε (slowThreshold D x)
  have hε'leM : ε'x ≤ tailSup ε 0 := tailSup_le_zero hε (slowThreshold D x)
  have hexp_nonneg : 0 ≤ p + ε'x := by linarith
  have hbase : (y : ℝ) + 2 ≤ ((a + b + 1 : ℕ) : ℝ) * ((x : ℝ) + 2) :=
    add_two_le_mul_add_two_real hy
  have h1 : ((y : ℝ) + 2) ^ (p + ε y) ≤ ((y : ℝ) + 2) ^ (p + ε'x) :=
    rpow_mono_exp y (add_le_add le_rfl hεle)
  have h2 : ((y : ℝ) + 2) ^ (p + ε'x) ≤
      (((a + b + 1 : ℕ) : ℝ) * ((x : ℝ) + 2)) ^ (p + ε'x) :=
    Real.rpow_le_rpow (by positivity) hbase hexp_nonneg
  have h3 : (((a + b + 1 : ℕ) : ℝ) * ((x : ℝ) + 2)) ^ (p + ε'x) =
      ((a + b + 1 : ℕ) : ℝ) ^ (p + ε'x) * ((x : ℝ) + 2) ^ (p + ε'x) :=
    Real.mul_rpow (by positivity) (by positivity)
  have hc1 : (1 : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) := by
    have : 1 ≤ a + b + 1 := Nat.succ_le_succ (Nat.zero_le _)
    exact_mod_cast this
  have h4 : ((a + b + 1 : ℕ) : ℝ) ^ (p + ε'x) ≤ ((a + b + 1 : ℕ) : ℝ) ^ (p + tailSup ε 0) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (add_le_add le_rfl hε'leM)
  have hpos : 0 ≤ ((x : ℝ) + 2) ^ (p + ε'x) := Real.rpow_nonneg (by positivity) _
  calc ((y : ℝ) + 2) ^ (p + ε y) ≤ ((y : ℝ) + 2) ^ (p + ε'x) := h1
    _ ≤ ((a + b + 1 : ℕ) : ℝ) ^ (p + ε'x) * ((x : ℝ) + 2) ^ (p + ε'x) := by
      rw [← h3]; exact h2
    _ ≤ ((a + b + 1 : ℕ) : ℝ) ^ (p + tailSup ε 0) * ((x : ℝ) + 2) ^ (p + ε'x) :=
      mul_le_mul_of_nonneg_right h4 hpos

/-- Change of variable for `(y + 2) ^ (p + ε y)` when `y ≤ a * x + b` and `1 ≤ p`.
Works for arbitrary `ε → 0` (including negative values on small inputs) and arbitrary `y`
(including `y ≪ x`). -/
theorem exists_rpow_change_of_var_gen {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {p : ℝ} (hp : 1 ≤ p) (a b : ℕ) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness
      (fun K' ε' => ∀ x y : ℕ, y ≤ a * x + b →
        ((y : ℝ) + 2) ^ (p + ε y) ≤ K' * ((x : ℝ) + 2) ^ (p + ε' x)) K' ε' := by
  let M : ℝ := tailSup ε 0
  have hM : 0 ≤ M := tailSup_nonneg hε 0
  let D : ℕ := Nat.ceil (p + M) + 1
  have hDpos : 0 < D := Nat.succ_pos _
  have hD : p + M ≤ (D : ℝ) := by
    have hc : p + M ≤ (Nat.ceil (p + M) : ℝ) := Nat.le_ceil _
    have hcast : (D : ℝ) = (Nat.ceil (p + M) : ℝ) + 1 := by
      simp only [D, Nat.cast_add, Nat.cast_one]
    linarith
  let K' : ℝ := ((a + b + 1 : ℕ) : ℝ) ^ (p + M)
  let ε' : ℕ → ℝ := fun x => tailSup ε (slowThreshold D x)
  have hK' : 1 ≤ K' := by
    have hc1 : (1 : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) := by
      have : 1 ≤ a + b + 1 := Nat.succ_le_succ (Nat.zero_le _)
      exact_mod_cast this
    exact Real.one_le_rpow hc1 (by linarith)
  have hε'_nonneg : ∀ x, 0 ≤ ε' x := fun x => tailSup_nonneg hε _
  have hε'_tendsto : Tendsto ε' atTop (𝓝 0) :=
    (tendsto_tailSup hε).comp (tendsto_slowThreshold hDpos)
  refine ⟨K', ε', hK', hε'_nonneg, hε'_tendsto, fun x y hy => ?_⟩
  by_cases hsmall : (y + 2) ^ D ≤ x + 2
  · exact change_of_var_small hε hp hD hK' hε'_nonneg hsmall
  · exact change_of_var_large hε hp hy (Nat.lt_of_not_ge hsmall)

/-- Change of variable for `(y + 2) ^ (1 + ε y)` when `y ≤ a * x + b`. -/
theorem exists_rpow_change_of_var {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (a b : ℕ) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness
      (fun K' ε' => ∀ x y : ℕ, y ≤ a * x + b →
        ((y : ℝ) + 2) ^ (1 + ε y) ≤ K' * ((x : ℝ) + 2) ^ (1 + ε' x)) K' ε' :=
  exists_rpow_change_of_var_gen hε le_rfl a b

/-- Change of variable for `(y + 2) ^ (2 + ε y)` when `y ≤ a * x + b`. -/
theorem exists_rpow_change_of_var_sq {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (a b : ℕ) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness
      (fun K' ε' => ∀ x y : ℕ, y ≤ a * x + b →
        ((y : ℝ) + 2) ^ (2 + ε y) ≤ K' * ((x : ℝ) + 2) ^ (2 + ε' x)) K' ε' :=
  exists_rpow_change_of_var_gen hε (by norm_num) a b

/-! ## Deliverable 2: Logarithms -/

/-- The sub-polynomial exponent `logExp x = 1 / √(log (x + 2))` that absorbs polylogarithmic
factors into `(x + 2) ^ logExp x`. -/
noncomputable def logExp (x : ℕ) : ℝ :=
  1 / Real.sqrt (Real.log ((x : ℝ) + 2))

/-- `Real.log ((x : ℝ) + 2)` is strictly positive for all `x : ℕ`. -/
theorem log_add_two_pos (x : ℕ) : 0 < Real.log ((x : ℝ) + 2) :=
  Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) x])

/-- `Real.log 2 ≤ Real.log ((x : ℝ) + 2)` for all `x : ℕ`. -/
theorem log_two_le_log_add_two (x : ℕ) : Real.log 2 ≤ Real.log ((x : ℝ) + 2) :=
  Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) x])

/-- `1 ≤ (Real.log 2)⁻¹ * Real.log ((x : ℝ) + 2)` for all `x : ℕ`. -/
theorem one_le_inv_log_two_mul_log (x : ℕ) :
    1 ≤ (Real.log 2)⁻¹ * Real.log ((x : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := mul_le_mul_of_nonneg_left (log_two_le_log_add_two x) (inv_nonneg.mpr (le_of_lt hlog2))
  rwa [inv_mul_cancel₀ (ne_of_gt hlog2)] at h

/-- `logExp x` is strictly positive for all `x : ℕ`. -/
theorem logExp_pos (x : ℕ) : 0 < logExp x :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (log_add_two_pos x))

/-- `logExp x` is nonnegative for all `x : ℕ`. -/
theorem logExp_nonneg (x : ℕ) : 0 ≤ logExp x :=
  le_of_lt (logExp_pos x)

/-- `logExp x → 0` as `x → ∞`. -/
theorem tendsto_logExp : Tendsto logExp atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℕ => (x : ℝ) + 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun x : ℕ => Real.log ((x : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun x : ℕ => Real.sqrt (Real.log ((x : ℝ) + 2))) atTop atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨max b 0 ^ 2, fun y hy => by
        have hsq : Real.sqrt (max b 0 ^ 2) ≤ Real.sqrt y := Real.sqrt_le_sqrt hy
        rw [Real.sqrt_sq (le_max_right b 0)] at hsq
        exact le_trans (le_max_left b 0) hsq⟩).comp h2
  have heq : logExp = (fun r : ℝ => r⁻¹) ∘ (fun x : ℕ => Real.sqrt (Real.log ((x : ℝ) + 2))) := by
    funext x
    simp only [logExp, Function.comp_apply, one_div]
  rw [heq]
  exact tendsto_inv_atTop_zero.comp h3

/-- For every `u ≥ 0`, `u ^ 2 / 2 ≤ exp u`. -/
private theorem sq_div_two_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

/-- `log (x + 2) ≤ 2 * (x + 2) ^ logExp x` for all `x : ℕ`. -/
theorem log_add_two_le_rpow (x : ℕ) :
    Real.log ((x : ℝ) + 2) ≤ 2 * ((x : ℝ) + 2) ^ logExp x := by
  set t : ℝ := Real.log ((x : ℝ) + 2)
  have ht : 0 < t := log_add_two_pos x
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht)
  have hrpow : ((x : ℝ) + 2) ^ logExp x = Real.exp (Real.sqrt t) := by
    rw [Real.rpow_def_of_pos (by positivity), logExp]
    have hmul : t * (1 / Real.sqrt t) = Real.sqrt t := by
      have hne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
      field_simp [hne]
      exact (Real.sq_sqrt (le_of_lt ht)).symm
    rw [hmul]
  rw [hrpow]
  have hexp := sq_div_two_le_exp (Real.sqrt_nonneg t)
  rw [Real.sq_sqrt (le_of_lt ht)] at hexp
  linarith

/-- Polynomial upper bound `y + 2 ≤ (x + 2) ^ (a + b + d + 2)` from `y ≤ a * x ^ d + b`. -/
private theorem add_two_le_pow_of_poly {x y a b d : ℕ} (hy : y ≤ a * x ^ d + b) :
    y + 2 ≤ (x + 2) ^ (a + b + d + 2) := by
  have hx : x ^ d ≤ (x + 2) ^ d := Nat.pow_le_pow_left (Nat.le_add_right x 2) d
  have h1 : y + 2 ≤ (a + b + 2) * (x + 2) ^ d := by
    have hpos : 1 ≤ (x + 2) ^ d := Nat.one_le_pow d (x + 2) (by omega)
    have hax : a * x ^ d ≤ a * (x + 2) ^ d := Nat.mul_le_mul_left a hx
    have hb2 : b + 2 ≤ (b + 2) * (x + 2) ^ d := Nat.le_mul_of_pos_right _ hpos
    calc y + 2 ≤ a * x ^ d + (b + 2) := by omega
      _ ≤ a * (x + 2) ^ d + (b + 2) * (x + 2) ^ d := Nat.add_le_add hax hb2
      _ = (a + b + 2) * (x + 2) ^ d := by ring
  have h2 : a + b + 2 ≤ (x + 2) ^ (a + b + 2) :=
    le_trans (le_of_lt (Nat.lt_two_pow_self (n := a + b + 2)))
      (Nat.pow_le_pow_left (by omega) _)
  calc y + 2 ≤ (a + b + 2) * (x + 2) ^ d := h1
    _ ≤ (x + 2) ^ (a + b + 2) * (x + 2) ^ d := Nat.mul_le_mul_right _ h2
    _ = (x + 2) ^ (a + b + 2 + d) := (pow_add _ _ _).symm
    _ = (x + 2) ^ (a + b + d + 2) := by ring_nf

/-- A logarithm of any polynomially bounded quantity `y ≤ a * x ^ d + b` is absorbed into
`(x + 2) ^ logExp x` up to an explicit constant factor. -/
theorem log_poly_le_rpow {x y a b d : ℕ} (hy : y ≤ a * x ^ d + b) :
    Real.log ((y : ℝ) + 2) ≤ (2 * (a + b + d + 2 : ℕ) : ℝ) * ((x : ℝ) + 2) ^ logExp x := by
  have hpow : ((y : ℝ) + 2) ≤ ((x : ℝ) + 2) ^ (a + b + d + 2) := by
    exact_mod_cast add_two_le_pow_of_poly hy
  have hlog : Real.log ((y : ℝ) + 2) ≤ ((a + b + d + 2 : ℕ) : ℝ) * Real.log ((x : ℝ) + 2) := by
    calc Real.log ((y : ℝ) + 2) ≤ Real.log (((x : ℝ) + 2) ^ (a + b + d + 2)) :=
          Real.log_le_log (by positivity) hpow
      _ = ((a + b + d + 2 : ℕ) : ℝ) * Real.log ((x : ℝ) + 2) := Real.log_pow _ _
  have hrpow := log_add_two_le_rpow x
  have hcoef : (0 : ℝ) ≤ ((a + b + d + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc Real.log ((y : ℝ) + 2)
      ≤ ((a + b + d + 2 : ℕ) : ℝ) * Real.log ((x : ℝ) + 2) := hlog
    _ ≤ ((a + b + d + 2 : ℕ) : ℝ) * (2 * ((x : ℝ) + 2) ^ logExp x) :=
        mul_le_mul_of_nonneg_left hrpow hcoef
    _ = (2 * (a + b + d + 2 : ℕ) : ℝ) * ((x : ℝ) + 2) ^ logExp x := by ring

/-- Existential form of logarithm absorption for a polynomially bounded function `p : ℕ → ℕ`. -/
theorem exists_log_poly_le_rpow (p : ℕ → ℕ) {a b d : ℕ} (hp : ∀ x, p x ≤ a * x ^ d + b) :
    ∃ (K' : ℝ) (δ : ℕ → ℝ), SubpolyWitness
      (fun K' δ => ∀ x : ℕ, Real.log ((p x : ℝ) + 2) ≤ K' * ((x : ℝ) + 2) ^ (δ x)) K' δ := by
  refine ⟨(2 * (a + b + d + 2 : ℕ) : ℝ), logExp, ?_, logExp_nonneg, tendsto_logExp,
    fun x => log_poly_le_rpow (hp x)⟩
  have h : 1 ≤ 2 * (a + b + d + 2) := by omega
  exact_mod_cast h

/-- Absorb one polynomially bounded logarithmic factor into `(x + 2) ^ (p + ε x)`. -/
theorem rpow_mul_log_le {x U a b d : ℕ} {p : ℝ} {ε : ℕ → ℝ} (hU : U ≤ a * x ^ d + b) :
    ((x : ℝ) + 2) ^ (p + ε x) * Real.log ((U : ℝ) + 2) ≤
      (2 * (a + b + d + 2 : ℕ) : ℝ) * ((x : ℝ) + 2) ^ (p + (ε x + logExp x)) := by
  have hpos : 0 ≤ ((x : ℝ) + 2) ^ (p + ε x) := Real.rpow_nonneg (by positivity) _
  have h1 := mul_le_mul_of_nonneg_left (log_poly_le_rpow hU) hpos
  have hmul : ((x : ℝ) + 2) ^ (p + ε x) * ((x : ℝ) + 2) ^ logExp x =
      ((x : ℝ) + 2) ^ (p + (ε x + logExp x)) := by
    rw [← Real.rpow_add (by positivity), add_assoc]
  calc ((x : ℝ) + 2) ^ (p + ε x) * Real.log ((U : ℝ) + 2)
      ≤ ((x : ℝ) + 2) ^ (p + ε x) *
          ((2 * (a + b + d + 2 : ℕ) : ℝ) * ((x : ℝ) + 2) ^ logExp x) := h1
    _ = (2 * (a + b + d + 2 : ℕ) : ℝ) *
          (((x : ℝ) + 2) ^ (p + ε x) * ((x : ℝ) + 2) ^ logExp x) := by ring
    _ = (2 * (a + b + d + 2 : ℕ) : ℝ) * ((x : ℝ) + 2) ^ (p + (ε x + logExp x)) := by rw [hmul]

/-- Absorb two polynomially bounded logarithmic factors into `(x + 2) ^ (p + ε x)`. -/
theorem rpow_mul_log_mul_log_le {x U C a₁ b₁ d₁ a₂ b₂ d₂ : ℕ} {p : ℝ} {ε : ℕ → ℝ}
    (hU : U ≤ a₁ * x ^ d₁ + b₁) (hC : C ≤ a₂ * x ^ d₂ + b₂) :
    ((x : ℝ) + 2) ^ (p + ε x) * Real.log ((U : ℝ) + 2) * Real.log ((C : ℝ) + 2) ≤
      ((2 * (a₁ + b₁ + d₁ + 2 : ℕ) : ℝ) * (2 * (a₂ + b₂ + d₂ + 2 : ℕ) : ℝ)) *
        ((x : ℝ) + 2) ^ (p + (ε x + (logExp x + logExp x))) := by
  have hlogC : 0 ≤ Real.log ((C : ℝ) + 2) := le_of_lt (log_add_two_pos C)
  have h1 := mul_le_mul_of_nonneg_right (rpow_mul_log_le (p := p) (ε := ε) hU) hlogC
  have h2 := rpow_mul_log_le (p := p) (ε := fun y => ε y + logExp y) hC
  have hc1 : (0 : ℝ) ≤ (2 * (a₁ + b₁ + d₁ + 2 : ℕ) : ℝ) := by positivity
  calc ((x : ℝ) + 2) ^ (p + ε x) * Real.log ((U : ℝ) + 2) * Real.log ((C : ℝ) + 2)
      ≤ (2 * (a₁ + b₁ + d₁ + 2 : ℕ) : ℝ) *
          (((x : ℝ) + 2) ^ (p + (ε x + logExp x)) * Real.log ((C : ℝ) + 2)) := by
        linarith
    _ ≤ (2 * (a₁ + b₁ + d₁ + 2 : ℕ) : ℝ) *
          ((2 * (a₂ + b₂ + d₂ + 2 : ℕ) : ℝ) *
            ((x : ℝ) + 2) ^ (p + (ε x + logExp x + logExp x))) :=
        mul_le_mul_of_nonneg_left h2 hc1
    _ = ((2 * (a₁ + b₁ + d₁ + 2 : ℕ) : ℝ) * (2 * (a₂ + b₂ + d₂ + 2 : ℕ) : ℝ)) *
          ((x : ℝ) + 2) ^ (p + (ε x + (logExp x + logExp x))) := by
        rw [add_assoc (ε x)]; ring

/-! ## Deliverable 3: Closure lemmas -/

/-- The pointwise maximum of two functions tending to `0` tends to `0`. -/
theorem tendsto_max_zero_of_tendsto {ε₁ ε₂ : ℕ → ℝ}
    (h₁ : Tendsto ε₁ atTop (𝓝 0)) (h₂ : Tendsto ε₂ atTop (𝓝 0)) :
    Tendsto (fun x => max (ε₁ x) (ε₂ x)) atTop (𝓝 0) := by
  simpa only [max_self] using h₁.max h₂

/-- The pointwise sum of two functions tending to `0` tends to `0`. -/
theorem tendsto_add_zero_of_tendsto {ε₁ ε₂ : ℕ → ℝ}
    (h₁ : Tendsto ε₁ atTop (𝓝 0)) (h₂ : Tendsto ε₂ atTop (𝓝 0)) :
    Tendsto (fun x => ε₁ x + ε₂ x) atTop (𝓝 0) := by
  simpa only [add_zero] using h₁.add h₂

/-- Scaling a function tending to `0` by a constant still tends to `0`. -/
theorem tendsto_const_mul_zero_of_tendsto {ε : ℕ → ℝ} (c : ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun x => c * ε x) atTop (𝓝 0) := by
  simpa only [mul_zero] using tendsto_const_nhds.mul hε

/-- The pointwise maximum over a finite list of functions tending to `0` (clamped at `0`) tends
to `0`. -/
theorem tendsto_list_max_zero {l : List (ℕ → ℝ)} (hl : ∀ ε ∈ l, Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun x => l.foldr (fun ε acc => max (ε x) acc) 0) atTop (𝓝 0) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons f t ih =>
    have hf : Tendsto f atTop (𝓝 0) := hl f (List.mem_cons_self ..)
    have ht : Tendsto (fun x => t.foldr (fun ε acc => max (ε x) acc) 0) atTop (𝓝 0) :=
      ih (fun ε hε => hl ε (List.mem_cons_of_mem f hε))
    exact tendsto_max_zero_of_tendsto hf ht

/-- The pointwise supremum over a nonempty `Finset` of functions tending to `0` tends to `0`. -/
theorem tendsto_finset_sup'_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x => s.sup' hs (fun i => f i x)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have h1 : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a t)
      have h2 : Tendsto (fun x => t.sup' ht (fun i => f i x)) atTop (𝓝 0) :=
        ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun x => (insert a t).sup' hs (fun i => f i x)) =
          (fun x => max (f a x) (t.sup' ht (fun i => f i x))) := by
        funext x
        exact Finset.sup'_insert ht (fun i => f i x)
      rw [heq]
      exact tendsto_max_zero_of_tendsto h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have heq : (fun x => (insert a (∅ : Finset ι)).sup' hs (fun i => f i x)) = f a := by
        funext x
        exact Finset.sup'_singleton (b := a) (f := fun i => f i x)
      rw [heq]
      exact hf a (Finset.mem_singleton_self a)

/-- `1 ≤ (x + 2) ^ e` whenever `0 ≤ e`. -/
theorem one_le_rpow_add_two (x : ℕ) {e : ℝ} (he : 0 ≤ e) :
    1 ≤ ((x : ℝ) + 2) ^ e :=
  Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) x]) he

/-- `x + 2 ≤ (x + 2) ^ (1 + e)` whenever `0 ≤ e`. -/
theorem add_two_le_rpow_one_add (x : ℕ) {e : ℝ} (he : 0 ≤ e) :
    (x : ℝ) + 2 ≤ ((x : ℝ) + 2) ^ (1 + e) := by
  calc (x : ℝ) + 2 = ((x : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((x : ℝ) + 2) ^ (1 + e) := rpow_mono_exp x (by linarith)

/-- `(x + 2) ^ 2 ≤ (x + 2) ^ (2 + e)` whenever `0 ≤ e`. -/
theorem sq_add_two_le_rpow_two_add (x : ℕ) {e : ℝ} (he : 0 ≤ e) :
    ((x : ℝ) + 2) ^ 2 ≤ ((x : ℝ) + 2) ^ (2 + e) := by
  calc ((x : ℝ) + 2) ^ 2 = ((x : ℝ) + 2) ^ (2 : ℝ) := (Real.rpow_two _).symm
    _ ≤ ((x : ℝ) + 2) ^ (2 + e) := rpow_mono_exp x (by linarith)

/-- `(x + 2) * (x + 2) ^ (1 + e) = (x + 2) ^ (2 + e)`. -/
theorem mul_rpow_one_add_eq_two_add (x : ℕ) (e : ℝ) :
    ((x : ℝ) + 2) * ((x : ℝ) + 2) ^ (1 + e) = ((x : ℝ) + 2) ^ (2 + e) := by
  calc ((x : ℝ) + 2) * ((x : ℝ) + 2) ^ (1 + e)
      = ((x : ℝ) + 2) ^ (1 : ℝ) * ((x : ℝ) + 2) ^ (1 + e) := by rw [Real.rpow_one]
    _ = ((x : ℝ) + 2) ^ (1 + (1 + e)) := (Real.rpow_add (by positivity) 1 (1 + e)).symm
    _ = ((x : ℝ) + 2) ^ (2 + e) := by ring_nf

/-- Product of two powers on base `x + 2`. -/
theorem rpow_mul_rpow_add_two (x : ℕ) (e₁ e₂ : ℝ) :
    ((x : ℝ) + 2) ^ e₁ * ((x : ℝ) + 2) ^ e₂ = ((x : ℝ) + 2) ^ (e₁ + e₂) :=
  (Real.rpow_add (by positivity) e₁ e₂).symm

/-- Sum of two bounds on the same base `x + 2` is merged via `max`. -/
theorem sum_rpow_le_max {x : ℕ} {K₁ K₂ p : ℝ} {ε₁ ε₂ : ℕ → ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    K₁ * ((x : ℝ) + 2) ^ (p + ε₁ x) + K₂ * ((x : ℝ) + 2) ^ (p + ε₂ x) ≤
      (K₁ + K₂) * ((x : ℝ) + 2) ^ (p + max (ε₁ x) (ε₂ x)) := by
  have h1 : ((x : ℝ) + 2) ^ (p + ε₁ x) ≤ ((x : ℝ) + 2) ^ (p + max (ε₁ x) (ε₂ x)) :=
    rpow_mono_exp x (add_le_add le_rfl (le_max_left _ _))
  have h2 : ((x : ℝ) + 2) ^ (p + ε₂ x) ≤ ((x : ℝ) + 2) ^ (p + max (ε₁ x) (ε₂ x)) :=
    rpow_mono_exp x (add_le_add le_rfl (le_max_right _ _))
  have hm1 := mul_le_mul_of_nonneg_left h1 hK₁
  have hm2 := mul_le_mul_of_nonneg_left h2 hK₂
  linarith

/-- Product of two bounds on the same base `x + 2`. -/
theorem mul_rpow_bounds {x : ℕ} {K₁ K₂ p₁ p₂ : ℝ} {ε₁ ε₂ : ℕ → ℝ} :
    (K₁ * ((x : ℝ) + 2) ^ (p₁ + ε₁ x)) * (K₂ * ((x : ℝ) + 2) ^ (p₂ + ε₂ x)) =
      (K₁ * K₂) * ((x : ℝ) + 2) ^ ((p₁ + p₂) + (ε₁ x + ε₂ x)) := by
  calc (K₁ * ((x : ℝ) + 2) ^ (p₁ + ε₁ x)) * (K₂ * ((x : ℝ) + 2) ^ (p₂ + ε₂ x))
      = (K₁ * K₂) * (((x : ℝ) + 2) ^ (p₁ + ε₁ x) * ((x : ℝ) + 2) ^ (p₂ + ε₂ x)) := by ring
    _ = (K₁ * K₂) * ((x : ℝ) + 2) ^ ((p₁ + ε₁ x) + (p₂ + ε₂ x)) := by
        rw [rpow_mul_rpow_add_two]
    _ = (K₁ * K₂) * ((x : ℝ) + 2) ^ ((p₁ + p₂) + (ε₁ x + ε₂ x)) := by ring_nf

/-- A finite sum of terms each at most `B` is at most `s.card * B`. -/
theorem finset_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ}
    (hf : ∀ i ∈ s, f i ≤ B) :
    ∑ i ∈ s, f i ≤ (s.card : ℝ) * B := by
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hf
    _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A list sum of terms each at most `B` is at most `l.length * B`. -/
theorem list_sum_le_length_mul {α : Type*} (l : List α) (f : α → ℝ) {B : ℝ}
    (hf : ∀ a ∈ l, f a ≤ B) :
    (l.map f).sum ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : f a ≤ B := hf a (List.mem_cons_self ..)
    have ht : (t.map f).sum ≤ (t.length : ℝ) * B :=
      ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    linarith

/-- Summing `s ≤ a * x + b` calls each costing at most `K * (x + 2) ^ (1 + ε x)` raises the
exponent from `1 + ε` to `2 + ε`. -/
theorem list_sum_rpow_le_two_add {α : Type*} (l : List α) (f : α → ℝ)
    {x a b : ℕ} {K : ℝ} {ε : ℕ → ℝ} (hK : 0 ≤ K)
    (hlen : l.length ≤ a * x + b)
    (hf : ∀ u ∈ l, f u ≤ K * ((x : ℝ) + 2) ^ (1 + ε x)) :
    (l.map f).sum ≤ (K * ((a + b + 1 : ℕ) : ℝ)) * ((x : ℝ) + 2) ^ (2 + ε x) := by
  have hsum := list_sum_le_length_mul l f hf
  have hlenR : (l.length : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) * ((x : ℝ) + 2) := by
    have h1 : l.length + 2 ≤ (a + b + 1) * (x + 2) := add_two_le_mul_add_two hlen
    have h2 : l.length ≤ (a + b + 1) * (x + 2) := by omega
    exact_mod_cast h2
  have hpos : 0 ≤ K * ((x : ℝ) + 2) ^ (1 + ε x) :=
    mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  calc (l.map f).sum ≤ (l.length : ℝ) * (K * ((x : ℝ) + 2) ^ (1 + ε x)) := hsum
    _ ≤ (((a + b + 1 : ℕ) : ℝ) * ((x : ℝ) + 2)) * (K * ((x : ℝ) + 2) ^ (1 + ε x)) :=
        mul_le_mul_of_nonneg_right hlenR hpos
    _ = (K * ((a + b + 1 : ℕ) : ℝ)) * (((x : ℝ) + 2) * ((x : ℝ) + 2) ^ (1 + ε x)) := by ring
    _ = (K * ((a + b + 1 : ℕ) : ℝ)) * ((x : ℝ) + 2) ^ (2 + ε x) := by
        rw [mul_rpow_one_add_eq_two_add]

end Papers.arxiv_2608_30945.RAM
