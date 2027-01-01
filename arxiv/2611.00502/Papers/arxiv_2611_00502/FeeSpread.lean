/-
Copyright (c) 2026 Bortlesboat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bortlesboat
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Cotton, "Non-Convex Market Makers:
   Coherence without Convexity, Friction, and Parallel Composition", arXiv:2611.00502 (v1),
   https://arxiv.org/abs/2611.00502. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2611_00502.ChordCoherence
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A linear fee is a bid-ask spread

Formalization of Section 5 of Peter Cotton, *Non-Convex Market Makers: Coherence without
Convexity, Friction, and Parallel Composition* (arXiv:2611.00502v1), with the remarks of
Section 1 on proximal operators that it rests on.

## Main results

* `isMinOn_iff_eq_softThreshold`: for `f ≥ 0` the soft-threshold `T_f(x)` is the unique
  minimizer of `s ↦ (s - x)^2 / 2 + f |s|`, so `prox_{f|·|} = T_f` (Section 1).
* `isMinOn_prox_iff_isMaxOn`: `prox_g(x) = argmax_s {x s - s^2 / 2 - g(s)}` for any `g`, and
  `isMaxOn_quadraticFee_iff`: the soft-threshold is the optimal response to a proportional fee
  against a unit quadratic maker (Section 1).
* `conj_absFee_eq_top`, `conj_absFee_eq_zero`: without the maker's quadratic term the trader's
  problem `sup_s [μ s - f |s|]` is a bare conjugate, `+∞` when `|μ| > f`; with it the value is
  finite (`conj_quadraticFee_eq`) (Section 1).
* `conj_feeCost_eq` (**Lemma 4**, fee-spread duality): `C̃_q^*(p) = g_q^*(m + T_f(p - m))`;
  `conj_feeCost_eq_zero_iff`: it is zero iff `|p - m| ≤ f`; `conj_charge_nonneg`,
  `conj_charge_eq_zero_iff`: `g_q^* ≥ 0` with equality exactly at `m`; `conj_feeCost_eq_iInf`
  and `add_softThreshold_sub_eq_projIcc`: the minimum of `g_q^*` over `[p - f, p + f]`, at the
  projection of `m`.
* `hasDerivWithinAt_feeCost_ask`, `hasDerivWithinAt_feeCost_bid`,
  `conj_feeCost_eq_zero_iff_mem_Icc`, `feeCost_profit_neg_of_abs_lt`: the maker quotes ask
  `m + f` and bid `m - f` and trades nothing in between (corollary of Lemma 4).
* `noTrade_iff_chordSlope_bounds` (**Lemma 5**, the no-trade interval, no convexity assumed),
  `noTradeBeliefs_inter_convexHull` (intersection with the payoff hull),
  `noTradeBeliefs_eq_Icc_deriv` (Lemma 4's band for differentiable convex costs),
  `noTradeUpperBound_eq_rightDeriv`, `noTradeLowerBound_eq_leftDeriv`,
  `noTradeBeliefs_eq_Icc_oneSided`, `noTradeDelta_nonpos`, `noTradeBeliefs_nonempty_of_convexOn`
  (one-sided derivatives at a convex kink), `noTradeBeliefs_nonempty_iff` (non-empty iff
  `2 f ≥ Δ_q`), and
  `noTradeBounds_mem_convexHull`, `noTradeBeliefs_inter_convexHull_nonempty_iff`,
  `noTradeBeliefs_inter_Icc_nonempty_iff` (under chord coherence both bounds lie in the hull, and
  the hull meets the interval iff `2 f ≥ Δ_q`).
* The examples after Lemma 5: `C(q) = 100 q` with the payoffs `±1` of `pmOnePayoff`
  (`noTradeDelta_linearCost`, `noTradeBeliefs_linearCost_inter_hull_eq_empty_iff`,
  `noArbitrage_linearCost_iff`) and `C(q) = a sin q` (`zero_mem_noTradeBeliefs_sinCost_iff`,
  `traderProfit_sinCost_pos`).

## Formalization notes

* Lemma 5's interval is stated in `EReal`, so `sup_{s<0} d_q(s) = +∞` and
  `inf_{s>0} d_q(s) = -∞` are allowed and make the interval empty. The equivalence holds for every
  real fee `f`; the paper's `f ≥ 0` is not needed.
* The example after Lemma 5 (lines 451-455): at fee `f ≥ 0` the no-trade beliefs of
  `C(q) = 100 q` are `[100 - f, 100 + f]`, non-empty for every `f ≥ 0` and `{100}` at `f = 0`
  (`noTradeBeliefs_linearCost`). Within the hull `[-1, 1]` they are empty exactly when `f < 99`
  (`noTradeBeliefs_linearCost_inter_hull_eq_empty_iff`): for every fee below `99`, `f = 0`
  included, no admissible belief declines to trade, while from `f = 99` on the belief `1` does
  (`not_forall_linearCost_noTrade_inter_hull_empty`). The maker is arbitraged from every state
  exactly when `f < 99` (`noArbitrage_linearCost_iff`).
* The step "if `C` is chord-coherent, both bounds lie in the hull" of Lemma 5 (lines 433-435 and
  444-446) takes the hull closed and bounded, as in the bounded regime or with finitely many
  payoffs (`noTradeLowerBound_mem_of_isCompact`, `noTradeBounds_mem_convexHull`). In the
  unrestricted regime (payoff hull `ℝ`) a bound can be infinite: the chord-coherent cost
  `C(q) = -q^2` has lower bound `+∞` at `q = 0` (`noTradeLowerBound_not_mem_hull_unrestricted`).
  The conclusion, that the interval meets the hull exactly when `2 f ≥ Δ_q`, still holds there,
  since the hull is all of `ℝ` (`noTradeBeliefs_nonempty_iff`).
* Lemma 5's last claim (off the contact set `Δ_q > 0`) is formalized with Proposition 2, in
  `Envelope.lean`, and so is the statement that `a sin q` at `0` lies `a` above its envelope.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2611_00502

open Set Filter Topology

/-! ### The soft-threshold and the proximal operator of `f |·|` (Section 1) -/

/-- The soft-threshold vanishes on the dead zone: `T_f(x) = 0` when `|x| ≤ f` (Lemma 4). -/
theorem softThreshold_of_abs_le {f x : ℝ} (hx : |x| ≤ f) : softThreshold f x = 0 := by
  rw [softThreshold, max_eq_right (sub_nonpos.2 hx), mul_zero]

/-- Above the dead zone the soft-threshold shrinks by the fee: `T_f(x) = x - f` for `x > f`. -/
theorem softThreshold_of_lt {f x : ℝ} (hf : 0 ≤ f) (hx : f < x) : softThreshold f x = x - f := by
  have hx0 : 0 < x := hf.trans_lt hx
  rw [softThreshold, Real.sign_of_pos hx0, abs_of_pos hx0, max_eq_left (sub_nonneg.2 hx.le),
    one_mul]

/-- Below the dead zone the soft-threshold shrinks by the fee: `T_f(x) = x + f` for `x < -f`. -/
theorem softThreshold_of_lt_neg {f x : ℝ} (hf : 0 ≤ f) (hx : x < -f) :
    softThreshold f x = x + f := by
  have hx0 : x < 0 := by linarith
  rw [softThreshold, Real.sign_of_neg hx0, abs_of_neg hx0, max_eq_left (by linarith)]
  ring

/-- The three regimes of the soft-threshold: above, below, or inside the dead zone. -/
private lemma lt_or_lt_neg_or_abs_le (f x : ℝ) : f < x ∨ x < -f ∨ |x| ≤ f := by
  rcases lt_or_ge f x with h | h
  · exact Or.inl h
  · rcases lt_or_ge x (-f) with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (abs_le.2 ⟨h', h⟩))

/-- Non-vacuity of `softThreshold_of_lt` and `softThreshold_of_lt_neg`: `T_1(3) = 2` and
`T_1(-3) = -2`. -/
example : softThreshold 1 3 = 2 ∧ softThreshold 1 (-3) = -2 := by
  rw [softThreshold_of_lt zero_le_one (by norm_num),
    softThreshold_of_lt_neg zero_le_one (by norm_num)]
  norm_num

/-- The soft-threshold is zero exactly on the dead zone `|x| ≤ f` (Lemma 4). -/
theorem softThreshold_eq_zero_iff {f x : ℝ} (hf : 0 ≤ f) : softThreshold f x = 0 ↔ |x| ≤ f := by
  refine ⟨fun h => ?_, softThreshold_of_abs_le⟩
  rcases lt_or_lt_neg_or_abs_le f x with hx | hx | hx
  · rw [softThreshold_of_lt hf hx] at h
    linarith
  · rw [softThreshold_of_lt_neg hf hx] at h
    linarith
  · exact hx

/-- The soft-threshold moves its argument by at most the fee: `|x - T_f(x)| ≤ f`. -/
theorem abs_sub_softThreshold_le {f : ℝ} (hf : 0 ≤ f) (x : ℝ) : |x - softThreshold f x| ≤ f := by
  rcases lt_or_lt_neg_or_abs_le f x with hx | hx | hx
  · rw [softThreshold_of_lt hf hx, sub_sub_cancel, abs_of_nonneg hf]
  · rw [softThreshold_of_lt_neg hf hx, show x - (x + f) = -f by ring, abs_neg, abs_of_nonneg hf]
  · rwa [softThreshold_of_abs_le hx, sub_zero]

/-- For every fill `s`, either the fee binds, `(x - T_f(x)) s = f |s|`, or the fill points
against the shrunk signal, `T_f(x) s ≤ 0` (used in the proof of Lemma 4). -/
theorem softThreshold_dichotomy {f : ℝ} (hf : 0 ≤ f) (x s : ℝ) :
    (x - softThreshold f x) * s = f * |s| ∨ softThreshold f x * s ≤ 0 := by
  rcases lt_or_lt_neg_or_abs_le f x with hx | hx | hx
  · rw [softThreshold_of_lt hf hx]
    rcases le_or_gt 0 s with hs | hs
    · left
      rw [abs_of_nonneg hs]
      ring
    · right
      nlinarith
  · rw [softThreshold_of_lt_neg hf hx]
    rcases le_or_gt s 0 with hs | hs
    · left
      rw [abs_of_nonpos hs]
      ring
    · right
      nlinarith
  · right
    rw [softThreshold_of_abs_le hx, zero_mul]

/-- The value identity `T_f(x) (x - T_f(x)) = f |T_f(x)|` of the soft-threshold. -/
theorem softThreshold_mul_sub_eq {f : ℝ} (hf : 0 ≤ f) (x : ℝ) :
    softThreshold f x * (x - softThreshold f x) = f * |softThreshold f x| := by
  rcases lt_or_lt_neg_or_abs_le f x with hx | hx | hx
  · rw [softThreshold_of_lt hf hx, abs_of_pos (by linarith)]
    ring
  · rw [softThreshold_of_lt_neg hf hx, abs_of_neg (by linarith)]
    ring
  · rw [softThreshold_of_abs_le hx, zero_mul, abs_zero, mul_zero]

/-- `m + T_f(p - m)` is the projection of `m` onto the interval `[p - f, p + f]`, the point at
which the proof of Lemma 4 finds the minimum of `g_q^*` over that interval. -/
theorem add_softThreshold_sub_eq_projIcc {f : ℝ} (hf : 0 ≤ f) (m p : ℝ) :
    m + softThreshold f (p - m) = Set.projIcc (p - f) (p + f) (by linarith) m := by
  rw [Set.coe_projIcc]
  rcases lt_or_lt_neg_or_abs_le f (p - m) with h | h | h
  · rw [softThreshold_of_lt hf h, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [softThreshold_of_lt_neg hf h, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [softThreshold_of_abs_le h, add_zero, min_eq_right (by linarith),
      max_eq_right (by linarith)]

/-- The objective `s ↦ (s - x)^2 / 2 + f |s|` exceeds its value at `T_f(x)` by at least
`(s - T_f(x))^2 / 2` (strong convexity at the soft-threshold). -/
theorem softThreshold_objective_le {f : ℝ} (hf : 0 ≤ f) (x s : ℝ) :
    (softThreshold f x - x) ^ 2 / 2 + f * |softThreshold f x| + (s - softThreshold f x) ^ 2 / 2 ≤
      (s - x) ^ 2 / 2 + f * |s| := by
  have hfs := mul_le_mul_of_nonneg_left (le_abs_self s) hf
  have hfs' := mul_le_mul_of_nonneg_left (neg_abs_le s) hf
  rcases lt_or_lt_neg_or_abs_le f x with hx | hx | hx
  · rw [softThreshold_of_lt hf hx, abs_of_nonneg (by linarith : 0 ≤ x - f)]
    nlinarith
  · rw [softThreshold_of_lt_neg hf hx, abs_of_neg (by linarith : x + f < 0)]
    nlinarith
  · rw [softThreshold_of_abs_le hx, abs_zero]
    have hxs : x * s ≤ f * |s| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg s))
    nlinarith

/-- **Prox of `f |·|`** (Section 1, lines 156-158): for `f ≥ 0`, the soft-threshold `T_f(x)` is
the unique minimizer of `s ↦ (s - x)^2 / 2 + f |s|`, that is `prox_{f|·|}(x) = T_f(x)`. -/
theorem isMinOn_iff_eq_softThreshold {f : ℝ} (hf : 0 ≤ f) (x s : ℝ) :
    IsMinOn (fun t => (t - x) ^ 2 / 2 + f * |t|) univ s ↔ s = softThreshold f x := by
  simp only [isMinOn_univ_iff]
  constructor
  · intro h
    have h1 := h (softThreshold f x)
    have h2 := softThreshold_objective_le hf x s
    have h3 : (s - softThreshold f x) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  · rintro rfl t
    have := softThreshold_objective_le hf x t
    nlinarith [sq_nonneg (t - softThreshold f x)]

/-- **Prox of `f |·|`** (Section 1): the soft-threshold minimizes `s ↦ (s - x)^2 / 2 + f |s|`. -/
theorem softThreshold_isMinOn {f : ℝ} (hf : 0 ≤ f) (x : ℝ) :
    IsMinOn (fun t => (t - x) ^ 2 / 2 + f * |t|) univ (softThreshold f x) :=
  (isMinOn_iff_eq_softThreshold hf x _).2 rfl

/-- **Prox as a trade** (Section 1, lines 158-161): for any `g`, the minimizers of
`s ↦ (s - x)^2 / 2 + g s` (the proximal operator `prox_g(x)`) are exactly the maximizers of
`s ↦ x s - s^2 / 2 - g s`, the expected profit of a trader with belief `x` against a unit
quadratic maker charging `s^2 / 2 + g s`. -/
theorem isMinOn_prox_iff_isMaxOn (g : ℝ → ℝ) (x s : ℝ) :
    IsMinOn (fun t => (t - x) ^ 2 / 2 + g t) univ s ↔
      IsMaxOn (fun t => x * t - t ^ 2 / 2 - g t) univ s := by
  simp only [isMinOn_univ_iff, isMaxOn_univ_iff]
  exact forall_congr' fun t => ⟨fun h => by linarith, fun h => by linarith⟩

/-- **The soft-threshold is the optimal response to a proportional fee** (Section 1): a trader
with belief `x` facing a unit quadratic maker that charges `s^2 / 2 + f |s|`, with `f ≥ 0`,
maximizes expected profit exactly at the fill `s = T_f(x)`. -/
theorem isMaxOn_quadraticFee_iff {f : ℝ} (hf : 0 ≤ f) (x s : ℝ) :
    IsMaxOn (fun t => x * t - t ^ 2 / 2 - f * |t|) univ s ↔ s = softThreshold f x :=
  (isMinOn_prox_iff_isMaxOn (fun t => f * |t|) x s).symm.trans
    (isMinOn_iff_eq_softThreshold hf x s)

/-- **The bare conjugate is unbounded** (Section 1, lines 162-164): without the maker's quadratic
term the trader's problem `sup_s [μ s - f |s|]` is the conjugate of `f |·|`, which is `+∞` for a
belief with `|μ| > f`. -/
theorem conj_absFee_eq_top {f μ : ℝ} (h : f < |μ|) : conj (fun s => f * |s|) μ = ⊤ := by
  obtain ⟨e, he, hμe⟩ : ∃ e : ℝ, |e| = 1 ∧ μ * e = |μ| := by
    rcases le_or_gt 0 μ with h0 | h0
    · exact ⟨1, abs_one, by rw [mul_one, abs_of_nonneg h0]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [mul_neg_one, abs_of_neg h0]⟩
  have hpos : 0 < |μ| - f := sub_pos.2 h
  rw [EReal.eq_top_iff_forall_lt]
  intro b
  set t := (|b| + 1) / (|μ| - f) with ht
  have ht0 : 0 ≤ t := by positivity
  have hval : μ * (t * e) - f * |t * e| = |b| + 1 := by
    rw [abs_mul, he, mul_one, abs_of_nonneg ht0, mul_comm t e, ← mul_assoc, hμe, ht]
    field_simp
  refine lt_of_lt_of_le ?_ (le_iSup _ (t * e))
  rw [hval, EReal.coe_lt_coe_iff]
  linarith [le_abs_self b]

/-- The conjugate of `f |·|` vanishes on `[-f, f]`: a belief with `|μ| ≤ f` gains nothing from a
bare proportional fee (Section 1). With `conj_absFee_eq_top` this says that the conjugate of
`f |·|` is the indicator of `[-f, f]`, as used in the proof of Lemma 4 (line 404). -/
theorem conj_absFee_eq_zero {f μ : ℝ} (h : |μ| ≤ f) : conj (fun s => f * |s|) μ = 0 := by
  apply le_antisymm
  · refine iSup_le fun s => EReal.coe_nonpos.2 ?_
    have h1 : μ * s ≤ |μ| * |s| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right h (abs_nonneg s)
    change μ * s - f * |s| ≤ 0
    linarith
  · exact le_iSup_of_le 0 (by simp)

/-- With the maker's quadratic term the trader's problem is bounded (Section 1): for `f ≥ 0`,
`sup_s [x s - s^2 / 2 - f |s|] = T_f(x)^2 / 2`, attained at the soft-threshold. -/
theorem conj_quadraticFee_eq {f : ℝ} (hf : 0 ≤ f) (x : ℝ) :
    conj (fun s => s ^ 2 / 2 + f * |s|) x = ((softThreshold f x ^ 2 / 2 : ℝ) : EReal) := by
  have hT := softThreshold_mul_sub_eq hf x
  apply le_antisymm
  · refine iSup_le fun s => EReal.coe_le_coe_iff.2 ?_
    have := softThreshold_objective_le hf x s
    change x * s - (s ^ 2 / 2 + f * |s|) ≤ softThreshold f x ^ 2 / 2
    nlinarith [sq_nonneg (s - softThreshold f x)]
  · refine le_iSup_of_le (softThreshold f x) (EReal.coe_le_coe_iff.2 ?_)
    change softThreshold f x ^ 2 / 2 ≤
      x * softThreshold f x - (softThreshold f x ^ 2 / 2 + f * |softThreshold f x|)
    nlinarith

/-! ### Lemma 4: fee-spread duality -/

/-- A function vanishing at the empty fill has a nonnegative conjugate. -/
private lemma conj_nonneg_of_eq_zero {g : ℝ → ℝ} (hg : g 0 = 0) (p : ℝ) : 0 ≤ conj g p :=
  le_iSup_of_le 0 (by simp [hg])

/-- **Lemma 4** (`g_q^* ≥ 0`, line 407): the conjugate of the incremental cost
`g_q(s) = C(q + s) - C(q)` is nonnegative, for any cost `C`. -/
theorem conj_charge_nonneg (C : ℝ → ℝ) (q p : ℝ) : 0 ≤ conj (charge C q) p :=
  conj_nonneg_of_eq_zero (by simp [charge]) p

/-- The conjugate of the fee-bearing cost `C̃_q = g_q + f |·|` is nonnegative (Lemma 4). -/
theorem conj_feeCost_nonneg (C : ℝ → ℝ) (q f p : ℝ) : 0 ≤ conj (feeCost C q f) p :=
  conj_nonneg_of_eq_zero (by simp [feeCost, charge]) p

/-- The gradient inequality `g_q(s) ≥ m s` for a convex cost differentiable at `q`, with marginal
price `m = C'(q)` (used in the proof of Lemma 4). -/
theorem deriv_mul_le_charge {C : ℝ → ℝ} {q : ℝ} (hC : ConvexOn ℝ univ C)
    (hd : DifferentiableAt ℝ C q) (s : ℝ) : deriv C q * s ≤ charge C q s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h := hC.slope_le_deriv (mem_univ (q + s)) (mem_univ q) (by linarith) hd
    rw [slope_def_field, show q - (q + s) = -s by ring, div_le_iff₀ (by linarith)] at h
    simp only [charge]
    linarith
  · simp [charge]
  · have h := hC.deriv_le_slope (mem_univ q) (mem_univ (q + s)) (by linarith) hd
    rw [slope_def_field, add_sub_cancel_left, le_div_iff₀ hs] at h
    simp only [charge]
    linarith

/-- **Lemma 4** (`g_q^* > 0` away from `m`, line 407): if `C` is differentiable at `q`, every
belief `p ≠ C'(q)` has a strictly profitable small fill, because `g_q(s) = m s + o(s)`. -/
theorem conj_charge_pos {C : ℝ → ℝ} {q p : ℝ} (hd : DifferentiableAt ℝ C q)
    (hp : p ≠ deriv C q) : 0 < conj (charge C q) p := by
  obtain ⟨t, ht⟩ : ∃ t, 0 < p * t - charge C q t := by
    rcases hp.lt_or_gt with hp | hp
    · obtain ⟨t, htp, ht0⟩ :=
        ((hd.hasDerivAt.tendsto_slope_zero_left.eventually_const_lt hp).and
          self_mem_nhdsWithin).exists
      have ht0' : t < 0 := ht0
      rw [smul_eq_mul] at htp
      have h := mul_lt_mul_of_neg_left htp ht0'
      rw [← mul_assoc, mul_inv_cancel₀ ht0'.ne, one_mul] at h
      exact ⟨t, by simp only [charge]; linarith⟩
    · obtain ⟨t, htp, ht0⟩ :=
        ((hd.hasDerivAt.tendsto_slope_zero_right.eventually_lt_const hp).and
          self_mem_nhdsWithin).exists
      have ht0' : 0 < t := ht0
      rw [smul_eq_mul] at htp
      have h := mul_lt_mul_of_pos_left htp ht0'
      rw [← mul_assoc, mul_inv_cancel₀ ht0'.ne', one_mul] at h
      exact ⟨t, by simp only [charge]; linarith⟩
  exact lt_of_lt_of_le (EReal.coe_pos.2 ht)
    (le_iSup (fun x => ((p * x - charge C q x : ℝ) : EReal)) t)

/-- **Lemma 4** (`g_q^* ≥ 0` with equality exactly at `m`, line 407): for a convex cost
differentiable at `q`, the conjugate of `g_q` vanishes exactly at the marginal price `C'(q)`. -/
theorem conj_charge_eq_zero_iff {C : ℝ → ℝ} {q p : ℝ} (hC : ConvexOn ℝ univ C)
    (hd : DifferentiableAt ℝ C q) : conj (charge C q) p = 0 ↔ p = deriv C q := by
  constructor
  · intro h
    by_contra hp
    exact (conj_charge_pos hd hp).ne' h
  · rintro rfl
    refine le_antisymm (iSup_le fun s => EReal.coe_nonpos.2 ?_) (conj_charge_nonneg C q _)
    linarith [deriv_mul_le_charge hC hd s]

/-- **Lemma 4** (fee-spread duality, lines 391-398): let `C` be convex and differentiable at `q`,
with marginal price `m = C'(q)`, and let `f ≥ 0`. The fee-bearing cost `C̃_q = g_q + f |·|` has
conjugate `C̃_q^*(p) = g_q^*(m + T_f(p - m))`, an identity of extended reals. -/
theorem conj_feeCost_eq {C : ℝ → ℝ} {q f : ℝ} (hC : ConvexOn ℝ univ C)
    (hd : DifferentiableAt ℝ C q) (hf : 0 ≤ f) (p : ℝ) :
    conj (feeCost C q f) p = conj (charge C q) (deriv C q + softThreshold f (p - deriv C q)) := by
  have hgrad : ∀ s, deriv C q * s ≤ charge C q s := deriv_mul_le_charge hC hd
  have hpT := abs_sub_softThreshold_le hf (p - deriv C q)
  have hdich := softThreshold_dichotomy hf (p - deriv C q)
  have hnn := conj_feeCost_nonneg C q f p
  set m := deriv C q
  set T := softThreshold f (p - m)
  apply le_antisymm
  · refine iSup_le fun s => le_iSup_of_le s (EReal.coe_le_coe_iff.2 ?_)
    have h1 : (p - m - T) * s ≤ f * |s| :=
      calc (p - m - T) * s ≤ |(p - m - T) * s| := le_abs_self _
        _ = |p - m - T| * |s| := abs_mul _ _
        _ ≤ f * |s| := mul_le_mul_of_nonneg_right hpT (abs_nonneg s)
    change p * s - (charge C q s + f * |s|) ≤ (m + T) * s - charge C q s
    linarith
  · refine iSup_le fun s => ?_
    rcases hdich s with h | h
    · refine le_iSup_of_le s (EReal.coe_le_coe_iff.2 ?_)
      change (m + T) * s - charge C q s ≤ p * s - (charge C q s + f * |s|)
      linarith
    · refine le_trans (EReal.coe_nonpos.2 ?_) hnn
      linarith [hgrad s]

/-- **Lemma 4** (the zero set, line 398): `C̃_q^*(p) = 0` if and only if `|p - m| ≤ f`. -/
theorem conj_feeCost_eq_zero_iff {C : ℝ → ℝ} {q f p : ℝ} (hC : ConvexOn ℝ univ C)
    (hd : DifferentiableAt ℝ C q) (hf : 0 ≤ f) :
    conj (feeCost C q f) p = 0 ↔ |p - deriv C q| ≤ f := by
  rw [conj_feeCost_eq hC hd hf p, conj_charge_eq_zero_iff hC hd, add_eq_left,
    softThreshold_eq_zero_iff hf]

/-- **Lemma 4** (the proof's minimum formula, lines 405-409): `C̃_q^*(p)` is the minimum of
`g_q^*` over `[p - f, p + f]`, that is `min_{|u| ≤ f} g_q^*(p - u)`. -/
theorem conj_feeCost_eq_iInf {C : ℝ → ℝ} {q f : ℝ} (hC : ConvexOn ℝ univ C)
    (hd : DifferentiableAt ℝ C q) (hf : 0 ≤ f) (p : ℝ) :
    conj (feeCost C q f) p = ⨅ u ∈ Icc (-f) f, conj (charge C q) (p - u) := by
  apply le_antisymm
  · refine le_iInf₂ fun u hu => iSup_le fun s => le_iSup_of_le s (EReal.coe_le_coe_iff.2 ?_)
    have h1 : u * s ≤ f * |s| :=
      calc u * s ≤ |u * s| := le_abs_self _
        _ = |u| * |s| := abs_mul _ _
        _ ≤ f * |s| := mul_le_mul_of_nonneg_right (abs_le.2 hu) (abs_nonneg s)
    change p * s - (charge C q s + f * |s|) ≤ (p - u) * s - charge C q s
    linarith
  · have hpT := abs_sub_softThreshold_le hf (p - deriv C q)
    refine iInf₂_le_of_le (p - deriv C q - softThreshold f (p - deriv C q)) (abs_le.1 hpT) ?_
    rw [conj_feeCost_eq hC hd hf p, show p - (p - deriv C q - softThreshold f (p - deriv C q)) =
      deriv C q + softThreshold f (p - deriv C q) by ring]

/-- **Lemma 4, corollary** (the ask, line 411): buying from the fee-bearing maker has marginal
price `m + f`, the right derivative of `C̃_q` at the empty fill. -/
theorem hasDerivWithinAt_feeCost_ask {C : ℝ → ℝ} {q : ℝ} (f : ℝ) (hd : DifferentiableAt ℝ C q) :
    HasDerivWithinAt (feeCost C q f) (deriv C q + f) (Ici 0) 0 := by
  have hg : HasDerivAt (charge C q) (deriv C q) 0 :=
    (HasDerivAt.comp_const_add q 0 (by simpa using hd.hasDerivAt)).sub_const (C q)
  have hfee : HasDerivWithinAt (fun s : ℝ => f * |s|) f (Ici 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul f).hasDerivWithinAt (s := Ici 0)
    rw [mul_one] at h
    exact h.congr (fun s hs => by simp [abs_of_nonneg (mem_Ici.1 hs)]) (by simp)
  exact hg.hasDerivWithinAt.add hfee

/-- **Lemma 4, corollary** (the bid, line 411): selling to the fee-bearing maker has marginal
price `m - f`, the left derivative of `C̃_q` at the empty fill. -/
theorem hasDerivWithinAt_feeCost_bid {C : ℝ → ℝ} {q : ℝ} (f : ℝ) (hd : DifferentiableAt ℝ C q) :
    HasDerivWithinAt (feeCost C q f) (deriv C q - f) (Iic 0) 0 := by
  have hg : HasDerivAt (charge C q) (deriv C q) 0 :=
    (HasDerivAt.comp_const_add q 0 (by simpa using hd.hasDerivAt)).sub_const (C q)
  have hfee : HasDerivWithinAt (fun s : ℝ => f * |s|) (-f) (Iic 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).neg.const_mul f).hasDerivWithinAt (s := Iic 0)
    rw [mul_neg_one] at h
    exact h.congr (fun s hs => by simp [abs_of_nonpos (mem_Iic.1 hs)]) (by simp)
  rw [sub_eq_add_neg]
  exact hg.hasDerivWithinAt.add hfee

/-- **Lemma 4, corollary** (no trade inside the spread, lines 411-412): a belief `μ` has zero
maximal expected profit `C̃_q^*(μ)` against the fee-bearing maker exactly when it lies between
the bid `m - f` and the ask `m + f`. -/
theorem conj_feeCost_eq_zero_iff_mem_Icc {C : ℝ → ℝ} {q f μ : ℝ} (hC : ConvexOn ℝ univ C)
    (hd : DifferentiableAt ℝ C q) (hf : 0 ≤ f) :
    conj (feeCost C q f) μ = 0 ↔ μ ∈ Icc (deriv C q - f) (deriv C q + f) := by
  rw [conj_feeCost_eq_zero_iff hC hd hf, abs_le, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Lemma 4, corollary** (lines 411-412): strictly between the bid `m - f` and the ask `m + f`,
every nonzero fill has strictly negative expected profit, so the maker trades nothing there. -/
theorem feeCost_profit_neg_of_abs_lt {C : ℝ → ℝ} {q f μ s : ℝ} (hC : ConvexOn ℝ univ C)
    (hd : DifferentiableAt ℝ C q) (hμ : |μ - deriv C q| < f) (hs : s ≠ 0) :
    μ * s - feeCost C q f s < 0 := by
  have hg := deriv_mul_le_charge hC hd s
  have h1 : (μ - deriv C q) * s ≤ |μ - deriv C q| * |s| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : |μ - deriv C q| * |s| < f * |s| := mul_lt_mul_of_pos_right hμ (abs_pos.2 hs)
  simp only [feeCost]
  linarith

/-- Non-vacuity of Lemma 4: the convex cost `exp` at `q = 0` with fee `1` has marginal price `1`,
so `C̃_0^*(p) = g_0^*(1 + T_1(p - 1))`. -/
example (p : ℝ) :
    conj (feeCost Real.exp 0 1) p = conj (charge Real.exp 0) (1 + softThreshold 1 (p - 1)) := by
  rw [conj_feeCost_eq convexOn_exp Real.differentiableAt_exp zero_le_one, Real.deriv_exp,
    Real.exp_zero]

/-- Non-vacuity of Lemma 4's zero set and of `conj_feeCost_eq_iInf`: for `exp` at `q = 0` with
fee `1`, `C̃_0^*` vanishes at the ask `p = 2`, and it is the minimum of `g_0^*` over `[1, 3]`. -/
example : conj (feeCost Real.exp 0 1) 2 = 0 ∧
    conj (feeCost Real.exp 0 1) 2 = ⨅ u ∈ Icc (-1 : ℝ) 1, conj (charge Real.exp 0) (2 - u) := by
  refine ⟨?_, conj_feeCost_eq_iInf convexOn_exp Real.differentiableAt_exp zero_le_one 2⟩
  rw [conj_feeCost_eq_zero_iff convexOn_exp Real.differentiableAt_exp zero_le_one, Real.deriv_exp,
    Real.exp_zero]
  norm_num

/-- Non-vacuity of `conj_charge_pos` and `feeCost_profit_neg_of_abs_lt`: for `exp` at `q = 0`
(marginal price `1`), the belief `0` profits frictionlessly, while with fee `1` the belief `1`
loses on the fill `s = 1`. -/
example : 0 < conj (charge Real.exp 0) 0 ∧ 1 * 1 - feeCost Real.exp 0 1 1 < 0 := by
  have hm : deriv Real.exp 0 = 1 := by rw [Real.deriv_exp, Real.exp_zero]
  refine ⟨conj_charge_pos Real.differentiableAt_exp (by rw [hm]; norm_num),
    feeCost_profit_neg_of_abs_lt convexOn_exp Real.differentiableAt_exp (by rw [hm]; norm_num)
      one_ne_zero⟩

/-! ### Lemma 5: the no-trade interval -/

/-- The beliefs that admit no profitable trade against the maker with cost `C` at state `q` and
fee `f` (Lemma 5): every fill `s` has expected profit `μ s - C̃_q(s) ≤ 0`. No hull restriction
is imposed: the paper's no-trade beliefs are the intersection of this set with the payoff hull. -/
def noTradeBeliefs (C : ℝ → ℝ) (q f : ℝ) : Set ℝ :=
  {μ | ∀ s, μ * s ≤ feeCost C q f s}

/-- The lower end `sup_{s<0} d_q(s)` of the no-trade interval of Lemma 5, as an extended real. -/
def noTradeLowerBound (C : ℝ → ℝ) (q : ℝ) : EReal :=
  ⨆ s < 0, (chordSlope C q s : EReal)

/-- The upper end `inf_{s>0} d_q(s)` of the no-trade interval of Lemma 5, as an extended real. -/
def noTradeUpperBound (C : ℝ → ℝ) (q : ℝ) : EReal :=
  ⨅ s > 0, (chordSlope C q s : EReal)

/-- `Δ_q = sup_{s<0} d_q(s) - inf_{s>0} d_q(s)` (Lemma 5), as an extended real; it is `⊤` when
either bound is infinite. -/
def noTradeDelta (C : ℝ → ℝ) (q : ℝ) : EReal :=
  noTradeLowerBound C q - noTradeUpperBound C q

/-- **Lemma 5** (the no-trade interval, exactly; lines 418-423): for any cost `C` (no convexity
assumed), state `q`, fee `f` and belief `μ`, no fill is strictly profitable,
`μ s ≤ C(q + s) - C(q) + f |s|` for all `s`, if and only if
`sup_{s<0} d_q(s) - f ≤ μ ≤ inf_{s>0} d_q(s) + f`, with the bounds in `EReal`. The paper takes
`f ≥ 0`; the equivalence holds for every real `f`. -/
theorem noTrade_iff_chordSlope_bounds (C : ℝ → ℝ) (q f μ : ℝ) :
    (∀ s, μ * s ≤ charge C q s + f * |s|) ↔
      (⨆ s < 0, (chordSlope C q s : EReal)) - f ≤ μ ∧
        (μ : EReal) ≤ (⨅ s > 0, (chordSlope C q s : EReal)) + f := by
  have hL : (⨆ s < 0, (chordSlope C q s : EReal)) - f ≤ μ ↔
      ∀ s < 0, chordSlope C q s ≤ μ + f := by
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot f)) (.inl (EReal.coe_ne_top f)),
      iSup₂_le_iff]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hU : (μ : EReal) ≤ (⨅ s > 0, (chordSlope C q s : EReal)) + f ↔
      ∀ s > 0, μ - f ≤ chordSlope C q s := by
    rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot f)) (.inl (EReal.coe_ne_top f)),
      le_iInf₂_iff]
    simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]
  rw [hL, hU]
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have := h s
      rw [abs_of_neg hs] at this
      rw [chordSlope, div_le_iff_of_neg hs]
      linarith
    · have := h s
      rw [abs_of_pos hs] at this
      rw [chordSlope, le_div_iff₀ hs]
      linarith
  · rintro ⟨hneg, hpos⟩ s
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have := hneg s hs
      rw [chordSlope, div_le_iff_of_neg hs] at this
      rw [abs_of_neg hs]
      linarith
    · simp [charge]
    · have := hpos s hs
      rw [chordSlope, le_div_iff₀ hs] at this
      rw [abs_of_pos hs]
      linarith

/-- **Lemma 5** in terms of `noTradeBeliefs`: `μ` admits no profitable trade if and only if
`sup_{s<0} d_q(s) - f ≤ μ ≤ inf_{s>0} d_q(s) + f`. -/
theorem mem_noTradeBeliefs_iff {C : ℝ → ℝ} {q f μ : ℝ} :
    μ ∈ noTradeBeliefs C q f ↔
      noTradeLowerBound C q - f ≤ μ ∧ (μ : EReal) ≤ noTradeUpperBound C q + f :=
  noTrade_iff_chordSlope_bounds C q f μ

/-- **Lemma 5** as a set identity: the beliefs that admit no profitable trade form the interval
`[sup_{s<0} d_q(s) - f, inf_{s>0} d_q(s) + f]`. -/
theorem noTradeBeliefs_eq_interval (C : ℝ → ℝ) (q f : ℝ) :
    noTradeBeliefs C q f =
      {μ : ℝ | noTradeLowerBound C q - f ≤ μ ∧ (μ : EReal) ≤ noTradeUpperBound C q + f} := by
  ext μ
  exact mem_noTradeBeliefs_iff

/-- **Lemma 5** (lines 425-426): the set of no-trade beliefs in the payoff hull is exactly the
interval `[sup_{s<0} d_q(s) - f, inf_{s>0} d_q(s) + f]` intersected with the payoff hull. -/
theorem noTradeBeliefs_inter_convexHull {Ω : Type*} (φ : Ω → ℝ) (C : ℝ → ℝ) (q f : ℝ) :
    noTradeBeliefs C q f ∩ convexHull ℝ (range φ) =
      {μ : ℝ | noTradeLowerBound C q - f ≤ μ ∧ (μ : EReal) ≤ noTradeUpperBound C q + f} ∩
        convexHull ℝ (range φ) := by
  rw [noTradeBeliefs_eq_interval]

/-- A belief admits no profitable trade exactly when the trader's maximal expected profit
`C̃_q^*(μ) = sup_s [μ s - C̃_q(s)]` is zero (Lemma 5 read through Lemma 4's conjugate). -/
theorem mem_noTradeBeliefs_iff_conj_feeCost_eq_zero (C : ℝ → ℝ) (q f μ : ℝ) :
    μ ∈ noTradeBeliefs C q f ↔ conj (feeCost C q f) μ = 0 := by
  constructor
  · intro h
    exact le_antisymm (iSup_le fun s => EReal.coe_nonpos.2 (sub_nonpos.2 (h s)))
      (conj_feeCost_nonneg C q f μ)
  · intro h s
    have h1 : ((μ * s - feeCost C q f s : ℝ) : EReal) ≤ conj (feeCost C q f) μ :=
      le_iSup (fun x => ((μ * x - feeCost C q f x : ℝ) : EReal)) s
    rw [h] at h1
    exact sub_nonpos.1 (EReal.coe_nonpos.1 h1)

/-- The lower bound is never `⊥`: the family of chord slopes over `s < 0` is nonempty. -/
theorem noTradeLowerBound_ne_bot (C : ℝ → ℝ) (q : ℝ) : noTradeLowerBound C q ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot (chordSlope C q (-1)))
    (le_iSup₂_of_le (-1) (by norm_num) le_rfl)

/-- The upper bound is never `⊤`: the family of chord slopes over `s > 0` is nonempty. -/
theorem noTradeUpperBound_ne_top (C : ℝ → ℝ) (q : ℝ) : noTradeUpperBound C q ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top (chordSlope C q 1))
    (iInf₂_le_of_le 1 (by norm_num) le_rfl)

/-- If the chord slopes on `s > 0` are bounded below by `D` and approach it, the upper bound of
the no-trade interval is `D`. -/
private lemma noTradeUpperBound_eq_of {C : ℝ → ℝ} {q D : ℝ}
    (hle : ∀ s > 0, D ≤ chordSlope C q s) (hlim : ∀ z : ℝ, D < z → ∃ s > 0, chordSlope C q s < z) :
    noTradeUpperBound C q = D := by
  apply le_antisymm
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro z hz
    obtain ⟨s, hs, hsz⟩ := hlim z (EReal.coe_lt_coe_iff.1 hz)
    exact (iInf₂_le s hs).trans (EReal.coe_le_coe_iff.2 hsz.le)
  · exact le_iInf₂ fun s hs => EReal.coe_le_coe_iff.2 (hle s hs)

/-- If the chord slopes on `s < 0` are bounded above by `D` and approach it, the lower bound of
the no-trade interval is `D`. -/
private lemma noTradeLowerBound_eq_of {C : ℝ → ℝ} {q D : ℝ}
    (hle : ∀ s < 0, chordSlope C q s ≤ D) (hlim : ∀ z : ℝ, z < D → ∃ s < 0, z < chordSlope C q s) :
    noTradeLowerBound C q = D := by
  apply le_antisymm
  · exact iSup₂_le fun s hs => EReal.coe_le_coe_iff.2 (hle s hs)
  · rw [← EReal.ge_of_forall_gt_iff_ge]
    intro z hz
    obtain ⟨s, hs, hsz⟩ := hlim z (EReal.coe_lt_coe_iff.1 hz)
    exact (EReal.coe_le_coe_iff.2 hsz.le).trans (le_iSup₂_of_le s hs le_rfl)

/-- The chord slope of `C` at `q` over the fill `y - q` is Mathlib's `slope C q y`. -/
private lemma chordSlope_sub_eq_slope (C : ℝ → ℝ) (q y : ℝ) :
    chordSlope C q (y - q) = slope C q y := by
  rw [chordSlope, charge, slope_def_field, add_sub_cancel]

/-- **Lemma 5** (convex kink, lines 428-431): for a convex cost the upper bound
`inf_{s>0} d_q(s)` is the right derivative `∂⁺C(q)`. -/
theorem noTradeUpperBound_eq_rightDeriv {C : ℝ → ℝ} (hC : ConvexOn ℝ univ C) (q : ℝ) :
    noTradeUpperBound C q = derivWithin C (Ioi q) q := by
  have hint : q ∈ interior (univ : Set ℝ) := by simp
  refine noTradeUpperBound_eq_of (fun s hs => ?_) (fun z hz => ?_)
  · have h := hC.rightDeriv_le_slope_of_mem_interior hint (mem_univ (q + s)) (by linarith)
    rwa [← chordSlope_sub_eq_slope, add_sub_cancel_left] at h
  · have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hC.hasDerivWithinAt_rightDeriv_of_mem_interior hint)
    obtain ⟨y, hy, hyq⟩ := ((ht.eventually_lt_const hz).and self_mem_nhdsWithin).exists
    exact ⟨y - q, sub_pos.2 hyq, by rwa [chordSlope_sub_eq_slope]⟩

/-- **Lemma 5** (convex kink, lines 428-431): for a convex cost the lower bound
`sup_{s<0} d_q(s)` is the left derivative `∂⁻C(q)`. -/
theorem noTradeLowerBound_eq_leftDeriv {C : ℝ → ℝ} (hC : ConvexOn ℝ univ C) (q : ℝ) :
    noTradeLowerBound C q = derivWithin C (Iio q) q := by
  have hint : q ∈ interior (univ : Set ℝ) := by simp
  refine noTradeLowerBound_eq_of (fun s hs => ?_) (fun z hz => ?_)
  · have h := hC.slope_le_leftDeriv_of_mem_interior (mem_univ (q + s)) hint (by linarith)
    rwa [slope_comm, ← chordSlope_sub_eq_slope, add_sub_cancel_left] at h
  · have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
      (hC.hasDerivWithinAt_leftDeriv_of_mem_interior hint)
    obtain ⟨y, hy, hyq⟩ := ((ht.eventually_const_lt hz).and self_mem_nhdsWithin).exists
    exact ⟨y - q, sub_neg.2 hyq, by rwa [chordSlope_sub_eq_slope]⟩

/-- **Lemma 5** (convex kink, lines 428-431): for a convex cost the no-trade interval is
`[∂⁻C(q) - f, ∂⁺C(q) + f]`; at `f = 0` a kink alone makes the spread `[∂⁻C(q), ∂⁺C(q)]`. -/
theorem noTradeBeliefs_eq_Icc_oneSided {C : ℝ → ℝ} (hC : ConvexOn ℝ univ C) (q f : ℝ) :
    noTradeBeliefs C q f =
      Icc (derivWithin C (Iio q) q - f) (derivWithin C (Ioi q) q + f) := by
  ext μ
  rw [mem_noTradeBeliefs_iff, noTradeLowerBound_eq_leftDeriv hC, noTradeUpperBound_eq_rightDeriv hC,
    ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, mem_Icc]

/-- **Lemma 5** (convex kink, lines 429-432): for a convex cost `Δ_q = ∂⁻C(q) - ∂⁺C(q)`. -/
theorem noTradeDelta_eq_oneSided {C : ℝ → ℝ} (hC : ConvexOn ℝ univ C) (q : ℝ) :
    noTradeDelta C q = ((derivWithin C (Iio q) q - derivWithin C (Ioi q) q : ℝ) : EReal) := by
  rw [noTradeDelta, noTradeLowerBound_eq_leftDeriv hC, noTradeUpperBound_eq_rightDeriv hC,
    EReal.coe_sub]

/-- **Lemma 5** (convex kink, lines 429-431): for a convex cost `Δ_q ≤ 0`, so the no-trade
interval is non-empty for every `f ≥ 0`; at `f = 0` the kink alone gives it the width
`∂⁺C(q) - ∂⁻C(q) ≥ 0`. -/
theorem noTradeDelta_nonpos {C : ℝ → ℝ} (hC : ConvexOn ℝ univ C) (q : ℝ) :
    noTradeDelta C q ≤ 0 := by
  rw [noTradeDelta_eq_oneSided hC, EReal.coe_nonpos, sub_nonpos]
  exact hC.leftDeriv_le_rightDeriv_of_mem_interior (by simp)

/-- **Lemma 5** (differentiable convex case, lines 426-428): for a convex cost differentiable at
`q`, both bounds equal the marginal price `C'(q)`. -/
theorem noTradeBounds_eq_deriv {C : ℝ → ℝ} {q : ℝ} (hC : ConvexOn ℝ univ C)
    (hd : DifferentiableAt ℝ C q) :
    noTradeLowerBound C q = deriv C q ∧ noTradeUpperBound C q = deriv C q := by
  rw [noTradeLowerBound_eq_leftDeriv hC, noTradeUpperBound_eq_rightDeriv hC,
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio q),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi q)]
  exact ⟨rfl, rfl⟩

/-- **Lemma 5** (differentiable convex case, lines 426-428): for a convex cost differentiable at
`q` the no-trade interval is Lemma 4's band `[m - f, m + f]`, `m = C'(q)`. -/
theorem noTradeBeliefs_eq_Icc_deriv {C : ℝ → ℝ} {q : ℝ} (hC : ConvexOn ℝ univ C)
    (hd : DifferentiableAt ℝ C q) (f : ℝ) :
    noTradeBeliefs C q f = Icc (deriv C q - f) (deriv C q + f) := by
  rw [noTradeBeliefs_eq_Icc_oneSided hC,
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio q),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi q)]

/-- Non-vacuity of the differentiable convex case: for `exp` at `q = 0` the no-trade interval is
`[1 - f, 1 + f]`. -/
example (f : ℝ) : noTradeBeliefs Real.exp 0 f = Icc (1 - f) (1 + f) := by
  rw [noTradeBeliefs_eq_Icc_deriv convexOn_exp Real.differentiableAt_exp, Real.deriv_exp,
    Real.exp_zero]

/-- Non-vacuity of the convex-kink case: `C(q) = |q|` is convex with one-sided derivatives `∓1`
at `0`, so at `f = 0` its no-trade interval is `[-1, 1]`: the kink makes a spread by itself. -/
example : derivWithin (fun x : ℝ => |x|) (Iio 0) 0 = -1 ∧
    derivWithin (fun x : ℝ => |x|) (Ioi 0) 0 = 1 ∧
    noTradeBeliefs (fun x : ℝ => |x|) 0 0 = Icc (-1) 1 := by
  have hconv : ConvexOn ℝ univ (fun x : ℝ => |x|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hL : noTradeLowerBound (fun x : ℝ => |x|) 0 = ((-1 : ℝ) : EReal) := by
    refine noTradeLowerBound_eq_of (fun s hs => ?_) (fun z hz => ⟨-1, by norm_num, ?_⟩)
    · rw [chordSlope, charge, zero_add, abs_zero, sub_zero, abs_of_neg hs, neg_div,
        div_self hs.ne]
    · rw [chordSlope, charge]
      norm_num
      linarith
  have hU : noTradeUpperBound (fun x : ℝ => |x|) 0 = ((1 : ℝ) : EReal) := by
    refine noTradeUpperBound_eq_of (fun s hs => ?_) (fun z hz => ⟨1, by norm_num, ?_⟩)
    · rw [chordSlope, charge, zero_add, abs_zero, sub_zero, abs_of_pos hs, div_self hs.ne']
    · rw [chordSlope, charge]
      norm_num
      linarith
  have h1 := noTradeLowerBound_eq_leftDeriv hconv 0
  have h2 := noTradeUpperBound_eq_rightDeriv hconv 0
  rw [hL, EReal.coe_eq_coe_iff] at h1
  rw [hU, EReal.coe_eq_coe_iff] at h2
  refine ⟨h1.symm, h2.symm, ?_⟩
  rw [noTradeBeliefs_eq_Icc_oneSided hconv, ← h1, ← h2, sub_zero, add_zero]

/-- **Lemma 5** (lines 431-433): with `Δ_q = sup_{s<0} d_q - inf_{s>0} d_q`, the untruncated
no-trade interval is non-empty if and only if `2 f ≥ Δ_q`. -/
theorem noTradeBeliefs_nonempty_iff (C : ℝ → ℝ) (q f : ℝ) :
    (noTradeBeliefs C q f).Nonempty ↔ noTradeDelta C q ≤ ((2 * f : ℝ) : EReal) := by
  have hLbot := noTradeLowerBound_ne_bot C q
  have hUtop := noTradeUpperBound_ne_top C q
  constructor
  · rintro ⟨μ, hμ⟩
    rw [mem_noTradeBeliefs_iff] at hμ
    obtain ⟨h1, h2⟩ := hμ
    have hLtop : noTradeLowerBound C q ≠ ⊤ := by
      intro h
      rw [h, EReal.top_sub_coe] at h1
      exact EReal.coe_ne_top μ (top_le_iff.1 h1)
    have hUbot : noTradeUpperBound C q ≠ ⊥ := by
      intro h
      rw [h, EReal.bot_add] at h2
      exact EReal.coe_ne_bot μ (le_bot_iff.1 h2)
    obtain ⟨a, ha⟩ : ∃ a : ℝ, noTradeLowerBound C q = a :=
      ⟨_, (EReal.coe_toReal hLtop hLbot).symm⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, noTradeUpperBound C q = b :=
      ⟨_, (EReal.coe_toReal hUtop hUbot).symm⟩
    rw [ha, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
    rw [hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    rw [noTradeDelta, ha, hb, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  · intro h
    have hLtop : noTradeLowerBound C q ≠ ⊤ := by
      intro hL
      rw [noTradeDelta, hL, EReal.top_sub hUtop] at h
      exact EReal.coe_ne_top _ (top_le_iff.1 h)
    have hUbot : noTradeUpperBound C q ≠ ⊥ := by
      intro hU
      rw [noTradeDelta, hU, EReal.sub_bot hLbot] at h
      exact EReal.coe_ne_top _ (top_le_iff.1 h)
    obtain ⟨a, ha⟩ : ∃ a : ℝ, noTradeLowerBound C q = a :=
      ⟨_, (EReal.coe_toReal hLtop hLbot).symm⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, noTradeUpperBound C q = b :=
      ⟨_, (EReal.coe_toReal hUtop hUbot).symm⟩
    rw [noTradeDelta, ha, hb, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    refine ⟨(a + b) / 2, ?_⟩
    rw [mem_noTradeBeliefs_iff, ha, hb, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff]
    constructor <;> linarith

/-- **Lemma 5** (convex case): for a convex cost the no-trade interval is non-empty at every fee
`f ≥ 0`, since `Δ_q ≤ 0 ≤ 2 f`. -/
theorem noTradeBeliefs_nonempty_of_convexOn {C : ℝ → ℝ} (hC : ConvexOn ℝ univ C) (q : ℝ)
    {f : ℝ} (hf : 0 ≤ f) : (noTradeBeliefs C q f).Nonempty :=
  (noTradeBeliefs_nonempty_iff C q f).2
    ((noTradeDelta_nonpos hC q).trans (EReal.coe_nonneg.2 (by linarith)))

/-- Non-vacuity of `noTradeBeliefs_nonempty_of_convexOn`: the convex cost `exp` at `q = 0` with
fee `0`. -/
example : (noTradeBeliefs Real.exp 0 0).Nonempty :=
  noTradeBeliefs_nonempty_of_convexOn convexOn_exp 0 le_rfl

/-- **Lemma 5** (chord coherence puts the bounds in the hull, lines 433-435 and 444-447): if
every chord slope at `q` lies in a compact set `K` (for instance a closed payoff hull `[lo, hi]`),
then the lower bound `sup_{s<0} d_q(s)` is a real number in `K`. -/
theorem noTradeLowerBound_mem_of_isCompact {C : ℝ → ℝ} {q : ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hCK : ∀ s, s ≠ 0 → chordSlope C q s ∈ K) : ∃ a ∈ K, noTradeLowerBound C q = a := by
  obtain ⟨M, hM⟩ := hK.bddAbove
  have hLtop : noTradeLowerBound C q ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top M)
      (iSup₂_le fun s hs => EReal.coe_le_coe_iff.2 (hM (hCK s hs.ne)))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, noTradeLowerBound C q = a :=
    ⟨_, (EReal.coe_toReal hLtop (noTradeLowerBound_ne_bot C q)).symm⟩
  refine ⟨a, ?_, ha⟩
  rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hlt : ((a - ε : ℝ) : EReal) < noTradeLowerBound C q := by
    rw [ha, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hs0, hs'⟩ := lt_iSup_iff.1 hs
  have hle : chordSlope C q s ≤ a := by
    rw [← EReal.coe_le_coe_iff, ← ha]
    exact le_iSup₂_of_le s hs0 le_rfl
  rw [EReal.coe_lt_coe_iff] at hs'
  refine ⟨chordSlope C q s, hCK s hs0.ne, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- **Lemma 5** (chord coherence puts the bounds in the hull, lines 433-435 and 444-447): if
every chord slope at `q` lies in a compact set `K`, then the upper bound `inf_{s>0} d_q(s)` is a
real number in `K`. -/
theorem noTradeUpperBound_mem_of_isCompact {C : ℝ → ℝ} {q : ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hCK : ∀ s, s ≠ 0 → chordSlope C q s ∈ K) : ∃ b ∈ K, noTradeUpperBound C q = b := by
  obtain ⟨M, hM⟩ := hK.bddBelow
  have hUbot : noTradeUpperBound C q ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot M)
      (le_iInf₂ fun s hs => EReal.coe_le_coe_iff.2 (hM (hCK s hs.ne')))
  obtain ⟨b, hb⟩ : ∃ b : ℝ, noTradeUpperBound C q = b :=
    ⟨_, (EReal.coe_toReal (noTradeUpperBound_ne_top C q) hUbot).symm⟩
  refine ⟨b, ?_, hb⟩
  rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hlt : noTradeUpperBound C q < ((b + ε : ℝ) : EReal) := by
    rw [hb, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨s, hs⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hs0, hs'⟩ := iInf_lt_iff.1 hs
  have hle : b ≤ chordSlope C q s := by
    rw [← EReal.coe_le_coe_iff, ← hb]
    exact iInf₂_le_of_le s hs0 le_rfl
  rw [EReal.coe_lt_coe_iff] at hs'
  refine ⟨chordSlope C q s, hCK s hs0.ne', ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- **Lemma 5** (lines 433-435): if every chord slope at `q` lies in a compact convex set `K`,
the no-trade interval meets `K` if and only if `2 f ≥ Δ_q`: both bounds lie in `K`, so their
midpoint does. -/
theorem noTradeBeliefs_inter_nonempty_iff_of_isCompact {C : ℝ → ℝ} {q : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hCK : ∀ s, s ≠ 0 → chordSlope C q s ∈ K) (f : ℝ) :
    (noTradeBeliefs C q f ∩ K).Nonempty ↔ noTradeDelta C q ≤ ((2 * f : ℝ) : EReal) := by
  constructor
  · rintro ⟨μ, hμ, -⟩
    exact (noTradeBeliefs_nonempty_iff C q f).1 ⟨μ, hμ⟩
  · intro h
    obtain ⟨a, haK, ha⟩ := noTradeLowerBound_mem_of_isCompact hK hCK
    obtain ⟨b, hbK, hb⟩ := noTradeUpperBound_mem_of_isCompact hK hCK
    rw [noTradeDelta, ha, hb, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    refine ⟨(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b, ?_, ?_⟩
    · rw [mem_noTradeBeliefs_iff, ha, hb, ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> linarith
    · simpa only [smul_eq_mul] using hKc haK hbK (by norm_num) (by norm_num) (by norm_num)

/-- **Lemma 5** (lines 433-435), for chord-coherent costs with finitely many outcomes: both
bounds `sup_{s<0} d_q(s)` and `inf_{s>0} d_q(s)` are real numbers in the payoff hull. -/
theorem noTradeBounds_mem_convexHull {Ω : Type*} [Finite Ω] {φ : Ω → ℝ} {C : ℝ → ℝ}
    (hcoh : ChordCoherent φ C) (q : ℝ) :
    (∃ a ∈ convexHull ℝ (range φ), noTradeLowerBound C q = a) ∧
      (∃ b ∈ convexHull ℝ (range φ), noTradeUpperBound C q = b) :=
  ⟨noTradeLowerBound_mem_of_isCompact ((finite_range φ).isCompact_convexHull ℝ) (hcoh q),
    noTradeUpperBound_mem_of_isCompact ((finite_range φ).isCompact_convexHull ℝ) (hcoh q)⟩

/-- **Lemma 5** (lines 433-435), for chord-coherent costs with finitely many outcomes: the
no-trade interval meets the payoff hull if and only if `2 f ≥ Δ_q`. -/
theorem noTradeBeliefs_inter_convexHull_nonempty_iff {Ω : Type*} [Finite Ω] {φ : Ω → ℝ}
    {C : ℝ → ℝ} (hcoh : ChordCoherent φ C) (q f : ℝ) :
    (noTradeBeliefs C q f ∩ convexHull ℝ (range φ)).Nonempty ↔
      noTradeDelta C q ≤ ((2 * f : ℝ) : EReal) :=
  noTradeBeliefs_inter_nonempty_iff_of_isCompact ((finite_range φ).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) (hcoh q) f

/-- **Lemma 5** (lines 433-435), for a cost whose chord slopes at `q` lie in a closed hull
`[lo, hi]`: both bounds lie in `[lo, hi]`, and the no-trade interval meets `[lo, hi]` if and only
if `2 f ≥ Δ_q`. -/
theorem noTradeBeliefs_inter_Icc_nonempty_iff {C : ℝ → ℝ} {q lo hi : ℝ}
    (hCK : ∀ s, s ≠ 0 → chordSlope C q s ∈ Icc lo hi) (f : ℝ) :
    (∃ a ∈ Icc lo hi, noTradeLowerBound C q = a) ∧ (∃ b ∈ Icc lo hi, noTradeUpperBound C q = b) ∧
      ((noTradeBeliefs C q f ∩ Icc lo hi).Nonempty ↔ noTradeDelta C q ≤ ((2 * f : ℝ) : EReal)) :=
  ⟨noTradeLowerBound_mem_of_isCompact isCompact_Icc hCK,
    noTradeUpperBound_mem_of_isCompact isCompact_Icc hCK,
    noTradeBeliefs_inter_nonempty_iff_of_isCompact isCompact_Icc (convex_Icc lo hi) hCK f⟩

/-! ### Chord coherence and the hull: witnesses and the unrestricted regime -/

/-- Non-vacuity of the chord-coherent case of Lemma 5: the non-convex cost `sin` is
chord-coherent for the payoffs `±1` (`pmOnePayoff`, hull `[-1, 1]`), being `1`-Lipschitz. -/
theorem chordCoherent_pmOnePayoff_sin : ChordCoherent pmOnePayoff Real.sin := by
  intro q s hs
  rw [convexHull_range_pmOnePayoff, mem_Icc, ← abs_le, chordSlope, charge, abs_div,
    div_le_one (abs_pos.2 hs)]
  simpa using Real.abs_sin_sub_sin_le (q + s) q

/-- Non-vacuity of `noTradeBeliefs_inter_convexHull_nonempty_iff`: it applies to the
chord-coherent, non-convex cost `sin` with the payoffs `±1`. -/
example (q f : ℝ) :
    (noTradeBeliefs Real.sin q f ∩ convexHull ℝ (range pmOnePayoff)).Nonempty ↔
      noTradeDelta Real.sin q ≤ ((2 * f : ℝ) : EReal) :=
  noTradeBeliefs_inter_convexHull_nonempty_iff chordCoherent_pmOnePayoff_sin q f

/-- Non-vacuity of `noTradeBounds_mem_convexHull`: for the chord-coherent cost `sin` with the
payoffs `±1`, both bounds of the no-trade interval are real numbers in `[-1, 1]`. -/
example (q : ℝ) :
    (∃ a ∈ Icc (-1 : ℝ) 1, noTradeLowerBound Real.sin q = a) ∧
      (∃ b ∈ Icc (-1 : ℝ) 1, noTradeUpperBound Real.sin q = b) := by
  rw [← convexHull_range_pmOnePayoff]
  exact noTradeBounds_mem_convexHull chordCoherent_pmOnePayoff_sin q

/-- Non-vacuity of `noTradeBeliefs_inter_Icc_nonempty_iff`: the chord slopes of `sin` lie in the
closed hull `[-1, 1]`. -/
example (q f : ℝ) :
    (noTradeBeliefs Real.sin q f ∩ Icc (-1) 1).Nonempty ↔
      noTradeDelta Real.sin q ≤ ((2 * f : ℝ) : EReal) :=
  (noTradeBeliefs_inter_Icc_nonempty_iff
    (fun s hs => convexHull_range_pmOnePayoff ▸ chordCoherent_pmOnePayoff_sin q s hs) f).2.2

/-- In the unrestricted regime (Section 1: a security settling at a real quantity, payoff hull
`ℝ`), every cost is chord-coherent, for instance `C(q) = -q^2`. -/
theorem chordCoherent_id_neg_sq : ChordCoherent (fun x : ℝ => x) (fun x => -x ^ 2) := by
  intro q s _
  rw [range_id', convexHull_univ]
  exact mem_univ _

/-- The chord slopes of `C(q) = -q^2` at `q = 0` are `d_0(s) = -s`. -/
private lemma chordSlope_neg_sq_zero {s : ℝ} (hs : s ≠ 0) :
    chordSlope (fun x => -x ^ 2) 0 s = -s := by
  simp only [chordSlope, charge]
  rw [div_eq_iff hs]
  ring

/-- For `C(q) = -q^2` at `q = 0` the lower bound `sup_{s<0} d_0(s) = sup_{s<0} (-s)` is `+∞`. -/
theorem noTradeLowerBound_neg_sq_eq_top : noTradeLowerBound (fun x => -x ^ 2) 0 = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hs : -(|y| + 1) < 0 := by linarith [abs_nonneg y]
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (-(|y| + 1)) hs le_rfl)
  rw [EReal.coe_lt_coe_iff, chordSlope_neg_sq_zero hs.ne]
  linarith [le_abs_self y]

/-- Lemma 5 (lines 433-435), the step "both bounds lie in the hull", in the unrestricted regime:
a bound of a chord-coherent cost can be infinite there. The cost `C(q) = -q^2` (payoff hull `ℝ`)
has lower bound `+∞` at `q = 0`, which is not a point of the hull. With a closed bounded hull the
step holds (`noTradeBounds_mem_convexHull`, `noTradeLowerBound_mem_of_isCompact`), and the
conclusion of Lemma 5 holds in either regime (`noTradeBeliefs_nonempty_iff`). -/
theorem noTradeLowerBound_not_mem_hull_unrestricted :
    ¬ ∀ C : ℝ → ℝ, ChordCoherent (fun x : ℝ => x) C →
      ∃ a ∈ convexHull ℝ (range fun x : ℝ => x), noTradeLowerBound C 0 = a := by
  intro h
  obtain ⟨a, -, ha⟩ := h _ chordCoherent_id_neg_sq
  rw [noTradeLowerBound_neg_sq_eq_top] at ha
  exact EReal.coe_ne_top a ha.symm

/-! ### The examples after Lemma 5 -/

/-- The chord slopes of the linear cost `C(q) = 100 q` all equal `100`. -/
theorem chordSlope_linearCost (q : ℝ) {s : ℝ} (hs : s ≠ 0) :
    chordSlope (fun x => 100 * x) q s = 100 := by
  rw [chordSlope, charge, show 100 * (q + s) - 100 * q = 100 * s by ring, mul_div_assoc,
    div_self hs, mul_one]

/-- Example after Lemma 5 (lines 451-453): `C(q) = 100 q` has `Δ_q = 0` at every state. -/
theorem noTradeDelta_linearCost (q : ℝ) : noTradeDelta (fun x => 100 * x) q = 0 := by
  have hL : noTradeLowerBound (fun x => 100 * x) q = ((100 : ℝ) : EReal) :=
    noTradeLowerBound_eq_of (fun s hs => (chordSlope_linearCost q hs.ne).le)
      (fun z hz => ⟨-1, by norm_num, by rwa [chordSlope_linearCost q (by norm_num)]⟩)
  have hU : noTradeUpperBound (fun x => 100 * x) q = ((100 : ℝ) : EReal) :=
    noTradeUpperBound_eq_of (fun s hs => (chordSlope_linearCost q hs.ne').ge)
      (fun z hz => ⟨1, by norm_num, by rwa [chordSlope_linearCost q (by norm_num)]⟩)
  rw [noTradeDelta, hL, hU, ← EReal.coe_sub, sub_self, EReal.coe_zero]

/-- Example after Lemma 5 (lines 451-454): for `C(q) = 100 q` the untruncated no-trade interval
is `[100 - f, 100 + f]`. -/
theorem noTradeBeliefs_linearCost (q f : ℝ) :
    noTradeBeliefs (fun x => 100 * x) q f = Icc (100 - f) (100 + f) := by
  ext μ
  simp only [noTradeBeliefs, feeCost, charge, mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    simp only [abs_one, abs_neg, mul_one] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ s
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      nlinarith [mul_le_mul_of_nonneg_right h2 hs]
    · rw [abs_of_neg hs]
      nlinarith [mul_le_mul_of_nonpos_right h1 hs.le]

/-- Example after Lemma 5 (line 453): at `f = 0` the untruncated interval of `C(q) = 100 q` is the
single point `{100}`. -/
theorem noTradeBeliefs_linearCost_zero (q : ℝ) :
    noTradeBeliefs (fun x => 100 * x) q 0 = {100} := by
  rw [noTradeBeliefs_linearCost, sub_zero, add_zero, Icc_self]

/-- Example after Lemma 5 (line 453): the untruncated interval of `C(q) = 100 q` is non-empty for
every `f ≥ 0`. -/
theorem noTradeBeliefs_linearCost_nonempty (q : ℝ) {f : ℝ} (hf : 0 ≤ f) :
    (noTradeBeliefs (fun x => 100 * x) q f).Nonempty :=
  ⟨100, by rw [noTradeBeliefs_linearCost]; constructor <;> linarith⟩

/-- `C(q) = 100 q` is not chord-coherent for the payoffs `±1`: its chord slope `100` lies outside
`[-1, 1]` (example after Lemma 5, line 452). -/
theorem not_chordCoherent_linearCost : ¬ ChordCoherent pmOnePayoff (fun x => 100 * x) := by
  intro h
  have h1 := h 0 1 one_ne_zero
  rw [chordSlope_linearCost 0 one_ne_zero, convexHull_range_pmOnePayoff] at h1
  norm_num at h1

/-- Example after Lemma 5, corrected (lines 453-455): with payoffs `±1`, the admissible no-trade
beliefs of `C(q) = 100 q` are `[100 - f, 100 + f] ∩ [-1, 1]`. -/
theorem noTradeBeliefs_linearCost_inter_hull (q f : ℝ) :
    noTradeBeliefs (fun x => 100 * x) q f ∩ convexHull ℝ (range pmOnePayoff) =
      Icc (100 - f) (100 + f) ∩ Icc (-1) 1 := by
  rw [noTradeBeliefs_linearCost, convexHull_range_pmOnePayoff]

/-- Example after Lemma 5, corrected (lines 453-455): with payoffs `±1`, no admissible belief
declines to trade against `C(q) = 100 q` exactly when `f < 99`. -/
theorem noTradeBeliefs_linearCost_inter_hull_eq_empty_iff (q f : ℝ) :
    noTradeBeliefs (fun x => 100 * x) q f ∩ convexHull ℝ (range pmOnePayoff) = ∅ ↔ f < 99 := by
  rw [noTradeBeliefs_linearCost_inter_hull]
  constructor
  · intro h
    by_contra hf'
    have hf : 99 ≤ f := not_lt.1 hf'
    have h1 : (1 : ℝ) ∈ Icc (100 - f) (100 + f) ∩ Icc (-1) 1 :=
      ⟨⟨by linarith, by linarith⟩, by norm_num, le_rfl⟩
    rw [h] at h1
    exact h1
  · intro hf
    refine eq_empty_iff_forall_notMem.2 fun μ hμ => ?_
    obtain ⟨⟨h1, -⟩, -, h3⟩ := hμ
    linarith

/-- Example after Lemma 5 (lines 451-455), at a large fee: the admissible no-trade set of
`C(q) = 100 q` is not empty at every fee `f ≥ 0`, since at `f = 99` the belief `1` admits no
profitable trade. It is empty exactly when `f < 99`
(`noTradeBeliefs_linearCost_inter_hull_eq_empty_iff`). -/
theorem not_forall_linearCost_noTrade_inter_hull_empty :
    ¬ ∀ q f : ℝ, 0 ≤ f →
      noTradeBeliefs (fun x => 100 * x) q f ∩ convexHull ℝ (range pmOnePayoff) = ∅ := by
  intro h
  have h1 := (noTradeBeliefs_linearCost_inter_hull_eq_empty_iff 0 99).1 (h 0 99 (by norm_num))
  norm_num at h1

/-- Example after Lemma 5 (line 455): for `f < 99`, selling one share to `C(q) = 100 q` is a
sure profit from every state `q`. -/
theorem isSureProfit_linearCost {f : ℝ} (hf : f < 99) (q : ℝ) :
    IsSureProfit pmOnePayoff (fun x => 100 * x) f q (-1) := by
  intro b
  cases b <;> simp [fillProfit, charge, pmOnePayoff] <;> linarith

/-- Example after Lemma 5 (line 455): for `f < 99` the maker `C(q) = 100 q` is arbitraged from
every state. -/
theorem linearCost_arbitraged_everywhere {f : ℝ} (hf : f < 99) :
    ∀ q, ∃ s, IsSureProfit pmOnePayoff (fun x => 100 * x) f q s :=
  fun q => ⟨-1, isSureProfit_linearCost hf q⟩

/-- Example after Lemma 5, corrected (line 455): the maker `C(q) = 100 q` with payoffs `±1` is
free of arbitrage at fee `f` exactly when `f ≥ 99`. -/
theorem noArbitrage_linearCost_iff (f : ℝ) :
    NoArbitrage pmOnePayoff (fun x => 100 * x) f ↔ 99 ≤ f := by
  constructor
  · intro h
    by_contra hf
    exact h 0 (-1) (isSureProfit_linearCost (not_le.1 hf) 0)
  · intro hf q s h
    have h1 := h true
    simp only [fillProfit, charge, pmOnePayoff, ite_true] at h1
    nlinarith [neg_abs_le s, mul_le_mul_of_nonneg_right hf (abs_nonneg s)]

/-- For `C(q) = a sin q` with `a > 0`, every belief has a strictly profitable frictionless fill
at `q = 0`. -/
private lemma exists_profitable_fill_sinCost {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    ∃ s, 0 < μ * s - charge (fun x => a * Real.sin x) 0 s := by
  rcases le_or_gt μ 0 with hμ | hμ
  · refine ⟨-(Real.pi / 2), ?_⟩
    simp only [charge, zero_add, Real.sin_neg, Real.sin_pi_div_two, Real.sin_zero, mul_zero,
      sub_zero]
    nlinarith [Real.pi_pos]
  · refine ⟨Real.pi / 2 + Real.pi, ?_⟩
    simp only [charge, zero_add, Real.sin_add_pi, Real.sin_pi_div_two, Real.sin_zero, mul_zero,
      sub_zero]
    nlinarith [Real.pi_pos]

/-- Example after Lemma 5 (lines 462-464): for `C(q) = a sin q` with `a > 0`, at `q = 0` the
belief `μ = 0` admits no profitable trade at fee `f` exactly when `f ≥ a`. -/
theorem zero_mem_noTradeBeliefs_sinCost_iff {a f : ℝ} (ha : 0 < a) :
    (0 : ℝ) ∈ noTradeBeliefs (fun x => a * Real.sin x) 0 f ↔ a ≤ f := by
  simp only [noTradeBeliefs, feeCost, charge, mem_ofPred_eq, zero_mul, zero_add, Real.sin_zero,
    mul_zero, sub_zero]
  constructor
  · intro h
    by_contra hle
    have hlt : f < a := not_le.1 hle
    set t := min 1 ((a - f) / a) with ht
    have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) ha)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hta : t * a ≤ a - f := (le_div_iff₀ ha).1 (min_le_right _ _)
    have hsin := Real.sin_gt_sub_cube ht0
    have h' := h (-t)
    rw [Real.sin_neg, abs_neg, abs_of_pos ht0] at h'
    have key : 0 < a * t ^ 2 * (1 - t / 6) :=
      mul_pos (mul_pos ha (pow_pos ht0 2)) (by linarith)
    nlinarith [mul_lt_mul_of_pos_left hsin ha, mul_le_mul_of_nonneg_left hta ht0.le]
  · intro hf s
    have h1 : -|s| ≤ Real.sin s := by
      have := Real.abs_sin_le_abs (x := s)
      linarith [neg_abs_le (Real.sin s)]
    nlinarith [mul_le_mul_of_nonneg_right hf (abs_nonneg s), mul_le_mul_of_nonneg_left h1 ha.le]

/-- Example after Lemma 5 (line 464): for `C(q) = a sin q` with `a > 0`, at `q = 0` every belief
profits frictionlessly: the maximal expected profit `Π_C(0, μ)` is strictly positive. -/
theorem traderProfit_sinCost_pos {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    0 < traderProfit (fun x => a * Real.sin x) 0 μ := by
  obtain ⟨s, hs⟩ := exists_profitable_fill_sinCost ha μ
  exact lt_of_lt_of_le (EReal.coe_pos.2 hs)
    (le_iSup (fun x => ((μ * x - charge (fun x => a * Real.sin x) 0 x : ℝ) : EReal)) s)

/-- Example after Lemma 5 (line 464): for `C(q) = a sin q` with `a > 0`, at `q = 0` and `f = 0`
no belief declines to trade. -/
theorem noTradeBeliefs_sinCost_zero_fee {a : ℝ} (ha : 0 < a) :
    noTradeBeliefs (fun x => a * Real.sin x) 0 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun μ hμ => ?_
  obtain ⟨s, hs⟩ := exists_profitable_fill_sinCost ha μ
  have h1 := hμ s
  simp only [feeCost, zero_mul, add_zero] at h1
  linarith

end Papers.arxiv_2611_00502
