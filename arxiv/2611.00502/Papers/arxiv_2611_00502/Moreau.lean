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
public import Papers.arxiv_2611_00502.Envelope
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A deep co-quoter is Moreau smoothing

This file formalizes Proposition 9 of arXiv:2611.00502v1 (P. Cotton, *Non-Convex Market
Makers*), its proof, and the remarks that follow it (lines 572-634). The Moreau envelope
`e_λ C(x) = inf_y [C y + (x - y)^2 / (2 λ)]` is `moreau lam C` of `Defs`, in `EReal`;
`moreauReal lam C` is its real version and `moreauArgmin lam C x` the set `M(x)` of minimizers.

## Main results

* `moreau_eq_infConv`, `moreau_eq_infConvFin`: merging a maker with a quadratic co-quoter of cost
  `s^2 / (2 λ)` is the Moreau envelope (Proposition 9). `moreau_eq_coe_iff_mem_moreauArgmin`,
  `moreauArgmin_nonempty`, `moreauArgmin_nonempty_of_chordSlope_mem`: the paper's "min" is
  attained, for a continuous cost with at most linear decay and for a coherent cost.
* `moreau_chordSlope_mem`: **Proposition 9 (i)**, coherence is preserved: chord slopes of `C` in
  `[a, b]` give a finite envelope with chord slopes in `[a, b]`, for every `λ > 0`.
  `moreau_chordCoherent` is its no-arbitrage form ("adding depth ... without ever creating
  arbitrage").
* `moreau_hasDerivWithinAt_Ici`, `moreau_hasDerivWithinAt_Iic`, `moreau_jump_eq`:
  **Proposition 9 (ii)** in general form: the right and left derivatives of the envelope at `x₀`
  are `(x₀ - max M(x₀)) / λ` and `(x₀ - min M(x₀)) / λ`, so the downward jump in marginal price
  is `(max M(x₀) - min M(x₀)) / λ`; `moreau_jump_eq_of_chordSlope_mem` is the case of a coherent
  cost. `moreau_jump_eq_of_moreauArgmin_eq_pair` is the crossing with
  two competing minimizers `y₁ < y₂` (jump `(y₂ - y₁) / λ`), `moreau_jump_le` the bound `D / λ`,
  `moreau_jump_nonneg` and `moreau_jump_pos_iff` say the jump is downward and positive exactly at
  a crossing, and `moreau_hasDerivAt_of_moreauArgmin_eq` is the envelope theorem away from
  crossings.
* `doubleWell_moreauArgmin_zero_of_lt`, `doubleWell_moreauArgmin_zero_of_le`,
  `doubleWell_moreau_jump`: **Proposition 9 (iii)**: for the double well
  `C y = α min (|y - c|, |y + c|)` the minimizers at `0` are `±λ α` while `λ α < c` and `±c`
  after, and the jump at `0` is `2 α`, then `2 c / λ`.
* `doubleWell_moreau_wells`, `doubleWell_moreauReal_zero`, `doubleWell_moreau_off_contact`,
  `doubleWell_moreau_not_convexOn`: the remarks after the proof (lines 614-627): `e_λ C(±c) = 0`,
  `e_λ C ≥ 0`, `e_λ C(0) = α c - λ α^2 / 2` or `c^2 / (2 λ)`, always positive; the convex envelope
  vanishes at `0`, which stays off the contact set at every depth with gap `e_λ C(0)`
  (`c^2 / (2 λ)` once `λ ≥ c / α`); the envelope is never convex.
  `doubleWell_moreau_chordCoherent`: the double well is coherent at every depth.
* `sinCost_moreau_second_deriv`, `sinCost_moreau_not_convexOn`, `sinCost_deriv2_eq`: the example
  `C y = a sin y` with `λ |a| < 1`: a unique minimizer `y*(x)` solving `y* + λ a cos y* = x`,
  `(e_λ C)' = (x - y*) / λ` and `(e_λ C)'' = C''(y*) / (1 + λ C''(y*))`, negative exactly where
  `C''(y*) < 0`; the envelope is smooth and not convex.

## Formalization notes

* `λ > 0` throughout (the co-quoter's liquidity); for `λ ≤ 0` the objective is not a Moreau
  envelope (`(x - y)^2 / 0 = 0` in Lean, and `λ < 0` can give `-∞`).
* Proposition 9 (ii) is stated by the paper without hypotheses. It is formalized for a continuous
  cost with at most linear decay, `k - L |y| ≤ C y`, which makes minimizers exist at every `x` and
  the extreme minimizers `max M(x₀)`, `min M(x₀)` exist (they are certified by `IsGreatest` and
  `IsLeast`, so `sSup` and `sInf` are not junk values). This covers every cost whose chord slopes
  lie in a bounded interval `[a, b]`, in particular every coherent cost of the bounded regime
  (`moreau_hyp_of_chordSlope_mem`), the double well and the sine example. The proof is
  the paper's (Danskin-type) argument, with a monotone selection of minimizers in place of
  compactness.
* Proposition 9 (iii) uses `0 < α` and `0 < c`, implicit in the paper's "double well" (for
  `α < 0` the jump at `0` is nonnegative and so is not `2 α`: `doubleWell_moreau_jump_ne_of_neg`).
  The bound `α < 1` is used only to make the merged venue coherent for payoffs `±1`
  (`doubleWell_moreau_chordCoherent`).
* In the sine example the amplitude `a` is positive, as in Section 5 ("a state `a` above its flat
  envelope", line 463), and then `λ a < 1` is `λ |a| < 1`, the hypothesis used here. A bound on
  `|a|` is what the example needs: for `a = -2`, `λ = 1` the minimizer at `x = -π/2` is not unique
  and the envelope has a kink there (`sinCost_moreau_two_minimizers_of_neg`).
* "Twice differentiable" is stated as `HasDerivAt` for `e_λ C` and for its derivative at every
  `x`, and `C''` as `deriv^[2]`.

Prose without a precise mathematical claim is not formalized: the reading of `λ` as liquidity
and price impact `1 / λ` (lines 632-634), "depth attenuates the envelope gap and regularizes
crossing geometry" as a general statement (lines 625-627, formalized only for the double well),
and the lasso-and-ridge dictionary of lines 636-640.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2611_00502

open Set Filter Topology

variable {Ω : Type*}

/-! ### The Moreau envelope, its real version and its minimizers -/

/-- The Moreau envelope `e_λ C` of Proposition 9 as a real-valued function. It is meaningful
where `moreau lam C` is finite, which holds everywhere when `λ > 0` and the chord slopes of `C`
are bounded (`moreau_chordSlope_mem`) or `C` is continuous and decays at most linearly
(`coe_moreauReal_of_continuous`); every statement about it carries such a hypothesis. -/
def moreauReal (lam : ℝ) (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  (moreau lam C x).toReal

/-- The set `M(x)` of minimizers of `y ↦ C y + (x - y)^2 / (2 λ)`: the competing minimizers of
Proposition 9 (ii). -/
def moreauArgmin (lam : ℝ) (C : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {y | ∀ z, C y + (x - y) ^ 2 / (2 * lam) ≤ C z + (x - z) ^ 2 / (2 * lam)}

/-- Every value of the objective `C y + (x - y)^2 / (2 λ)` bounds the Moreau envelope above. -/
theorem moreau_le_coe (lam : ℝ) (C : ℝ → ℝ) (x y : ℝ) :
    moreau lam C x ≤ ((C y + (x - y) ^ 2 / (2 * lam) : ℝ) : EReal) :=
  iInf_le (fun y => ((C y + (x - y) ^ 2 / (2 * lam) : ℝ) : EReal)) y

/-- The Moreau envelope of a finite cost is never `+∞`. -/
theorem moreau_ne_top (lam : ℝ) (C : ℝ → ℝ) (x : ℝ) : moreau lam C x ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (moreau_le_coe lam C x x)

/-- A real number lies below the Moreau envelope exactly when it lies below every value of the
objective. -/
theorem coe_le_moreau_iff {lam : ℝ} {C : ℝ → ℝ} {x r : ℝ} :
    (r : EReal) ≤ moreau lam C x ↔ ∀ y, r ≤ C y + (x - y) ^ 2 / (2 * lam) := by
  simp only [moreau, le_iInf_iff, EReal.coe_le_coe_iff]

/-- Where the Moreau envelope is finite it is the real number `moreauReal lam C x`. -/
theorem coe_moreauReal {lam : ℝ} {C : ℝ → ℝ} {x : ℝ} (h : moreau lam C x ≠ ⊥) :
    (moreauReal lam C x : EReal) = moreau lam C x :=
  EReal.coe_toReal (moreau_ne_top lam C x) h

/-- Where the Moreau envelope is finite, its real version lies below every value of the
objective. -/
theorem moreauReal_le {lam : ℝ} {C : ℝ → ℝ} {x : ℝ} (h : moreau lam C x ≠ ⊥) (y : ℝ) :
    moreauReal lam C x ≤ C y + (x - y) ^ 2 / (2 * lam) := by
  rw [← EReal.coe_le_coe_iff, coe_moreauReal h]
  exact moreau_le_coe lam C x y

/-- A lower bound for every value of the objective is a lower bound for the real Moreau
envelope (and makes the envelope finite). -/
theorem le_moreauReal {lam : ℝ} {C : ℝ → ℝ} {x r : ℝ}
    (h : ∀ y, r ≤ C y + (x - y) ^ 2 / (2 * lam)) : r ≤ moreauReal lam C x := by
  have h' : (r : EReal) ≤ moreau lam C x := coe_le_moreau_iff.2 h
  rw [← EReal.coe_le_coe_iff, coe_moreauReal (ne_bot_of_le_ne_bot (EReal.coe_ne_bot r) h')]
  exact h'

/-- The "min" of Proposition 9: the infimum is attained at `y` exactly when `y` is a minimizer of
the objective. -/
theorem moreau_eq_coe_iff_mem_moreauArgmin {lam : ℝ} {C : ℝ → ℝ} {x y : ℝ} :
    moreau lam C x = ((C y + (x - y) ^ 2 / (2 * lam) : ℝ) : EReal) ↔
      y ∈ moreauArgmin lam C x := by
  constructor
  · intro h z
    have hz := moreau_le_coe lam C x z
    rw [h, EReal.coe_le_coe_iff] at hz
    exact hz
  · intro h
    exact le_antisymm (moreau_le_coe lam C x y) (coe_le_moreau_iff.2 h)

/-- At a minimizer `y`, the real Moreau envelope is the value of the objective at `y`. -/
theorem moreauReal_eq_of_mem {lam : ℝ} {C : ℝ → ℝ} {x y : ℝ} (hy : y ∈ moreauArgmin lam C x) :
    moreauReal lam C x = C y + (x - y) ^ 2 / (2 * lam) := by
  rw [moreauReal, moreau_eq_coe_iff_mem_moreauArgmin.2 hy, EReal.toReal_coe]

/-! ### The merge (Proposition 9) -/

/-- **Proposition 9** (the merge, lines 573-575 and 593-595): merging a maker with cost `C` with
a quadratic co-quoter of cost `s^2 / (2 λ)` is their infimal convolution, the Moreau envelope
`e_λ C(x) = inf_y [C y + (x - y)^2 / (2 λ)]`. -/
theorem moreau_eq_infConv (lam : ℝ) (C : ℝ → ℝ) :
    moreau lam C = infConv C (fun s => s ^ 2 / (2 * lam)) :=
  rfl

/-- **Proposition 9** (the merge, lines 573-575), as the merge of Lemma 6 with `n = 2` makers:
the infimum of `C s₁ + s₂^2 / (2 λ)` over the splits `s₁ + s₂ = x` of the demand between the
maker and the co-quoter is the Moreau envelope. -/
theorem moreau_eq_infConvFin (lam : ℝ) (C : ℝ → ℝ) (x : ℝ) :
    moreau lam C x = infConvFin ![C, fun s => s ^ 2 / (2 * lam)] x := by
  apply le_antisymm
  · refine le_iInf₂ fun s hs => ?_
    rw [Fin.sum_univ_two] at hs
    have h1 : s 1 = x - s 0 := by linarith
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1]
    exact moreau_le_coe lam C x (s 0)
  · refine le_iInf fun y => ?_
    refine (iInf₂_le ![y, x - y] (by simp)).trans_eq ?_
    simp

/-! ### Existence and monotonicity of minimizers -/

/-- A cost that decays at most linearly, `k - L |y| ≤ C y`, makes the objective of the Moreau
envelope grow at least like `|y|`. -/
private theorem moreau_objective_ge {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hk : ∀ y, k - L * |y| ≤ C y) (x y : ℝ) :
    k - x ^ 2 / (2 * lam) - lam * (|L| + 1) ^ 2 + |y| ≤ C y + (x - y) ^ 2 / (2 * lam) := by
  have h1 : k - |L| * |y| ≤ C y :=
    le_trans (by nlinarith [le_abs_self L, abs_nonneg y]) (hk y)
  have h2 : (|L| + 1) * |y| ≤ (x ^ 2 + (x - y) ^ 2) / (2 * lam) + lam * (|L| + 1) ^ 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * x - y), sq_nonneg (|y| - 2 * lam * (|L| + 1)), sq_abs y]
  rw [add_div] at h2
  linarith

/-- **Proposition 9** (the "min" is attained): if `λ > 0` and `C` is continuous and decays at
most linearly, `k - L |y| ≤ C y`, then `y ↦ C y + (x - y)^2 / (2 λ)` attains its infimum at every
`x`. -/
theorem moreauArgmin_nonempty {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam) (hC : Continuous C)
    (hk : ∀ y, k - L * |y| ≤ C y) (x : ℝ) : (moreauArgmin lam C x).Nonempty := by
  have hcont : Continuous fun y => C y + (x - y) ^ 2 / (2 * lam) := by fun_prop
  obtain ⟨y, hy⟩ := hcont.exists_forall_le' x (by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop
      (C x - (k - x ^ 2 / (2 * lam) - lam * (|L| + 1) ^ 2))] with y hy
    rw [Real.norm_eq_abs] at hy
    have h := moreau_objective_ge hlam hk x y
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero]
    linarith)
  exact ⟨y, hy⟩

/-- Under the hypotheses of `moreauArgmin_nonempty` the Moreau envelope is finite everywhere. -/
theorem coe_moreauReal_of_continuous {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hC : Continuous C) (hk : ∀ y, k - L * |y| ≤ C y) (x : ℝ) :
    (moreauReal lam C x : EReal) = moreau lam C x := by
  obtain ⟨y, hy⟩ := moreauArgmin_nonempty hlam hC hk x
  refine coe_moreauReal ?_
  rw [moreau_eq_coe_iff_mem_moreauArgmin.2 hy]
  exact EReal.coe_ne_bot _

/-- Minimizers move monotonically with the demand (proof of Proposition 9 (ii)): if `x < x'`,
every minimizer at `x` lies below every minimizer at `x'`. -/
theorem moreauArgmin_mono {lam : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam) {x x' y y' : ℝ}
    (hxx' : x < x') (hy : y ∈ moreauArgmin lam C x) (hy' : y' ∈ moreauArgmin lam C x') :
    y ≤ y' := by
  have h1 := hy y'
  have h2 := hy' y
  have h3 : ((x - y) ^ 2 + (x' - y') ^ 2) / (2 * lam) ≤
      ((x - y') ^ 2 + (x' - y) ^ 2) / (2 * lam) := by
    rw [add_div, add_div]
    linarith
  have h4 := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * lam)).1 h3
  by_contra hlt
  nlinarith [mul_pos (sub_pos.2 hxx') (sub_pos.2 (not_le.1 hlt))]

/-! ### Proposition 9 (i): coherence is preserved -/

/-- Chord slopes in `[a, b]`, as one-sided increment bounds: `a h ≤ C (x + h) - C x ≤ b h` for
`h > 0`. -/
private theorem chordSlope_mem_increment {a b : ℝ} {C : ℝ → ℝ}
    (hC : ∀ q s, s ≠ 0 → chordSlope C q s ∈ Icc a b) (x h : ℝ) (hh : 0 < h) :
    a * h ≤ C (x + h) - C x ∧ C (x + h) - C x ≤ b * h := by
  have h' := hC x h hh.ne'
  rw [chordSlope, charge, mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh] at h'
  exact h'

/-- A cost with chord slopes in `[a, b]` is `(|a| + |b|)`-Lipschitz, in the one-sided form
`C x - (|a| + |b|) |x - y| ≤ C y`. -/
private theorem chordSlope_mem_lower {a b : ℝ} {C : ℝ → ℝ}
    (hC : ∀ q s, s ≠ 0 → chordSlope C q s ∈ Icc a b) (x y : ℝ) :
    C x - (|a| + |b|) * |x - y| ≤ C y := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have h1 := (chordSlope_mem_increment hC y (x - y) (sub_pos.2 hyx)).2
    rw [show y + (x - y) = x by ring] at h1
    rw [abs_of_pos (sub_pos.2 hyx)]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self b) (sub_pos.2 hyx).le,
      mul_nonneg (abs_nonneg a) (sub_pos.2 hyx).le]
  · simp
  · have h1 := (chordSlope_mem_increment hC x (y - x) (sub_pos.2 hxy)).1
    rw [show x + (y - x) = y by ring] at h1
    rw [abs_of_neg (sub_neg.2 hxy)]
    nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le a) (sub_pos.2 hxy).le,
      mul_nonneg (abs_nonneg b) (sub_pos.2 hxy).le]

/-- A coherent cost meets the regularity hypotheses used for Proposition 9 (ii): if every chord
slope of `C` lies in `[a, b]`, then `C` is continuous and decays at most linearly,
`C 0 - (|a| + |b|) |y| ≤ C y`. -/
theorem moreau_hyp_of_chordSlope_mem {a b : ℝ} {C : ℝ → ℝ}
    (hC : ∀ q s, s ≠ 0 → chordSlope C q s ∈ Icc a b) :
    Continuous C ∧ ∀ y, C 0 - (|a| + |b|) * |y| ≤ C y := by
  have hlip : LipschitzWith (|a| + |b|).toNNReal C :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), abs_sub_le_iff]
      constructor
      · linarith [chordSlope_mem_lower hC x y]
      · have h := chordSlope_mem_lower hC y x
        rw [abs_sub_comm] at h
        linarith
  refine ⟨hlip.continuous, fun y => ?_⟩
  have h := chordSlope_mem_lower hC 0 y
  rwa [zero_sub, abs_neg] at h

/-- **Proposition 9** (the "min" is attained for a coherent maker): if `λ > 0` and every chord
slope of `C` lies in `[a, b]`, the minimum defining `e_λ C(x)` is attained at every `x`. -/
theorem moreauArgmin_nonempty_of_chordSlope_mem {lam a b : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hC : ∀ q s, s ≠ 0 → chordSlope C q s ∈ Icc a b) (x : ℝ) :
    (moreauArgmin lam C x).Nonempty :=
  moreauArgmin_nonempty hlam (moreau_hyp_of_chordSlope_mem hC).1
    (moreau_hyp_of_chordSlope_mem hC).2 x

/-- **Proposition 9 (i)** (coherence is preserved, lines 575-577 and 595-603): if every chord
slope of `C` lies in `[a, b]`, then for every depth `λ > 0` the Moreau envelope `e_λ C` is finite
everywhere and every chord slope of `e_λ C` lies in `[a, b]`. No differentiability is needed: the
proof is the paper's substitution `y = z + h`. -/
theorem moreau_chordSlope_mem {lam a b : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hC : ∀ q s, s ≠ 0 → chordSlope C q s ∈ Icc a b) :
    (∀ x, moreau lam C x = (moreauReal lam C x : EReal)) ∧
      ∀ q s, s ≠ 0 → chordSlope (moreauReal lam C) q s ∈ Icc a b := by
  have hstep := chordSlope_mem_increment hC
  have hlow := chordSlope_mem_lower hC
  have hbdd : ∀ x y, C x - lam * (|a| + |b|) ^ 2 / 2 ≤ C y + (x - y) ^ 2 / (2 * lam) := by
    intro x y
    have h1 := hlow x y
    have h2 : (|a| + |b|) * |x - y| - lam * (|a| + |b|) ^ 2 / 2 ≤ (x - y) ^ 2 / (2 * lam) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|x - y| - lam * (|a| + |b|)), sq_abs (x - y)]
    linarith
  have hfin : ∀ x, moreau lam C x ≠ ⊥ := fun x =>
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (coe_le_moreau_iff.2 (hbdd x))
  have hup : ∀ x h, 0 < h → moreauReal lam C (x + h) ≤ moreauReal lam C x + b * h := by
    intro x h hh
    have : moreauReal lam C (x + h) - b * h ≤ moreauReal lam C x := le_moreauReal fun z => by
      have h1 := moreauReal_le (hfin (x + h)) (z + h)
      have h2 := (hstep z h hh).2
      rw [show x + h - (z + h) = x - z by ring] at h1
      linarith
    linarith
  have hdown : ∀ x h, 0 < h → moreauReal lam C x + a * h ≤ moreauReal lam C (x + h) :=
    fun x h hh => le_moreauReal fun y => by
      have h1 := moreauReal_le (hfin x) (y - h)
      have h2 := (hstep (y - h) h hh).1
      rw [sub_add_cancel] at h2
      rw [show x - (y - h) = x + h - y by ring] at h1
      linarith
  refine ⟨fun x => (coe_moreauReal (hfin x)).symm, fun q s hs => ?_⟩
  rw [chordSlope, charge, mem_Icc]
  rcases hs.lt_or_gt with hneg | hpos
  · have h1 := hup (q + s) (-s) (neg_pos.2 hneg)
    have h2 := hdown (q + s) (-s) (neg_pos.2 hneg)
    rw [add_neg_cancel_right] at h1 h2
    rw [le_div_iff_of_neg hneg, div_le_iff_of_neg hneg]
    constructor <;> linarith
  · have h1 := hup q s hpos
    have h2 := hdown q s hpos
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith

/-- **Proposition 9 (i)**, no-arbitrage form ("adding depth reshapes a non-convex maker without
ever creating arbitrage, at any `λ`", lines 614-615): with finitely many outcomes, if the maker's
cost `C` is chord-coherent then the merged venue `e_λ C` is finite and chord-coherent at every
depth `λ > 0`, and therefore admits no sure-profit fill. -/
theorem moreau_chordCoherent [Finite Ω] [Nonempty Ω] {φ : Ω → ℝ} {lam : ℝ} {C : ℝ → ℝ}
    (hlam : 0 < lam) (hC : ChordCoherent φ C) :
    (∀ x, moreau lam C x = (moreauReal lam C x : EReal)) ∧
      ChordCoherent φ (moreauReal lam C) ∧ NoArbitrage φ (moreauReal lam C) 0 := by
  have hh := convexHull_range_eq_Icc φ
  have hC' : ∀ q s, s ≠ 0 → chordSlope C q s ∈ Icc (⨅ ω, φ ω) (⨆ ω, φ ω) := fun q s hs => by
    rw [← hh]
    exact hC q s hs
  have hcoh : ChordCoherent φ (moreauReal lam C) := fun q s hs => by
    rw [hh]
    exact (moreau_chordSlope_mem hlam hC').2 q s hs
  exact ⟨(moreau_chordSlope_mem hlam hC').1, hcoh, noArbitrage_iff_chordCoherent.2 hcoh⟩

/-! ### Proposition 9 (ii): the jump at a crossing -/

/-- The two-sided bound on the increments of a function `e` given by the values of
`y ↦ C y + (x - y)^2 / (2 λ)` at minimizers (proof of Proposition 9 (ii)): the minimizer `y₀` at
`x₀` bounds `e x - e x₀` above and the minimizer `Y x` at `x` bounds it below. -/
private theorem moreau_increment_bounds {lam : ℝ} {C e Y : ℝ → ℝ} {x₀ y₀ : ℝ}
    (hle : ∀ x y, e x ≤ C y + (x - y) ^ 2 / (2 * lam))
    (hY : ∀ x, e x = C (Y x) + (x - Y x) ^ 2 / (2 * lam))
    (h₀ : e x₀ = C y₀ + (x₀ - y₀) ^ 2 / (2 * lam)) (x : ℝ) :
    (x - x₀) * ((x + x₀ - 2 * Y x) / (2 * lam)) ≤ e x - e x₀ ∧
      e x - e x₀ ≤ (x - x₀) * ((x + x₀ - 2 * y₀) / (2 * lam)) := by
  constructor
  · have h1 := hle x₀ (Y x)
    have e1 : (x - Y x) ^ 2 / (2 * lam) - (x₀ - Y x) ^ 2 / (2 * lam) =
        (x - x₀) * ((x + x₀ - 2 * Y x) / (2 * lam)) := by ring
    rw [hY x]
    linarith
  · have h1 := hle x y₀
    have e1 : (x - y₀) ^ 2 / (2 * lam) - (x₀ - y₀) ^ 2 / (2 * lam) =
        (x - x₀) * ((x + x₀ - 2 * y₀) / (2 * lam)) := by ring
    rw [h₀]
    linarith

/-- The two slope bounds of `moreau_increment_bounds` both tend to `(x₀ - y₀) / λ` along any
filter that tends to `x₀` and along which the minimizers `Y x` tend to `y₀`. -/
private theorem moreau_slope_bounds_tendsto {lam : ℝ} (hlam : 0 < lam) {Y : ℝ → ℝ}
    {x₀ y₀ : ℝ} {F : Filter ℝ} (hid : Tendsto (fun x => x) F (𝓝 x₀))
    (hYt : Tendsto Y F (𝓝 y₀)) :
    Tendsto (fun x => (x + x₀ - 2 * y₀) / (2 * lam)) F (𝓝 ((x₀ - y₀) / lam)) ∧
      Tendsto (fun x => (x + x₀ - 2 * Y x) / (2 * lam)) F (𝓝 ((x₀ - y₀) / lam)) := by
  have e : (x₀ + x₀ - 2 * y₀) / (2 * lam) = (x₀ - y₀) / lam := by
    rw [div_eq_div_iff (by positivity) hlam.ne']
    ring
  refine ⟨?_, ?_⟩
  · have h := ((hid.add_const x₀).sub_const (2 * y₀)).div_const (2 * lam)
    rwa [e] at h
  · have h := ((hid.add_const x₀).sub (hYt.const_mul 2)).div_const (2 * lam)
    rwa [e] at h

/-- Right slopes of `e` at `x₀` (proof of Proposition 9 (ii)): if `e` is the minimum of
`y ↦ C y + (x - y)^2 / (2 λ)`, attained at `Y x`, and the minimizers `Y x` tend to `y₀` as `x`
decreases to `x₀`, then the right difference quotients of `e` at `x₀` tend to `(x₀ - y₀) / λ`. -/
private theorem moreau_tendsto_slope_nhdsGT {lam : ℝ} {C e Y : ℝ → ℝ} {x₀ y₀ : ℝ}
    (hlam : 0 < lam) (hle : ∀ x y, e x ≤ C y + (x - y) ^ 2 / (2 * lam))
    (hY : ∀ x, e x = C (Y x) + (x - Y x) ^ 2 / (2 * lam))
    (h₀ : e x₀ = C y₀ + (x₀ - y₀) ^ 2 / (2 * lam)) (hYt : Tendsto Y (𝓝[>] x₀) (𝓝 y₀)) :
    Tendsto (slope e x₀) (𝓝[>] x₀) (𝓝 ((x₀ - y₀) / lam)) := by
  obtain ⟨hA, hB⟩ := moreau_slope_bounds_tendsto hlam
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hYt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hB hA ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x₀ < x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hx)]
    linarith [(moreau_increment_bounds hle hY h₀ x).1]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x₀ < x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hx)]
    linarith [(moreau_increment_bounds hle hY h₀ x).2]

/-- Left slopes of `e` at `x₀`, the mirror image of `moreau_tendsto_slope_nhdsGT`. -/
private theorem moreau_tendsto_slope_nhdsLT {lam : ℝ} {C e Y : ℝ → ℝ} {x₀ y₀ : ℝ}
    (hlam : 0 < lam) (hle : ∀ x y, e x ≤ C y + (x - y) ^ 2 / (2 * lam))
    (hY : ∀ x, e x = C (Y x) + (x - Y x) ^ 2 / (2 * lam))
    (h₀ : e x₀ = C y₀ + (x₀ - y₀) ^ 2 / (2 * lam)) (hYt : Tendsto Y (𝓝[<] x₀) (𝓝 y₀)) :
    Tendsto (slope e x₀) (𝓝[<] x₀) (𝓝 ((x₀ - y₀) / lam)) := by
  obtain ⟨hA, hB⟩ := moreau_slope_bounds_tendsto hlam
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hYt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hB ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < x₀)
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.2 hx)]
    linarith [(moreau_increment_bounds hle hY h₀ x).2]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < x₀)
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.2 hx)]
    linarith [(moreau_increment_bounds hle hY h₀ x).1]

/-- A limit of minimizers is a minimizer: if `Y x` minimizes the objective at `x` and `Y x → y₀`
as `x → x₀` along a nontrivial filter, then `y₀` minimizes it at `x₀` (`C` continuous). -/
private theorem mem_moreauArgmin_of_tendsto {lam : ℝ} {C Y : ℝ → ℝ} (hC : Continuous C)
    {x₀ y₀ : ℝ} {F : Filter ℝ} [F.NeBot] (hid : Tendsto (fun x => x) F (𝓝 x₀))
    (hYt : Tendsto Y F (𝓝 y₀)) (hY : ∀ x, Y x ∈ moreauArgmin lam C x) :
    y₀ ∈ moreauArgmin lam C x₀ := by
  intro z
  have h1 : Tendsto (fun x => C (Y x) + (x - Y x) ^ 2 / (2 * lam)) F
      (𝓝 (C y₀ + (x₀ - y₀) ^ 2 / (2 * lam))) :=
    ((hC.tendsto y₀).comp hYt).add (((hid.sub hYt).pow 2).div_const _)
  have h2 : Tendsto (fun x => C z + (x - z) ^ 2 / (2 * lam)) F
      (𝓝 (C z + (x₀ - z) ^ 2 / (2 * lam))) :=
    tendsto_const_nhds.add (((hid.sub_const z).pow 2).div_const _)
  exact le_of_tendsto_of_tendsto' h1 h2 fun x => hY x z

/-- A monotone selection of minimizers exists (proof of Proposition 9 (ii)). -/
private theorem exists_monotone_moreauArgmin {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hC : Continuous C) (hk : ∀ y, k - L * |y| ≤ C y) :
    ∃ Y : ℝ → ℝ, Monotone Y ∧ ∀ x, Y x ∈ moreauArgmin lam C x := by
  choose Y hY using fun x => moreauArgmin_nonempty hlam hC hk x
  refine ⟨Y, fun x x' hxx' => ?_, hY⟩
  rcases hxx'.lt_or_eq with h | rfl
  · exact moreauArgmin_mono hlam h (hY x) (hY x')
  · exact le_rfl

/-- **Proposition 9 (ii)**, right derivative (lines 577-581 and 603-606): let `λ > 0` and let `C`
be continuous with at most linear decay, `k - L |y| ≤ C y`. At every `x₀` the set `M(x₀)` of
competing minimizers has a greatest element, and the right derivative of the Moreau envelope at
`x₀` is the slope `(x₀ - max M(x₀)) / λ` of the branch through the largest minimizer. -/
theorem moreau_hasDerivWithinAt_Ici {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hC : Continuous C) (hk : ∀ y, k - L * |y| ≤ C y) (x₀ : ℝ) :
    IsGreatest (moreauArgmin lam C x₀) (sSup (moreauArgmin lam C x₀)) ∧
      HasDerivWithinAt (moreauReal lam C) ((x₀ - sSup (moreauArgmin lam C x₀)) / lam)
        (Ici x₀) x₀ := by
  obtain ⟨Y, hmono, hY⟩ := exists_monotone_moreauArgmin hlam hC hk
  have hlim : Tendsto Y (𝓝[>] x₀) (𝓝 (sInf (Y '' Ioi x₀))) := hmono.tendsto_nhdsGT x₀
  have hmem := mem_moreauArgmin_of_tendsto hC
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hlim hY
  have hgreat : IsGreatest (moreauArgmin lam C x₀) (sInf (Y '' Ioi x₀)) := by
    refine ⟨hmem, fun y hy => le_csInf ⟨Y (x₀ + 1), x₀ + 1, mem_Ioi.2 (lt_add_one x₀), rfl⟩ ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact moreauArgmin_mono hlam hx hy (hY x)
  have hfin : ∀ x, moreau lam C x ≠ ⊥ := fun x => by
    rw [moreau_eq_coe_iff_mem_moreauArgmin.2 (hY x)]
    exact EReal.coe_ne_bot _
  rw [hgreat.csSup_eq]
  refine ⟨hgreat, ?_⟩
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x₀)]
  exact moreau_tendsto_slope_nhdsGT hlam (fun x y => moreauReal_le (hfin x) y)
    (fun x => moreauReal_eq_of_mem (hY x)) (moreauReal_eq_of_mem hmem) hlim

/-- **Proposition 9 (ii)**, left derivative (lines 577-581 and 603-606): under the hypotheses of
`moreau_hasDerivWithinAt_Ici`, the set `M(x₀)` of competing minimizers has a least element, and
the left derivative of the Moreau envelope at `x₀` is the slope `(x₀ - min M(x₀)) / λ` of the
branch through the smallest minimizer. -/
theorem moreau_hasDerivWithinAt_Iic {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hC : Continuous C) (hk : ∀ y, k - L * |y| ≤ C y) (x₀ : ℝ) :
    IsLeast (moreauArgmin lam C x₀) (sInf (moreauArgmin lam C x₀)) ∧
      HasDerivWithinAt (moreauReal lam C) ((x₀ - sInf (moreauArgmin lam C x₀)) / lam)
        (Iic x₀) x₀ := by
  obtain ⟨Y, hmono, hY⟩ := exists_monotone_moreauArgmin hlam hC hk
  have hlim : Tendsto Y (𝓝[<] x₀) (𝓝 (sSup (Y '' Iio x₀))) := hmono.tendsto_nhdsLT x₀
  have hmem := mem_moreauArgmin_of_tendsto hC
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hlim hY
  have hleast : IsLeast (moreauArgmin lam C x₀) (sSup (Y '' Iio x₀)) := by
    refine ⟨hmem, fun y hy => csSup_le ⟨Y (x₀ - 1), x₀ - 1, mem_Iio.2 (sub_one_lt x₀), rfl⟩ ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact moreauArgmin_mono hlam hx (hY x) hy
  have hfin : ∀ x, moreau lam C x ≠ ⊥ := fun x => by
    rw [moreau_eq_coe_iff_mem_moreauArgmin.2 (hY x)]
    exact EReal.coe_ne_bot _
  rw [hleast.csInf_eq]
  refine ⟨hleast, ?_⟩
  rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x₀)]
  exact moreau_tendsto_slope_nhdsLT hlam (fun x y => moreauReal_le (hfin x) y)
    (fun x => moreauReal_eq_of_mem (hY x)) (moreauReal_eq_of_mem hmem) hlim

/-- **Proposition 9 (ii)** (the jump at a crossing, lines 577-581 and 603-606): under the
hypotheses of `moreau_hasDerivWithinAt_Ici`, the downward jump in marginal price at `x₀`, the left
derivative of the Moreau envelope minus its right derivative, is the separation
`max M(x₀) - min M(x₀)` of the competing minimizers divided by `λ`. -/
theorem moreau_jump_eq {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam) (hC : Continuous C)
    (hk : ∀ y, k - L * |y| ≤ C y) (x₀ : ℝ) :
    derivWithin (moreauReal lam C) (Iic x₀) x₀ - derivWithin (moreauReal lam C) (Ici x₀) x₀ =
      (sSup (moreauArgmin lam C x₀) - sInf (moreauArgmin lam C x₀)) / lam := by
  rw [(moreau_hasDerivWithinAt_Iic hlam hC hk x₀).2.derivWithin (uniqueDiffWithinAt_Iic x₀),
    (moreau_hasDerivWithinAt_Ici hlam hC hk x₀).2.derivWithin (uniqueDiffWithinAt_Ici x₀)]
  ring

/-- **Proposition 9 (ii)** for a coherent maker (lines 577-581): if `λ > 0` and every chord slope
of `C` lies in `[a, b]`, the competing minimizers at `x₀` have a largest and a smallest element,
and the downward jump in marginal price at `x₀` is their separation divided by `λ`. -/
theorem moreau_jump_eq_of_chordSlope_mem {lam a b : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hC : ∀ q s, s ≠ 0 → chordSlope C q s ∈ Icc a b) (x₀ : ℝ) :
    IsGreatest (moreauArgmin lam C x₀) (sSup (moreauArgmin lam C x₀)) ∧
      IsLeast (moreauArgmin lam C x₀) (sInf (moreauArgmin lam C x₀)) ∧
      derivWithin (moreauReal lam C) (Iic x₀) x₀ - derivWithin (moreauReal lam C) (Ici x₀) x₀ =
        (sSup (moreauArgmin lam C x₀) - sInf (moreauArgmin lam C x₀)) / lam :=
  ⟨(moreau_hasDerivWithinAt_Ici hlam (moreau_hyp_of_chordSlope_mem hC).1
      (moreau_hyp_of_chordSlope_mem hC).2 x₀).1,
    (moreau_hasDerivWithinAt_Iic hlam (moreau_hyp_of_chordSlope_mem hC).1
      (moreau_hyp_of_chordSlope_mem hC).2 x₀).1,
    moreau_jump_eq hlam (moreau_hyp_of_chordSlope_mem hC).1 (moreau_hyp_of_chordSlope_mem hC).2 x₀⟩

/-- **Proposition 9 (ii)** at a crossing with two competing minimizers (lines 577-580 and
603-606): if the minimizers at `x₀` are exactly `y₁ < y₂`, the branch slopes `(x₀ - y₁) / λ` and
`(x₀ - y₂) / λ` are the left and right derivatives of the Moreau envelope, and the downward jump in
marginal price is exactly `(y₂ - y₁) / λ > 0`. -/
theorem moreau_jump_eq_of_moreauArgmin_eq_pair {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hC : Continuous C) (hk : ∀ y, k - L * |y| ≤ C y) {x₀ y₁ y₂ : ℝ} (h12 : y₁ < y₂)
    (hM : moreauArgmin lam C x₀ = {y₁, y₂}) :
    HasDerivWithinAt (moreauReal lam C) ((x₀ - y₁) / lam) (Iic x₀) x₀ ∧
      HasDerivWithinAt (moreauReal lam C) ((x₀ - y₂) / lam) (Ici x₀) x₀ ∧
      derivWithin (moreauReal lam C) (Iic x₀) x₀ - derivWithin (moreauReal lam C) (Ici x₀) x₀ =
        (y₂ - y₁) / lam ∧
      0 < derivWithin (moreauReal lam C) (Iic x₀) x₀ -
        derivWithin (moreauReal lam C) (Ici x₀) x₀ := by
  have hsup : sSup (moreauArgmin lam C x₀) = y₂ := by
    rw [hM, sSup_pair, max_eq_right h12.le]
  have hinf : sInf (moreauArgmin lam C x₀) = y₁ := by
    rw [hM, sInf_pair, min_eq_left h12.le]
  have hl := (moreau_hasDerivWithinAt_Iic hlam hC hk x₀).2
  have hr := (moreau_hasDerivWithinAt_Ici hlam hC hk x₀).2
  rw [hinf] at hl
  rw [hsup] at hr
  have hjump := moreau_jump_eq hlam hC hk x₀
  rw [hsup, hinf] at hjump
  exact ⟨hl, hr, hjump, hjump ▸ div_pos (sub_pos.2 h12) hlam⟩

/-- **Proposition 9 (ii)**, the bound (lines 580-581): if all competing minimizers at `x₀` lie in
an interval `[u, u + D]` of diameter `D`, the downward jump in marginal price is at most
`D / λ`. -/
theorem moreau_jump_le {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam) (hC : Continuous C)
    (hk : ∀ y, k - L * |y| ≤ C y) {x₀ u D : ℝ} (hD : moreauArgmin lam C x₀ ⊆ Icc u (u + D)) :
    derivWithin (moreauReal lam C) (Iic x₀) x₀ - derivWithin (moreauReal lam C) (Ici x₀) x₀ ≤
      D / lam := by
  rw [moreau_jump_eq hlam hC hk x₀]
  have h1 := (hD (moreau_hasDerivWithinAt_Ici hlam hC hk x₀).1.1).2
  have h2 := (hD (moreau_hasDerivWithinAt_Iic hlam hC hk x₀).1.1).1
  exact div_le_div_of_nonneg_right (by linarith) hlam.le

/-- The jump of Proposition 9 (ii) is downward: under the hypotheses of
`moreau_hasDerivWithinAt_Ici`, the left marginal price at `x₀` is at least the right one. -/
theorem moreau_jump_nonneg {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam) (hC : Continuous C)
    (hk : ∀ y, k - L * |y| ≤ C y) (x₀ : ℝ) :
    0 ≤ derivWithin (moreauReal lam C) (Iic x₀) x₀ -
      derivWithin (moreauReal lam C) (Ici x₀) x₀ := by
  rw [moreau_jump_eq hlam hC hk x₀]
  have hg := (moreau_hasDerivWithinAt_Ici hlam hC hk x₀).1
  have hl := (moreau_hasDerivWithinAt_Iic hlam hC hk x₀).1
  exact div_nonneg (sub_nonneg.2 (hl.2 hg.1)) hlam.le

/-- The jump of Proposition 9 (ii) is positive exactly at a crossing, where two distinct
minimizing branches coexist; elsewhere the minimizer `ŷ` is unique and the Moreau envelope is
differentiable with derivative `(x₀ - ŷ) / λ` (`moreau_hasDerivAt_of_moreauArgmin_eq`). -/
theorem moreau_jump_pos_iff {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam) (hC : Continuous C)
    (hk : ∀ y, k - L * |y| ≤ C y) (x₀ : ℝ) :
    0 < derivWithin (moreauReal lam C) (Iic x₀) x₀ -
        derivWithin (moreauReal lam C) (Ici x₀) x₀ ↔
      ∃ y₁ ∈ moreauArgmin lam C x₀, ∃ y₂ ∈ moreauArgmin lam C x₀, y₁ ≠ y₂ := by
  rw [moreau_jump_eq hlam hC hk x₀, div_pos_iff_of_pos_right hlam, sub_pos]
  have hg := (moreau_hasDerivWithinAt_Ici hlam hC hk x₀).1
  have hl := (moreau_hasDerivWithinAt_Iic hlam hC hk x₀).1
  constructor
  · intro h
    exact ⟨_, hl.1, _, hg.1, h.ne⟩
  · rintro ⟨y₁, hy₁, y₂, hy₂, hne⟩
    rcases hne.lt_or_gt with h | h
    · exact (hl.2 hy₁).trans_lt (h.trans_le (hg.2 hy₂))
    · exact (hl.2 hy₂).trans_lt (h.trans_le (hg.2 hy₁))

/-- Away from crossings the envelope theorem holds (proof of Proposition 9, "the branch slopes
are `(x₀ - y_i^*) / λ`"): if the minimizer at `x₀` is unique, `M(x₀) = {ŷ}`, the Moreau envelope
is differentiable at `x₀` with marginal price `(x₀ - ŷ) / λ`. -/
theorem moreau_hasDerivAt_of_moreauArgmin_eq {lam k L : ℝ} {C : ℝ → ℝ} (hlam : 0 < lam)
    (hC : Continuous C) (hk : ∀ y, k - L * |y| ≤ C y) {x₀ y₀ : ℝ}
    (hM : moreauArgmin lam C x₀ = {y₀}) :
    HasDerivAt (moreauReal lam C) ((x₀ - y₀) / lam) x₀ := by
  have hl := (moreau_hasDerivWithinAt_Iic hlam hC hk x₀).2
  have hr := (moreau_hasDerivWithinAt_Ici hlam hC hk x₀).2
  rw [hM, csInf_singleton] at hl
  rw [hM, csSup_singleton] at hr
  have h := hl.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h

/-! ### Proposition 9 (iii): the symmetric double well -/

/-- The double well `α min (|y - c|, |y + c|)` lies above `α ||y| - c|` (`α, c ≥ 0`). -/
private theorem doubleWell_ge_abs {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) (y : ℝ) :
    α * |(|y| - c)| ≤ α * min |y - c| |y + c| := by
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hα
  · simpa [abs_of_nonneg hc] using abs_abs_sub_abs_le_abs_sub y c
  · simpa [abs_of_nonneg hc] using abs_abs_sub_abs_le_abs_sub y (-c)

/-- Between the wells, `|y| ≤ c`, the double well is `α (c - |y|)`. -/
private theorem min_abs_sub_abs_add_of_abs_le {c y : ℝ} (h : |y| ≤ c) :
    min |y - c| |y + c| = c - |y| := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonpos (by linarith : y - c ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ y + c), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos hy, abs_of_nonpos (by linarith : y - c ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ y + c), min_eq_right (by linarith)]
    ring

/-- The double well is continuous. -/
private theorem continuous_doubleWell (α c : ℝ) :
    Continuous fun y : ℝ => α * min |y - c| |y + c| :=
  continuous_const.mul ((continuous_id.sub continuous_const).abs.min
    (continuous_id.add continuous_const).abs)

/-- The double well is nonnegative, so it satisfies the decay hypothesis of
Proposition 9 (ii) with `k = L = 0`. -/
private theorem doubleWell_nonneg {α c : ℝ} (hα : 0 ≤ α) (y : ℝ) :
    0 - 0 * |y| ≤ α * min |y - c| |y + c| := by
  rw [zero_mul, sub_zero]
  exact mul_nonneg hα (le_min (abs_nonneg _) (abs_nonneg _))

/-- Lower bound for the double-well objective at `x = 0` (proof of Proposition 9 (iii), shallow
co-quoter). -/
private theorem doubleWell_obj_ge_shallow {α c lam : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c)
    (hlam : 0 < lam) (y : ℝ) :
    α * c - lam * α ^ 2 / 2 + (|y| - lam * α) ^ 2 / (2 * lam) ≤
      α * min |y - c| |y + c| + (0 - y) ^ 2 / (2 * lam) := by
  have h1 := doubleWell_ge_abs hα hc y
  have h2 : α * (c - |y|) ≤ α * |(|y| - c)| :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_sub_comm _ _).le) hα
  have h3 : (0 - y) ^ 2 = |y| ^ 2 := by rw [zero_sub, neg_sq, sq_abs]
  have e : α * c - lam * α ^ 2 / 2 + (|y| - lam * α) ^ 2 / (2 * lam) =
      α * (c - |y|) + |y| ^ 2 / (2 * lam) := by
    field_simp
    ring
  rw [h3, e]
  linarith

/-- The inequality behind the deep case of Proposition 9 (iii): for `0 ≤ t` and `0 ≤ c ≤ λ α`,
`c^2 ≤ 2 λ α |t - c| + t^2`, with equality only at `t = c`. -/
private theorem doubleWell_deep_aux {α c lam t : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) (hα : 0 ≤ α)
    (hdeep : c ≤ lam * α) (ht : 0 ≤ t) :
    c ^ 2 ≤ 2 * lam * (α * |t - c|) + t ^ 2 ∧
      (2 * lam * (α * |t - c|) + t ^ 2 ≤ c ^ 2 → t = c) := by
  rcases le_or_gt c t with htc | htc
  · rw [abs_of_nonneg (sub_nonneg.2 htc)]
    have h0 : 0 ≤ 2 * lam * (α * (t - c)) := by
      have := mul_nonneg hα (sub_nonneg.2 htc)
      positivity
    refine ⟨by nlinarith, fun h => le_antisymm ?_ htc⟩
    nlinarith
  · rw [abs_of_neg (sub_neg.2 htc)]
    have h1 := mul_le_mul_of_nonneg_right hdeep (sub_pos.2 htc).le
    have h2 := mul_pos (sub_pos.2 htc) (sub_pos.2 htc)
    refine ⟨by nlinarith, fun h => ?_⟩
    exfalso
    nlinarith

/-- Lower bound for the double-well objective at `x = 0` (proof of Proposition 9 (iii), deep
co-quoter): the minimum value is `c^2 / (2 λ)`, attained only at `|y| = c`. -/
private theorem doubleWell_obj_ge_deep {α c lam : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) (hlam : 0 < lam)
    (hdeep : c ≤ lam * α) (y : ℝ) :
    c ^ 2 / (2 * lam) ≤ α * min |y - c| |y + c| + (0 - y) ^ 2 / (2 * lam) ∧
      (α * min |y - c| |y + c| + (0 - y) ^ 2 / (2 * lam) ≤ c ^ 2 / (2 * lam) → |y| = c) := by
  have h1 := doubleWell_ge_abs hα hc y
  have h3 : (0 - y) ^ 2 = |y| ^ 2 := by rw [zero_sub, neg_sq, sq_abs]
  obtain ⟨hP, hQ⟩ := doubleWell_deep_aux hc hlam hα hdeep (abs_nonneg y)
  have h2l : (0 : ℝ) < 2 * lam := by positivity
  have hid : α * |(|y| - c)| + |y| ^ 2 / (2 * lam) =
      (2 * lam * (α * |(|y| - c)|) + |y| ^ 2) / (2 * lam) := by
    rw [add_div, mul_div_cancel_left₀ _ h2l.ne']
  rw [h3]
  constructor
  · calc c ^ 2 / (2 * lam) ≤ α * |(|y| - c)| + |y| ^ 2 / (2 * lam) := by
          rw [hid]
          exact div_le_div_of_nonneg_right hP h2l.le
      _ ≤ _ := by linarith
  · intro h
    apply hQ
    rw [← div_le_div_iff_of_pos_right h2l, ← hid]
    linarith

/-- **Proposition 9 (iii)**, shallow co-quoter (lines 582-585 and 609-612, and the value
`e_λ C(0) = α c - λ α^2 / 2` of lines 617-619): for the symmetric double well
`C y = α min (|y - c|, |y + c|)` with `α, c > 0` and depth `λ > 0` with `λ α < c`, the competing
minimizers at the midpoint `x = 0` are exactly `±λ α`, and `e_λ C(0) = α c - λ α^2 / 2`. -/
theorem doubleWell_moreauArgmin_zero_of_lt {α c lam : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hlam : 0 < lam) (hshallow : lam * α < c) :
    moreauArgmin lam (fun y => α * min |y - c| |y + c|) 0 = {-(lam * α), lam * α} ∧
      moreau lam (fun y => α * min |y - c| |y + c|) 0 =
        ((α * c - lam * α ^ 2 / 2 : ℝ) : EReal) := by
  have h2l : (0 : ℝ) < 2 * lam := by positivity
  have hval : ∀ y, |y| = lam * α →
      α * min |y - c| |y + c| + (0 - y) ^ 2 / (2 * lam) = α * c - lam * α ^ 2 / 2 := by
    intro y hy
    have hle : |y| ≤ c := hy ▸ hshallow.le
    rw [min_abs_sub_abs_add_of_abs_le hle, show (0 - y) ^ 2 = |y| ^ 2 by
      rw [zero_sub, neg_sq, sq_abs], hy]
    field_simp
    ring
  have hlow := doubleWell_obj_ge_shallow hα.le hc.le hlam
  have hmem : ∀ y, y ∈ moreauArgmin lam (fun y => α * min |y - c| |y + c|) 0 ↔
      |y| = lam * α := by
    intro y
    constructor
    · intro hy
      have h1 := hy (lam * α)
      rw [hval (lam * α) (abs_of_pos (by positivity))] at h1
      have h2 := hlow y
      have h3 : (|y| - lam * α) ^ 2 ≤ 0 := by
        have h4 : (|y| - lam * α) ^ 2 / (2 * lam) ≤ 0 := by linarith
        have h5 := (div_le_iff₀ h2l).1 h4
        linarith
      have h6 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))
      linarith
    · intro hy z
      rw [hval y hy]
      have h1 := hlow z
      have h2 : 0 ≤ (|z| - lam * α) ^ 2 / (2 * lam) := by positivity
      linarith
  have hpos : (0 : ℝ) ≤ lam * α := by positivity
  refine ⟨?_, ?_⟩
  · ext y
    rw [hmem, abs_eq hpos, mem_insert_iff, mem_singleton_iff, or_comm]
  · rw [moreau_eq_coe_iff_mem_moreauArgmin.2 ((hmem (lam * α)).2 (abs_of_nonneg hpos)),
      hval (lam * α) (abs_of_nonneg hpos)]

/-- **Proposition 9 (iii)**, deep co-quoter (lines 582-587 and 609-612, and the value
`e_λ C(0) = c^2 / (2 λ)` of lines 617-619): for the symmetric double well with `α, c > 0` and
depth `λ > 0` with `c ≤ λ α`, the competing minimizers at `x = 0` are the wells `±c`, and
`e_λ C(0) = c^2 / (2 λ)`. -/
theorem doubleWell_moreauArgmin_zero_of_le {α c lam : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hlam : 0 < lam) (hdeep : c ≤ lam * α) :
    moreauArgmin lam (fun y => α * min |y - c| |y + c|) 0 = {-c, c} ∧
      moreau lam (fun y => α * min |y - c| |y + c|) 0 = ((c ^ 2 / (2 * lam) : ℝ) : EReal) := by
  have hval : ∀ y, |y| = c →
      α * min |y - c| |y + c| + (0 - y) ^ 2 / (2 * lam) = c ^ 2 / (2 * lam) := by
    intro y hy
    rw [min_abs_sub_abs_add_of_abs_le hy.le, show (0 - y) ^ 2 = |y| ^ 2 by
      rw [zero_sub, neg_sq, sq_abs], hy, sub_self, mul_zero, zero_add]
  have hlow := doubleWell_obj_ge_deep hα.le hc.le hlam hdeep
  have hmem : ∀ y, y ∈ moreauArgmin lam (fun y => α * min |y - c| |y + c|) 0 ↔ |y| = c := by
    intro y
    constructor
    · intro hy
      have h1 := hy c
      rw [hval c (abs_of_pos hc)] at h1
      exact (hlow y).2 h1
    · intro hy z
      rw [hval y hy]
      exact (hlow z).1
  refine ⟨?_, ?_⟩
  · ext y
    rw [hmem, abs_eq hc.le, mem_insert_iff, mem_singleton_iff, or_comm]
  · rw [moreau_eq_coe_iff_mem_moreauArgmin.2 ((hmem c).2 (abs_of_pos hc)),
      hval c (abs_of_pos hc)]

/-- **Proposition 9 (iii)** (the jump of the double well, lines 581-587 and 609-612): for the
symmetric double well `C y = α min (|y - c|, |y + c|)` with `α, c > 0`, the left and right
marginal prices of `e_λ C` at `x = 0` are `α` and `-α` while `λ α < c`, so the jump is `2 α`,
constant in the depth; once `c ≤ λ α` (the co-quoter reaches across the wells) they are `c / λ`
and `-c / λ`, and the jump is `2 c / λ`. The paper's `α < 1` is not needed here. -/
theorem doubleWell_moreau_jump {α c lam : ℝ} (hα : 0 < α) (hc : 0 < c) (hlam : 0 < lam) :
    (lam * α < c →
      HasDerivWithinAt (moreauReal lam fun y => α * min |y - c| |y + c|) α (Iic 0) 0 ∧
      HasDerivWithinAt (moreauReal lam fun y => α * min |y - c| |y + c|) (-α) (Ici 0) 0 ∧
      derivWithin (moreauReal lam fun y => α * min |y - c| |y + c|) (Iic 0) 0 -
        derivWithin (moreauReal lam fun y => α * min |y - c| |y + c|) (Ici 0) 0 = 2 * α) ∧
    (c ≤ lam * α →
      HasDerivWithinAt (moreauReal lam fun y => α * min |y - c| |y + c|) (c / lam) (Iic 0) 0 ∧
      HasDerivWithinAt (moreauReal lam fun y => α * min |y - c| |y + c|) (-c / lam) (Ici 0) 0 ∧
      derivWithin (moreauReal lam fun y => α * min |y - c| |y + c|) (Iic 0) 0 -
        derivWithin (moreauReal lam fun y => α * min |y - c| |y + c|) (Ici 0) 0 =
          2 * c / lam) := by
  have hcont := continuous_doubleWell α c
  have hk := doubleWell_nonneg (c := c) hα.le
  constructor
  · intro hshallow
    have hlt : -(lam * α) < lam * α := by
      have : 0 < lam * α := by positivity
      linarith
    obtain ⟨hl, hr, hj, -⟩ := moreau_jump_eq_of_moreauArgmin_eq_pair hlam hcont hk hlt
      (doubleWell_moreauArgmin_zero_of_lt hα hc hlam hshallow).1
    refine ⟨hl.congr_deriv ?_, hr.congr_deriv ?_, hj.trans ?_⟩ <;> field_simp <;> ring
  · intro hdeep
    have hlt : -c < c := by linarith
    obtain ⟨hl, hr, hj, -⟩ := moreau_jump_eq_of_moreauArgmin_eq_pair hlam hcont hk hlt
      (doubleWell_moreauArgmin_zero_of_le hα hc hlam hdeep).1
    refine ⟨hl.congr_deriv ?_, hr.congr_deriv ?_, hj.trans ?_⟩ <;> ring

/-- The double well's Moreau envelope at the wells and its sign (lines 616-620): for `α ≥ 0`
and `λ > 0`, `e_λ C` is finite and nonnegative everywhere and vanishes at the wells `±c`. -/
theorem doubleWell_moreau_wells {α c lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) :
    (∀ x, moreau lam (fun y => α * min |y - c| |y + c|) x =
      (moreauReal lam (fun y => α * min |y - c| |y + c|) x : EReal)) ∧
    (∀ x, 0 ≤ moreauReal lam (fun y => α * min |y - c| |y + c|) x) ∧
    moreauReal lam (fun y => α * min |y - c| |y + c|) c = 0 ∧
    moreauReal lam (fun y => α * min |y - c| |y + c|) (-c) = 0 := by
  have hk := doubleWell_nonneg (c := c) hα
  have hobj : ∀ x y, 0 ≤ α * min |y - c| |y + c| + (x - y) ^ 2 / (2 * lam) := fun x y => by
    have h := hk y
    rw [zero_mul, sub_zero] at h
    exact add_nonneg h (by positivity)
  have hval_c : α * min |c - c| |c + c| + (c - c) ^ 2 / (2 * lam) = 0 := by
    rw [sub_self, abs_zero, min_eq_left (abs_nonneg _)]
    ring
  have hval_mc : α * min |-c - c| |-c + c| + (-c - -c) ^ 2 / (2 * lam) = 0 := by
    rw [neg_add_cancel, abs_zero, min_eq_right (abs_nonneg _), sub_self]
    ring
  have hmem_c : c ∈ moreauArgmin lam (fun y => α * min |y - c| |y + c|) c := fun z => by
    beta_reduce
    rw [hval_c]
    exact hobj c z
  have hmem_mc : -c ∈ moreauArgmin lam (fun y => α * min |y - c| |y + c|) (-c) := fun z => by
    beta_reduce
    rw [hval_mc]
    exact hobj (-c) z
  refine ⟨fun x => (coe_moreauReal_of_continuous hlam (continuous_doubleWell α c) hk x).symm,
    fun x => le_moreauReal (hobj x), ?_, ?_⟩
  · rw [moreauReal_eq_of_mem hmem_c]
    exact hval_c
  · rw [moreauReal_eq_of_mem hmem_mc]
    exact hval_mc

/-- The double well's Moreau envelope at the midpoint (lines 617-620): for `α, c, λ > 0`,
`e_λ C(0) = α c - λ α^2 / 2` while `λ α < c` and `c^2 / (2 λ)` once `c ≤ λ α`; in both regimes
`e_λ C(0) > 0`, strictly positive at every finite depth. -/
theorem doubleWell_moreauReal_zero {α c lam : ℝ} (hα : 0 < α) (hc : 0 < c) (hlam : 0 < lam) :
    (lam * α < c →
      moreauReal lam (fun y => α * min |y - c| |y + c|) 0 = α * c - lam * α ^ 2 / 2) ∧
    (c ≤ lam * α → moreauReal lam (fun y => α * min |y - c| |y + c|) 0 = c ^ 2 / (2 * lam)) ∧
    0 < moreauReal lam (fun y => α * min |y - c| |y + c|) 0 := by
  have hs : lam * α < c →
      moreauReal lam (fun y => α * min |y - c| |y + c|) 0 = α * c - lam * α ^ 2 / 2 :=
    fun h => by rw [moreauReal, (doubleWell_moreauArgmin_zero_of_lt hα hc hlam h).2,
      EReal.toReal_coe]
  have hd : c ≤ lam * α →
      moreauReal lam (fun y => α * min |y - c| |y + c|) 0 = c ^ 2 / (2 * lam) :=
    fun h => by rw [moreauReal, (doubleWell_moreauArgmin_zero_of_le hα hc hlam h).2,
      EReal.toReal_coe]
  refine ⟨hs, hd, ?_⟩
  rcases lt_or_ge (lam * α) c with h | h
  · rw [hs h]
    nlinarith [mul_lt_mul_of_pos_left h hα]
  · rw [hd h]
    positivity

/-- **Depth does not fill the excluded range** (lines 615-623): for the double well with
`α, c, λ > 0`, `e = e_λ C` is nonnegative and vanishes at `±c`, so its lower convex envelope is
`0` at the midpoint while `e 0 > 0`. The midpoint stays strictly off the contact set at every
depth, and the gap there is `e 0`, which is `c^2 / (2 λ)` (decaying like `1 / λ`) once
`λ ≥ c / α`. -/
theorem doubleWell_moreau_off_contact {α c lam : ℝ} (hα : 0 < α) (hc : 0 < c) (hlam : 0 < lam) :
    envelope (moreauReal lam fun y => α * min |y - c| |y + c|) 0 = 0 ∧
      0 ∉ contactSet (moreauReal lam fun y => α * min |y - c| |y + c|) ∧
      gap (moreauReal lam fun y => α * min |y - c| |y + c|) 0 =
        moreauReal lam (fun y => α * min |y - c| |y + c|) 0 ∧
      (c ≤ lam * α →
        gap (moreauReal lam fun y => α * min |y - c| |y + c|) 0 = c ^ 2 / (2 * lam)) := by
  obtain ⟨-, hnonneg, hwc, hwmc⟩ := doubleWell_moreau_wells hα.le hlam
  obtain ⟨-, hd, hpos⟩ := doubleWell_moreauReal_zero hα hc hlam
  set e := moreauReal lam fun y => α * min |y - c| |y + c| with he
  have hmin : ∀ y, 0 * y + 0 ≤ e y := fun y => by simpa using hnonneg y
  have hA : HasAffineMinorant e := ⟨0, 0, hmin⟩
  have h0 : 0 ≤ envelope e 0 := by simpa using affine_le_envelope hmin 0
  have hc1 : envelope e c ≤ 0 := (envelope_le hA c).trans hwc.le
  have hc2 : envelope e (-c) ≤ 0 := (envelope_le hA (-c)).trans hwmc.le
  have hmid := (convexOn_envelope hA).2 (mem_univ (-c)) (mem_univ c)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * -c + 1 / 2 * c = 0 by ring] at hmid
  have henv : envelope e 0 = 0 := le_antisymm (by linarith) h0
  have hgap : gap e 0 = e 0 := by rw [gap, henv, sub_zero]
  refine ⟨henv, ?_, hgap, fun h => hgap.trans (hd h)⟩
  rw [mem_contactSet_iff_gap_eq_zero hA, hgap]
  exact hpos.ne'

/-- **Depth does not restore convexity** (lines 625-627): for the double well with `α, c, λ > 0`,
the Moreau envelope `e_λ C` is not convex at any depth. -/
theorem doubleWell_moreau_not_convexOn {α c lam : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hlam : 0 < lam) :
    ¬ ConvexOn ℝ univ (moreauReal lam fun y => α * min |y - c| |y + c|) := by
  intro hconv
  obtain ⟨-, -, hwc, hwmc⟩ := doubleWell_moreau_wells hα.le hlam
  have hpos := (doubleWell_moreauReal_zero hα hc hlam).2.2
  have hmid := hconv.2 (mem_univ (-c)) (mem_univ c)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * -c + 1 / 2 * c = 0 by ring, hwc, hwmc] at hmid
  linarith

/-- The double well's chord slopes lie in `[-α, α]` (`α ≥ 0`): it is `α`-Lipschitz. -/
private theorem doubleWell_chordSlope_mem {α c : ℝ} (hα : 0 ≤ α) (q s : ℝ) (hs : s ≠ 0) :
    chordSlope (fun y => α * min |y - c| |y + c|) q s ∈ Icc (-α) α := by
  have h : |(α * min |q + s - c| |q + s + c| - α * min |q - c| |q + c|)| ≤ α * |s| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hα]
    refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)) hα
    · have h1 := abs_abs_sub_abs_le_abs_sub (q + s - c) (q - c)
      rwa [show q + s - c - (q - c) = s by ring] at h1
    · have h1 := abs_abs_sub_abs_le_abs_sub (q + s + c) (q + c)
      rwa [show q + s + c - (q + c) = s by ring] at h1
  simp only [chordSlope, charge, mem_Icc]
  rw [← abs_le, abs_div, div_le_iff₀ (abs_pos.2 hs)]
  exact h

/-- The double well is coherent at every depth (Proposition 9 (i) applied to (iii), lines
614-615): its chord slopes lie in `[-α, α]`, hence so do those of `e_λ C` for every `λ > 0`; with
`α ≤ 1` (the paper's `α < 1`) the merged venue is chord-coherent for payoffs `±1` and admits no
sure-profit fill. -/
theorem doubleWell_moreau_chordCoherent {α c lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) :
    (∀ q s, s ≠ 0 →
      chordSlope (moreauReal lam fun y => α * min |y - c| |y + c|) q s ∈ Icc (-α) α) ∧
    (α ≤ 1 → ChordCoherent pmOnePayoff (moreauReal lam fun y => α * min |y - c| |y + c|) ∧
      NoArbitrage pmOnePayoff (moreauReal lam fun y => α * min |y - c| |y + c|) 0) := by
  have h := (moreau_chordSlope_mem hlam (doubleWell_chordSlope_mem (c := c) hα)).2
  refine ⟨h, fun hα1 => ?_⟩
  have hcoh : ChordCoherent pmOnePayoff (moreauReal lam fun y => α * min |y - c| |y + c|) :=
    fun q s hs => by
      rw [convexHull_range_pmOnePayoff]
      exact Icc_subset_Icc (by linarith) hα1 (h q s hs)
  exact ⟨hcoh, noArbitrage_iff_chordCoherent.2 hcoh⟩

/-! ### The sine example: smooth non-convexity with a unique minimizer -/

/-- The tangent-line bound `a sin y ≥ a sin Y + a cos Y (y - Y) - |a| (y - Y)^2 / 2`, from the
convexity of `y ↦ a sin y + |a| y^2 / 2`. -/
private theorem mul_sin_ge_tangent (a Y y : ℝ) :
    a * Real.sin Y + a * Real.cos Y * (y - Y) - |a| * (y - Y) ^ 2 / 2 ≤ a * Real.sin y := by
  have hd : ∀ y, HasDerivAt (fun y => a * Real.sin y + |a| * (y * y) / 2)
      (a * Real.cos y + |a| * y) y := fun y => by
    have h1 := ((Real.hasDerivAt_sin y).const_mul a).add
      ((((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_mul |a|).div_const 2)
    convert h1 using 1
    ring
  have hderiv : deriv (fun y => a * Real.sin y + |a| * (y * y) / 2) =
      fun y => a * Real.cos y + |a| * y := funext fun y => (hd y).deriv
  have hmono : Monotone (deriv fun y => a * Real.sin y + |a| * (y * y) / 2) := by
    rw [hderiv]
    intro y₁ y₂ h12
    have h1 : a * (Real.cos y₁ - Real.cos y₂) ≤ |a| * |y₁ - y₂| :=
      calc a * (Real.cos y₁ - Real.cos y₂) ≤ |a * (Real.cos y₁ - Real.cos y₂)| := le_abs_self _
        _ = |a| * |Real.cos y₁ - Real.cos y₂| := abs_mul _ _
        _ ≤ |a| * |y₁ - y₂| :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le y₁ y₂) (abs_nonneg a)
    rw [abs_of_nonpos (sub_nonpos.2 h12)] at h1
    dsimp only
    linarith
  have hconv : ConvexOn ℝ univ (fun y => a * Real.sin y + |a| * (y * y) / 2) :=
    hmono.convexOn_univ_of_deriv fun y => (hd y).differentiableAt
  rcases lt_trichotomy Y y with hlt | rfl | hgt
  · have h1 := hconv.le_slope_of_hasDerivAt (mem_univ Y) (mem_univ y) hlt (hd Y)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at h1
    linarith
  · simp
  · have h1 := hconv.slope_le_of_hasDerivAt (mem_univ y) (mem_univ Y) hgt (hd Y)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at h1
    linarith

/-- The first-order map `y ↦ y + λ a cos y` of the sine example is a strictly increasing
continuous bijection when `λ > 0` and `λ |a| < 1`, and its inverse `y*` is differentiable with
derivative `1 / (1 - λ a sin y*)` (proof of Proposition 9, "differentiate the first-order
condition"). -/
private theorem sinCost_exists_minimizerMap {a lam : ℝ} (hlam : 0 < lam) (ha : lam * |a| < 1) :
    ∃ Y : ℝ → ℝ, (∀ x, Y x + lam * a * Real.cos (Y x) = x) ∧
      ∀ x, HasDerivAt Y (1 - lam * a * Real.sin (Y x))⁻¹ x := by
  have hb : ∀ y, |lam * a * Real.cos y| ≤ lam * |a| := fun y => by
    rw [abs_mul, abs_mul, abs_of_pos hlam]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one y)
  have hmono : StrictMono fun y => y + lam * a * Real.cos y := by
    intro y₁ y₂ h12
    have h1 := Real.abs_cos_sub_cos_le y₂ y₁
    rw [abs_of_pos (sub_pos.2 h12)] at h1
    have h4 : |lam * a * (Real.cos y₂ - Real.cos y₁)| ≤ lam * |a| * (y₂ - y₁) := by
      rw [abs_mul, abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := neg_abs_le (lam * a * (Real.cos y₂ - Real.cos y₁))
    have h5 : lam * |a| * (y₂ - y₁) < y₂ - y₁ := by nlinarith [sub_pos.2 h12]
    dsimp only
    nlinarith
  have hcont : Continuous fun y => y + lam * a * Real.cos y := by fun_prop
  have htop : Tendsto (fun y => y + lam * a * Real.cos y) atTop atTop := by
    refine tendsto_atTop_mono (fun y => ?_)
      (tendsto_atTop_add_const_right _ (-(lam * |a|)) tendsto_id)
    have h1 := neg_abs_le (lam * a * Real.cos y)
    have h2 := hb y
    dsimp only [id]
    linarith
  have hbot : Tendsto (fun y => y + lam * a * Real.cos y) atBot atBot := by
    refine tendsto_atBot_mono (fun y => ?_)
      (tendsto_atBot_add_const_right _ (lam * |a|) tendsto_id)
    have h1 := le_abs_self (lam * a * Real.cos y)
    have h2 := hb y
    dsimp only [id]
    linarith
  let Φ := StrictMono.orderIsoOfSurjective _ hmono (hcont.surjective htop hbot)
  refine ⟨Φ.symm, fun x => Φ.apply_symm_apply x, fun x => ?_⟩
  have hTd : HasDerivAt (fun y => y + lam * a * Real.cos y)
      (1 - lam * a * Real.sin (Φ.symm x)) (Φ.symm x) := by
    have h1 := (hasDerivAt_id' (Φ.symm x)).add
      ((Real.hasDerivAt_cos (Φ.symm x)).const_mul (lam * a))
    convert h1 using 1
    ring
  have hne : 1 - lam * a * Real.sin (Φ.symm x) ≠ 0 := by
    have h1 : |lam * a * Real.sin (Φ.symm x)| ≤ lam * |a| := by
      rw [abs_mul, abs_mul, abs_of_pos hlam]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have h2 := le_abs_self (lam * a * Real.sin (Φ.symm x))
    have h3 : 0 < 1 - lam * a * Real.sin (Φ.symm x) := by linarith
    exact h3.ne'
  exact hTd.of_local_left_inverse Φ.symm.continuous.continuousAt hne
    (Eventually.of_forall fun y => Φ.apply_symm_apply y)

/-- At a solution `Y` of the first-order condition `Y + λ a cos Y = x`, the objective of the sine
example exceeds its value at `Y` by at least `(1 - λ |a|) (y - Y)^2 / (2 λ)`. -/
private theorem sinCost_objective_ge {a lam x Y : ℝ} (hlam : 0 < lam)
    (hY : Y + lam * a * Real.cos Y = x) (y : ℝ) :
    a * Real.sin Y + (x - Y) ^ 2 / (2 * lam) + (1 - lam * |a|) * (y - Y) ^ 2 / (2 * lam) ≤
      a * Real.sin y + (x - y) ^ 2 / (2 * lam) := by
  have t := mul_sin_ge_tangent a Y y
  subst hY
  have e : a * Real.sin y + (Y + lam * a * Real.cos Y - y) ^ 2 / (2 * lam) -
      (a * Real.sin Y + (Y + lam * a * Real.cos Y - Y) ^ 2 / (2 * lam) +
        (1 - lam * |a|) * (y - Y) ^ 2 / (2 * lam)) =
      a * Real.sin y - (a * Real.sin Y + a * Real.cos Y * (y - Y) - |a| * (y - Y) ^ 2 / 2) := by
    field_simp
    ring
  linarith

/-- In the sine example with `λ > 0` and `λ |a| < 1`, the minimizers at `x` are exactly the
solutions of the first-order condition `y + λ a cos y = x`: a solution `Y` is the unique
minimizer. -/
private theorem sinCost_mem_moreauArgmin_iff {a lam x Y : ℝ} (hlam : 0 < lam)
    (ha : lam * |a| < 1) (hY : Y + lam * a * Real.cos Y = x) (y : ℝ) :
    y ∈ moreauArgmin lam (fun y => a * Real.sin y) x ↔ y = Y := by
  have h2l : (0 : ℝ) < 2 * lam := by positivity
  constructor
  · intro hy
    have h1 := hy Y
    have h2 := sinCost_objective_ge hlam hY y
    have h3 : (1 - lam * |a|) * (y - Y) ^ 2 / (2 * lam) ≤ 0 := by linarith
    have h4 : (1 - lam * |a|) * (y - Y) ^ 2 ≤ 0 := by
      have h5 := (div_le_iff₀ h2l).1 h3
      linarith
    have h5 : (y - Y) ^ 2 ≤ 0 := by
      by_contra h
      have h6 := mul_pos (sub_pos.2 ha) (not_le.1 h)
      linarith
    have h6 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h5 (sq_nonneg _))
    linarith
  · rintro rfl z
    have h1 := sinCost_objective_ge hlam hY z
    have h2 : 0 ≤ (1 - lam * |a|) * (z - y) ^ 2 / (2 * lam) := by
      have := sub_pos.2 ha
      positivity
    linarith

/-- The second derivative of the sine cost (Proposition 9, line 590): `C'' = -a sin` for
`C y = a sin y`. -/
theorem sinCost_deriv2_eq (a y : ℝ) :
    deriv^[2] (fun y => a * Real.sin y) y = -(a * Real.sin y) := by
  have hC1 : deriv (fun y => a * Real.sin y) = fun y => a * Real.cos y :=
    funext fun y => ((Real.hasDerivAt_sin y).const_mul a).deriv
  have hC2 : deriv (fun y => a * Real.cos y) = fun y => -(a * Real.sin y) :=
    funext fun y => by
      rw [((Real.hasDerivAt_cos y).const_mul a).deriv]
      ring
  change deriv (deriv fun y => a * Real.sin y) y = _
  rw [hC1, hC2]

/-- **Proposition 9**, the sine example (lines 587-591 and 606-609): for the cost
`C y = a sin y` and a depth `λ > 0` with `λ |a| < 1` (the paper's `λ a < 1` for `a > 0`), the
minimizer `y*(x)` is unique for every `x` and solves the first-order condition
`y* + λ a cos y* = x`; the Moreau envelope `e_λ C` is finite and twice differentiable, with
marginal price `(e_λ C)'(x) = (x - y*(x)) / λ` and curvature
`(e_λ C)''(x) = C''(y*) / (1 + λ C''(y*))`, negative exactly where `C''(y*(x)) < 0`. -/
theorem sinCost_moreau_second_deriv {a lam : ℝ} (hlam : 0 < lam) (ha : lam * |a| < 1) :
    ∃ ystar : ℝ → ℝ, ∀ x,
      moreauArgmin lam (fun y => a * Real.sin y) x = {ystar x} ∧
      ystar x + lam * a * Real.cos (ystar x) = x ∧
      moreau lam (fun y => a * Real.sin y) x =
        (moreauReal lam (fun y => a * Real.sin y) x : EReal) ∧
      HasDerivAt (moreauReal lam fun y => a * Real.sin y) ((x - ystar x) / lam) x ∧
      HasDerivAt (deriv (moreauReal lam fun y => a * Real.sin y))
        (deriv^[2] (fun y => a * Real.sin y) (ystar x) /
          (1 + lam * deriv^[2] (fun y => a * Real.sin y) (ystar x))) x ∧
      (deriv^[2] (moreauReal lam fun y => a * Real.sin y) x < 0 ↔
        deriv^[2] (fun y => a * Real.sin y) (ystar x) < 0) := by
  obtain ⟨Y, hfoc, hYd⟩ := sinCost_exists_minimizerMap hlam ha
  have hM : ∀ x, moreauArgmin lam (fun y => a * Real.sin y) x = {Y x} := fun x => by
    ext y
    rw [sinCost_mem_moreauArgmin_iff hlam ha (hfoc x), mem_singleton_iff]
  have hcont : Continuous fun y => a * Real.sin y := by fun_prop
  have hk : ∀ y, -|a| - 0 * |y| ≤ a * Real.sin y := fun y => by
    have h1 := neg_abs_le (a * Real.sin y)
    have h2 : |a * Real.sin y| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one y)
    linarith
  have he : ∀ x, HasDerivAt (moreauReal lam fun y => a * Real.sin y) ((x - Y x) / lam) x :=
    fun x => moreau_hasDerivAt_of_moreauArgmin_eq hlam hcont hk (hM x)
  have hde : deriv (moreauReal lam fun y => a * Real.sin y) = fun x => (x - Y x) / lam :=
    funext fun x => (he x).deriv
  refine ⟨Y, fun x => ?_⟩
  have hden : 0 < 1 - lam * a * Real.sin (Y x) := by
    have h1 : |lam * a * Real.sin (Y x)| ≤ lam * |a| := by
      rw [abs_mul, abs_mul, abs_of_pos hlam]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have h2 := le_abs_self (lam * a * Real.sin (Y x))
    linarith
  have hdd : HasDerivAt (deriv (moreauReal lam fun y => a * Real.sin y))
      (deriv^[2] (fun y => a * Real.sin y) (Y x) /
        (1 + lam * deriv^[2] (fun y => a * Real.sin y) (Y x))) x := by
    rw [hde, sinCost_deriv2_eq]
    have h1 := ((hasDerivAt_id' x).sub (hYd x)).div_const lam
    convert h1 using 1
    rw [show 1 + lam * -(a * Real.sin (Y x)) = 1 - lam * a * Real.sin (Y x) by ring,
      div_eq_div_iff hden.ne' hlam.ne', sub_mul, inv_mul_cancel₀ hden.ne', one_mul]
    ring
  have h2 : deriv^[2] (moreauReal lam fun y => a * Real.sin y) x =
      deriv^[2] (fun y => a * Real.sin y) (Y x) /
        (1 + lam * deriv^[2] (fun y => a * Real.sin y) (Y x)) :=
    hdd.deriv
  refine ⟨hM x, hfoc x, (coe_moreauReal_of_continuous hlam hcont hk x).symm, he x, hdd, ?_⟩
  rw [h2, sinCost_deriv2_eq]
  have hpos : 0 < 1 + lam * -(a * Real.sin (Y x)) := by linarith
  constructor
  · intro h
    by_contra h'
    have h3 := div_nonneg (not_lt.1 h') hpos.le
    linarith
  · intro h
    exact div_neg_of_neg_of_pos h hpos

/-- The sine example is **smoothly non-convex** (lines 587-588: "the envelope can be smoothly
non-convex with a unique minimizer everywhere"): for `a ≠ 0`, `λ > 0` and `λ |a| < 1`, the Moreau
envelope of `C y = a sin y` is not convex, although its minimizer is unique at every `x`
(`sinCost_moreau_second_deriv`). -/
theorem sinCost_moreau_not_convexOn {a lam : ℝ} (hlam : 0 < lam) (ha : lam * |a| < 1)
    (ha0 : a ≠ 0) : ¬ ConvexOn ℝ univ (moreauReal lam fun y => a * Real.sin y) := by
  intro hconv
  obtain ⟨Y, hY⟩ := sinCost_moreau_second_deriv hlam ha
  obtain ⟨y₀, hy₀, hcos⟩ : ∃ y₀, 0 < a * Real.sin y₀ ∧ Real.cos y₀ = 0 := by
    rcases ha0.lt_or_gt with hneg | hpos
    · refine ⟨-(Real.pi / 2), ?_, by rw [Real.cos_neg, Real.cos_pi_div_two]⟩
      rw [Real.sin_neg, Real.sin_pi_div_two]
      linarith
    · refine ⟨Real.pi / 2, ?_, Real.cos_pi_div_two⟩
      rw [Real.sin_pi_div_two]
      linarith
  obtain ⟨hM, -, -, -, hd2, hsign⟩ := hY y₀
  have hmem : y₀ ∈ moreauArgmin lam (fun y => a * Real.sin y) y₀ :=
    (sinCost_mem_moreauArgmin_iff hlam ha (by rw [hcos, mul_zero, add_zero]) y₀).2 rfl
  rw [hM, mem_singleton_iff] at hmem
  have hdiff : ∀ x ∈ univ, DifferentiableAt ℝ (moreauReal lam fun y => a * Real.sin y) x :=
    fun x _ => (hY x).2.2.2.1.differentiableAt
  have h0 := hd2.nonneg_of_monotone (monotoneOn_univ.1 (hconv.monotoneOn_deriv hdiff))
  have hneg : deriv^[2] (moreauReal lam fun y => a * Real.sin y) y₀ < 0 := by
    rw [hsign, ← hmem, sinCost_deriv2_eq]
    linarith
  have h3 : deriv^[2] (moreauReal lam fun y => a * Real.sin y) y₀ =
      deriv^[2] (fun y => a * Real.sin y) (Y y₀) /
        (1 + lam * deriv^[2] (fun y => a * Real.sin y) (Y y₀)) :=
    hd2.deriv
  linarith

/-! ### Formalization notes: hypotheses the paper leaves implicit -/

/-- **Formalization note** (Proposition 9 (iii), line 584): the double well needs `0 < α` as well
as `α < 1`. For every `α < 0`, `c > 0` and `λ > 0`, the hypotheses `α < 1` and `λ α < c` hold,
yet the jump of `e_λ C` at `0` is nonnegative (`moreau_jump_nonneg`), so it is not `2 α < 0`. The
repaired statement is `doubleWell_moreau_jump`, with `0 < α`. -/
theorem doubleWell_moreau_jump_ne_of_neg {α c lam : ℝ} (hα : α < 0) (hc : 0 < c)
    (hlam : 0 < lam) :
    α < 1 ∧ lam * α < c ∧
      derivWithin (moreauReal lam fun y => α * min |y - c| |y + c|) (Iic 0) 0 -
        derivWithin (moreauReal lam fun y => α * min |y - c| |y + c|) (Ici 0) 0 ≠ 2 * α := by
  have hk : ∀ y, α * c - -α * |y| ≤ α * min |y - c| |y + c| := fun y => by
    have h1 : min |y - c| |y + c| ≤ |y| + c := (min_le_left _ _).trans
      (abs_le.2 ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
    nlinarith [mul_le_mul_of_nonpos_left h1 hα.le]
  have hneg : lam * α < 0 := mul_neg_of_pos_of_neg hlam hα
  refine ⟨by linarith, by linarith, fun h => ?_⟩
  have h0 := moreau_jump_nonneg hlam (continuous_doubleWell α c) hk 0
  linarith

/-- The sine example (line 589) needs its bound on the amplitude `|a|`: the paper's amplitude is
positive, where `λ a < 1` and `λ |a| < 1` agree, but for `a = -2` and `λ = 1` (so `λ a < 1`) the
minimizer at `x = -π/2` is not unique: the objective is symmetric about `-π/2`, where it is not
minimal, and the Moreau envelope has a kink there. The example itself is
`sinCost_moreau_second_deriv`, under `λ |a| < 1`. -/
theorem sinCost_moreau_two_minimizers_of_neg :
    (1 : ℝ) * -2 < 1 ∧
      (∃ y₁ ∈ moreauArgmin 1 (fun y => -2 * Real.sin y) (-(Real.pi / 2)),
        ∃ y₂ ∈ moreauArgmin 1 (fun y => -2 * Real.sin y) (-(Real.pi / 2)), y₁ ≠ y₂) ∧
      0 < derivWithin (moreauReal 1 fun y => -2 * Real.sin y) (Iic (-(Real.pi / 2)))
          (-(Real.pi / 2)) -
        derivWithin (moreauReal 1 fun y => -2 * Real.sin y) (Ici (-(Real.pi / 2)))
          (-(Real.pi / 2)) := by
  have hcont : Continuous fun y => -2 * Real.sin y := by fun_prop
  have hk : ∀ y, -2 - 0 * |y| ≤ -2 * Real.sin y := fun y => by
    have := Real.sin_le_one y
    linarith
  have hsymm : ∀ y, -2 * Real.sin (-Real.pi - y) +
      (-(Real.pi / 2) - (-Real.pi - y)) ^ 2 / (2 * 1) =
        -2 * Real.sin y + (-(Real.pi / 2) - y) ^ 2 / (2 * 1) := fun y => by
    rw [show -Real.pi - y = -(y + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi]
    ring
  obtain ⟨y₁, hy₁⟩ := moreauArgmin_nonempty one_pos hcont hk (-(Real.pi / 2))
  have hy₂ : -Real.pi - y₁ ∈ moreauArgmin 1 (fun y => -2 * Real.sin y) (-(Real.pi / 2)) :=
    fun z => (le_of_eq (hsymm y₁)).trans (hy₁ z)
  have hne : y₁ ≠ -(Real.pi / 2) := by
    rintro rfl
    have h1 := hy₁ 0
    dsimp only at h1
    rw [Real.sin_neg, Real.sin_pi_div_two, Real.sin_zero] at h1
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hcross : ∃ y₁ ∈ moreauArgmin 1 (fun y => -2 * Real.sin y) (-(Real.pi / 2)),
      ∃ y₂ ∈ moreauArgmin 1 (fun y => -2 * Real.sin y) (-(Real.pi / 2)), y₁ ≠ y₂ :=
    ⟨y₁, hy₁, _, hy₂, fun h => hne (by linarith)⟩
  exact ⟨by norm_num, hcross, (moreau_jump_pos_iff one_pos hcont hk _).2 hcross⟩

/-! ### Non-vacuity of the hypotheses -/

/-- Non-vacuity of Proposition 9 (i) (`moreau_chordSlope_mem`): the double well
`C y = min (|y - 1|, |y + 1|) / 2`, a non-convex cost with chord slopes in `[-1/2, 1/2]`, at
depth `λ = 1`. -/
example : (∀ x, moreau 1 (fun y => 1 / 2 * min |y - 1| |y + 1|) x =
      (moreauReal 1 (fun y => 1 / 2 * min |y - 1| |y + 1|) x : EReal)) ∧
    ∀ q s, s ≠ 0 → chordSlope (moreauReal 1 fun y => 1 / 2 * min |y - 1| |y + 1|) q s ∈
      Icc (-(1 / 2)) (1 / 2) :=
  moreau_chordSlope_mem one_pos (doubleWell_chordSlope_mem (by norm_num))

/-- Non-vacuity of Proposition 9 (i), no-arbitrage form (`moreau_chordCoherent`): the same double
well with the payoffs `±1`. -/
example : NoArbitrage pmOnePayoff (moreauReal 1 fun y => 1 / 2 * min |y - 1| |y + 1|) 0 := by
  have hC : ChordCoherent pmOnePayoff fun y => 1 / 2 * min |y - 1| |y + 1| := fun q s hs => by
    rw [convexHull_range_pmOnePayoff]
    exact Icc_subset_Icc (by norm_num) (by norm_num)
      (doubleWell_chordSlope_mem (by norm_num) q s hs)
  exact (moreau_chordCoherent one_pos hC).2.2

/-- Non-vacuity of Proposition 9 (ii) at a crossing (`moreau_jump_eq_of_moreauArgmin_eq_pair`,
`moreau_jump_le`): the double well `C y = min (|y - 1|, |y + 1|) / 2` at depth `λ = 1` has the two
competing minimizers `±1/2` at `x₀ = 0`, an interval of diameter `1`. -/
example : derivWithin (moreauReal 1 fun y => 1 / 2 * min |y - 1| |y + 1|) (Iic 0) 0 -
      derivWithin (moreauReal 1 fun y => 1 / 2 * min |y - 1| |y + 1|) (Ici 0) 0 =
        (1 * (1 / 2) - -(1 * (1 / 2))) / 1 ∧
    derivWithin (moreauReal 1 fun y => 1 / 2 * min |y - 1| |y + 1|) (Iic 0) 0 -
      derivWithin (moreauReal 1 fun y => 1 / 2 * min |y - 1| |y + 1|) (Ici 0) 0 ≤ 1 / 1 := by
  have hM := (doubleWell_moreauArgmin_zero_of_lt (α := 1 / 2) (c := 1) (lam := 1)
    (by norm_num) one_pos one_pos (by norm_num)).1
  refine ⟨(moreau_jump_eq_of_moreauArgmin_eq_pair one_pos (continuous_doubleWell _ _)
    (doubleWell_nonneg (by norm_num)) (by norm_num) hM).2.2.1, ?_⟩
  refine moreau_jump_le one_pos (continuous_doubleWell _ _) (doubleWell_nonneg (by norm_num))
    (u := -(1 / 2)) ?_
  rw [hM]
  intro y hy
  rcases hy with rfl | hy
  · constructor <;> norm_num
  · rw [mem_singleton_iff] at hy
    subst hy
    constructor <;> norm_num

/-- Non-vacuity of Proposition 9 (iii) (`doubleWell_moreau_jump`) in both regimes: for
`α = 1/2` and `c = 1`, the jump at `0` is `2 α = 1` at depth `λ = 1` (`λ α < c`) and
`2 c / λ = 1/2` at depth `λ = 4` (`c ≤ λ α`). -/
example : derivWithin (moreauReal 1 fun y => 1 / 2 * min |y - 1| |y + 1|) (Iic 0) 0 -
      derivWithin (moreauReal 1 fun y => 1 / 2 * min |y - 1| |y + 1|) (Ici 0) 0 = 1 ∧
    derivWithin (moreauReal 4 fun y => 1 / 2 * min |y - 1| |y + 1|) (Iic 0) 0 -
      derivWithin (moreauReal 4 fun y => 1 / 2 * min |y - 1| |y + 1|) (Ici 0) 0 = 1 / 2 := by
  constructor
  · rw [((doubleWell_moreau_jump (α := 1 / 2) (c := 1) (lam := 1) (by norm_num) one_pos
      one_pos).1 (by norm_num)).2.2]
    norm_num
  · rw [((doubleWell_moreau_jump (α := 1 / 2) (c := 1) (lam := 4) (by norm_num) one_pos
      (by norm_num)).2 (by norm_num)).2.2]
    norm_num

/-- Non-vacuity of the sine example (`sinCost_moreau_second_deriv`,
`sinCost_moreau_not_convexOn`): `a = 1/2` at depth `λ = 1`, where `λ |a| = 1/2 < 1`. -/
example : ¬ ConvexOn ℝ univ (moreauReal 1 fun y => 1 / 2 * Real.sin y) :=
  sinCost_moreau_not_convexOn one_pos (by norm_num) (by norm_num)

/-- Non-vacuity of the envelope theorem away from crossings
(`moreau_hasDerivAt_of_moreauArgmin_eq`): the sine cost `C y = sin y / 2` at depth `λ = 1` has a
unique minimizer at `x = 0`. -/
example : ∃ d, HasDerivAt (moreauReal 1 fun y => 1 / 2 * Real.sin y) d 0 := by
  obtain ⟨Y, hY⟩ := sinCost_moreau_second_deriv (a := 1 / 2) one_pos (by norm_num)
  refine ⟨_, moreau_hasDerivAt_of_moreauArgmin_eq one_pos (by fun_prop) (k := -1) (L := 0)
    (fun y => ?_) (hY 0).1⟩
  have := Real.neg_one_le_sin y
  linarith

/-- Non-vacuity of `moreauArgmin_nonempty_of_chordSlope_mem` and of the double-well remarks
(`doubleWell_moreau_off_contact`): the double well `C y = min (|y - 1|, |y + 1|) / 2` at depth
`λ = 1` attains its minimum at `x = 0`, and `0` is off the contact set of `e_1 C`. -/
example : (moreauArgmin 1 (fun y => 1 / 2 * min |y - 1| |y + 1|) 0).Nonempty ∧
    0 ∉ contactSet (moreauReal 1 fun y => 1 / 2 * min |y - 1| |y + 1|) :=
  ⟨moreauArgmin_nonempty_of_chordSlope_mem one_pos (doubleWell_chordSlope_mem (by norm_num)) 0,
    (doubleWell_moreau_off_contact (by norm_num) one_pos one_pos).2.1⟩

/-- Non-vacuity of the counterexample `doubleWell_moreau_jump_ne_of_neg`: `α = -1/2`, `c = 1`,
`λ = 1`. -/
example : derivWithin (moreauReal 1 fun y => -(1 / 2) * min |y - 1| |y + 1|) (Iic 0) 0 -
    derivWithin (moreauReal 1 fun y => -(1 / 2) * min |y - 1| |y + 1|) (Ici 0) 0 ≠
      2 * -(1 / 2) :=
  (doubleWell_moreau_jump_ne_of_neg (by norm_num) one_pos one_pos).2.2

end Papers.arxiv_2611_00502
