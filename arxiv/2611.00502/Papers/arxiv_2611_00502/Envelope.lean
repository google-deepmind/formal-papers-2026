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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The market trades the biconjugate

This file formalizes Section 3 of arXiv:2611.00502v1 (P. Cotton, *Non-Convex Market Makers*),
the last claim of Lemma 5 and the example `C q = a sin q` of Section 5, and the value
equivalence restated in Section 9.

## Main results

* `conj_ne_bot`, `hasAffineMinorant_iff_exists_conj_lt_top`, `biconj_le`, `affine_le_biconj`,
  `coe_envelope`, `convexOn_envelope`, `gap_nonneg`: the conjugate, the biconjugate, the lower
  convex envelope `Ĉ = C^{**}` and the gap `g = C - Ĉ` (Section 3).
* `conj_envelope`: `Ĉ^* = C^{***} = C^*` (proof of Proposition 2).
* `negAbs_coherent_unbounded_profit`: the example `C q = -α |q|` (Section 3).
* `add_mem_contactSet_of_traderProfit_eq`, `exists_traderProfit_eq_of_exists_forall_le`:
  **Proposition 2 (i)**; `traderProfit_eq_envelope_add_gap`: **Proposition 2 (ii)**.
* `arctan_attainment_fails`: the example `C x = arctan x` (Section 3).
* `argmax_eq_argmax_envelope_inter_contactSet`, `iSup_sub_envelope_eq`: value equivalence
  (Sections 3 and 9).
* `envelope_eq_chord_of_continuous`, `envelope_eq_chord_of_chordCoherent`: between contact
  points the envelope is affine (Section 3), for a continuous cost; `doubleWell_envelope_eq_chord`
  tests it between the contact points `±c` of the double well.
* `doubleWell_trade_costs`: the double-well trade costs (Section 3).
* `convexOn_conj`: `C^*` is convex (Section 3).
* `envelope_mul_sin`, `gap_mul_sin_zero`, `mul_sin_exists_charge_lt`: the example
  `C q = a sin q` (Section 5).
* `exists_charge_lt_of_not_mem_contactSet`, `iInf_chordSlope_lt_iSup_chordSlope`: the last
  claim of **Lemma 5**.

## Formalization notes

* Proposition 2 (i) says an optimum exists "whenever `x ↦ C(x) - μx` attains its infimum (for
  instance when it is coercive)". Coercivity alone does not give attainment for a merely finite
  `C`: `coerciveNoMinCost_no_optimal_fill` is a finite cost with an affine minorant, coercive at
  `μ = 0 ∈ [-1, 1]`, with `C^*(0) < ∞`, and no optimal fill from any state. The repaired
  statement `exists_traderProfit_eq_of_lowerSemicontinuous_of_tendsto` adds lower
  semicontinuity (`exists_traderProfit_eq_of_continuous_of_tendsto`: continuity); in the bounded
  regime it is automatic, since a chord-coherent cost is 1-Lipschitz
  (`exists_traderProfit_eq_of_chordCoherent_of_tendsto`). The counterexample fails lower
  semicontinuity at `0`.
* The example `C q = -α |q|` (lines 262-270) presupposes `0 < α`: the paper calls the cost
  `α`-Lipschitz and notes that an affine minorant would need slope "at most `-α` and at least `α`
  at once", which is contradictory only for `α > 0`. `negAbs_coherent_unbounded_profit` makes
  `0 < α` an explicit hypothesis; `negAbs_of_nonpos` records that for `α ≤ 0` the conclusions do
  not hold (the cost is then convex with an affine minorant, and the trader's supremum at `q = 0`,
  `μ = 0` is `0`). Chord coherence holds exactly when `|α| ≤ 1`
  (`chordCoherent_neg_mul_abs_iff`), so `α < 1` can be relaxed to `α ≤ 1`.
* Proposition 2 (ii) holds for every belief `μ`: the hypotheses "`μ` in the hull" and
  "`C^*(μ) < ∞`" are not needed, since both sides are `+∞` when `C^*(μ) = ∞`. Proposition 2 (i)
  needs no hypothesis at all: an attained optimum supplies the touching affine minorant.
* The value equivalence `argmax_x {μ x - C x} = argmax_x {μ x - Ĉ x} ∩ {C = Ĉ}` holds for every
  finite cost: without an affine minorant both sides are empty.
* The last claim of Lemma 5 needs neither chord coherence nor attainment of Proposition 2's
  supremum, nor an affine minorant.
* "Between contact points `q₁ < q₂` the envelope is affine with a single supporting slope `μ₀`"
  (lines 321-323) fails for a merely finite cost: `kinkedEnvelopeCost_not_affine_between_contact`
  has contact set `{y | 1 ≤ |y|}` and envelope `|y|`, kinked at `0` between the contact points
  `±1`. It holds for continuous costs (`envelope_eq_chord_of_continuous`), on any interval with
  no contact point inside, so in particular for chord-coherent costs in the bounded regime
  (`envelope_eq_chord_of_chordCoherent`).
* The double-well identities need `c ≥ 0` (the wells sit at `±c`).

Prose without mathematical content is not formalized: the reading of concave stretches as
unquotable inventory states and of off-contact states as transient, the comparison with
constant-function market makers (Angeris et al., Frongillo et al.), the depth-spike and
supply-correspondence reading of the gap, the claim that prefixes of the double-well block are
"not executable at `μ₀`", and the remark on bimodal implied densities (only its mathematical
premise, that `C^*` is convex, is formalized).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2611_00502

open Set Filter Topology

/-! ### The conjugate and the biconjugate (Section 3) -/

/-- Every value `μ x - C x` lies below the conjugate `C^*(μ)` (Section 3). -/
theorem coe_le_conj (C : ℝ → ℝ) (μ x : ℝ) : ((μ * x - C x : ℝ) : EReal) ≤ conj C μ :=
  le_iSup (fun x => ((μ * x - C x : ℝ) : EReal)) x

/-- `C^*(μ) ≤ c` exactly when `μ x - C x ≤ c` for every `x` (Section 3). -/
theorem conj_le_coe_iff {C : ℝ → ℝ} {μ c : ℝ} :
    conj C μ ≤ (c : EReal) ↔ ∀ x, μ * x - C x ≤ c := by
  simp only [conj, iSup_le_iff, EReal.coe_le_coe_iff]

/-- The conjugate of a finite cost never takes the value `-∞` (Section 3). -/
theorem conj_ne_bot (C : ℝ → ℝ) (μ : ℝ) : conj C μ ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (coe_le_conj C μ 0)

/-- A value of the conjugate other than `+∞` is a real number. -/
theorem exists_conj_eq_coe {C : ℝ → ℝ} {μ : ℝ} (h : conj C μ ≠ ⊤) : ∃ c : ℝ, conj C μ = c :=
  ⟨_, (EReal.coe_toReal h (conj_ne_bot C μ)).symm⟩

/-- `C` admits an affine minorant if and only if its conjugate is finite somewhere, that is,
proper, since it never takes the value `-∞` (Section 3, "admits an affine minorant, equivalently
that `C^*` is proper"). -/
theorem hasAffineMinorant_iff_exists_conj_lt_top {C : ℝ → ℝ} :
    HasAffineMinorant C ↔ ∃ μ, conj C μ < ⊤ := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, lt_of_le_of_lt (conj_le_coe_iff.2 fun x => ?_) (EReal.coe_lt_top (-b))⟩
    linarith [h x]
  · rintro ⟨μ, hμ⟩
    obtain ⟨c, hc⟩ := exists_conj_eq_coe hμ.ne
    exact ⟨μ, -c, fun x => by linarith [conj_le_coe_iff.1 hc.le x]⟩

/-- Without an affine minorant the conjugate is identically `+∞` (Section 3). -/
theorem conj_eq_top_of_not_hasAffineMinorant {C : ℝ → ℝ} (hC : ¬ HasAffineMinorant C)
    (μ : ℝ) : conj C μ = ⊤ :=
  not_lt_top_iff.1 fun h => hC (hasAffineMinorant_iff_exists_conj_lt_top.2 ⟨μ, h⟩)

/-- The biconjugate lies below the cost, `C^{**} ≤ C` (Section 3). -/
theorem biconj_le (C : ℝ → ℝ) (x : ℝ) : biconj C x ≤ (C x : EReal) := by
  refine iSup_le fun μ => ?_
  calc ((μ * x : ℝ) : EReal) - conj C μ
      ≤ ((μ * x : ℝ) : EReal) - ((μ * x - C x : ℝ) : EReal) :=
        EReal.sub_le_sub le_rfl (coe_le_conj C μ x)
    _ = (C x : EReal) := by rw [← EReal.coe_sub, sub_sub_cancel]

/-- Every affine minorant of `C` lies below the biconjugate (Section 3). -/
theorem affine_le_biconj {C : ℝ → ℝ} {a b : ℝ} (h : ∀ y, a * y + b ≤ C y) (x : ℝ) :
    ((a * x + b : ℝ) : EReal) ≤ biconj C x := by
  have hc : conj C a ≤ ((-b : ℝ) : EReal) := conj_le_coe_iff.2 fun y => by linarith [h y]
  calc ((a * x + b : ℝ) : EReal) = ((a * x : ℝ) : EReal) - ((-b : ℝ) : EReal) := by
        rw [← EReal.coe_sub, sub_neg_eq_add]
    _ ≤ ((a * x : ℝ) : EReal) - conj C a := EReal.sub_le_sub le_rfl hc
    _ ≤ biconj C x := le_iSup (fun μ => ((μ * x : ℝ) : EReal) - conj C μ) a

/-- Without an affine minorant the biconjugate is identically `-∞` (Section 3). -/
theorem biconj_eq_bot_of_not_hasAffineMinorant {C : ℝ → ℝ} (hC : ¬ HasAffineMinorant C)
    (x : ℝ) : biconj C x = ⊥ := by
  simp only [biconj, conj_eq_top_of_not_hasAffineMinorant hC, EReal.sub_top, iSup_const]

/-- If `C` admits an affine minorant, the biconjugate never takes the value `-∞`. -/
theorem biconj_ne_bot {C : ℝ → ℝ} (hC : HasAffineMinorant C) (x : ℝ) : biconj C x ≠ ⊥ := by
  obtain ⟨a, b, h⟩ := hC
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (affine_le_biconj h x)

/-- The biconjugate of a finite cost never takes the value `+∞`. -/
theorem biconj_ne_top (C : ℝ → ℝ) (x : ℝ) : biconj C x ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (biconj_le C x)

/-- If `C` admits an affine minorant, the biconjugate is finite and equals the real envelope
`Ĉ x` (Section 3). -/
theorem coe_envelope {C : ℝ → ℝ} (hC : HasAffineMinorant C) (x : ℝ) :
    (envelope C x : EReal) = biconj C x :=
  EReal.coe_toReal (biconj_ne_top C x) (biconj_ne_bot hC x)

/-- The lower convex envelope lies below the cost (Section 3). -/
theorem envelope_le {C : ℝ → ℝ} (hC : HasAffineMinorant C) (x : ℝ) : envelope C x ≤ C x := by
  rw [← EReal.coe_le_coe_iff, coe_envelope hC]
  exact biconj_le C x

/-- Every affine minorant of `C` lies below its lower convex envelope (Section 3). -/
theorem affine_le_envelope {C : ℝ → ℝ} {a b : ℝ} (h : ∀ y, a * y + b ≤ C y) (x : ℝ) :
    a * x + b ≤ envelope C x := by
  rw [← EReal.coe_le_coe_iff, coe_envelope ⟨a, b, h⟩]
  exact affine_le_biconj h x

/-- The gap `g = C - Ĉ` is nonnegative (Section 3). -/
theorem gap_nonneg {C : ℝ → ℝ} (hC : HasAffineMinorant C) (x : ℝ) : 0 ≤ gap C x :=
  sub_nonneg.2 (envelope_le hC x)

/-- The contact set `{C = Ĉ}` is the zero set of the gap (Section 3). -/
theorem mem_contactSet_iff_gap_eq_zero {C : ℝ → ℝ} (hC : HasAffineMinorant C) {x : ℝ} :
    x ∈ contactSet C ↔ gap C x = 0 := by
  rw [contactSet, mem_ofPred_eq, ← coe_envelope hC, EReal.coe_eq_coe_iff, gap, sub_eq_zero]
  exact eq_comm

/-- A point of the contact set forces an affine minorant: without one, `C^{**} ≡ -∞`. -/
theorem hasAffineMinorant_of_mem_contactSet {C : ℝ → ℝ} {x : ℝ} (hx : x ∈ contactSet C) :
    HasAffineMinorant C := by
  by_contra hC
  have hx' : biconj C x = (C x : EReal) := hx
  rw [biconj_eq_bot_of_not_hasAffineMinorant hC x] at hx'
  exact EReal.bot_ne_coe _ hx'

/-- The lower convex envelope is convex (Section 3): `C^{**}` is a supremum of affine
functions. -/
theorem convexOn_envelope {C : ℝ → ℝ} (hC : HasAffineMinorant C) :
    ConvexOn ℝ univ (envelope C) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [← EReal.coe_le_coe_iff, coe_envelope hC]
  refine iSup_le fun μ => ?_
  rcases eq_or_ne (conj C μ) ⊤ with htop | htop
  · rw [htop, EReal.sub_top]
    exact bot_le
  · obtain ⟨c, hc⟩ := exists_conj_eq_coe htop
    have key : ∀ z, μ * z - c ≤ envelope C z := fun z => by
      rw [← EReal.coe_le_coe_iff, coe_envelope hC, EReal.coe_sub, ← hc]
      exact le_iSup (fun ν => ((ν * z : ℝ) : EReal) - conj C ν) μ
    rw [hc, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have e : μ * (a * x + b * y) - c = a * (μ * x - c) + b * (μ * y - c) := by
      linear_combination c * hab
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (key x) ha, mul_le_mul_of_nonneg_left (key y) hb]

/-- **Conjugation is invariant under biconjugation**, `Ĉ^* = C^{***} = C^*` (proof of
Proposition 2): if `C` admits an affine minorant, its lower convex envelope has the same
conjugate. -/
theorem conj_envelope {C : ℝ → ℝ} (hC : HasAffineMinorant C) : conj (envelope C) = conj C := by
  funext μ
  apply le_antisymm
  · rcases eq_or_ne (conj C μ) ⊤ with htop | htop
    · rw [htop]
      exact le_top
    · obtain ⟨c, hc⟩ := exists_conj_eq_coe htop
      rw [hc, conj_le_coe_iff]
      intro x
      have hmin : ∀ y, μ * y + -c ≤ C y := fun y => by linarith [conj_le_coe_iff.1 hc.le y]
      linarith [affine_le_envelope hmin x]
  · exact iSup_mono fun x => EReal.coe_le_coe_iff.2 (by linarith [envelope_le hC x])

/-- The lower convex envelope is its own envelope, `(Ĉ)^{**} = C^{**}` (Section 3). -/
theorem biconj_envelope {C : ℝ → ℝ} (hC : HasAffineMinorant C) :
    biconj (envelope C) = biconj C := by
  funext x
  simp only [biconj, conj_envelope hC]

/-! ### The example `C q = -α |q|` (Section 3) -/

/-- The cost `C q = -α |q|` is chord-coherent for payoffs `±1` exactly when `|α| ≤ 1`
(Section 3: it is `α`-Lipschitz). -/
theorem chordCoherent_neg_mul_abs_iff {α : ℝ} :
    ChordCoherent pmOnePayoff (fun q => -α * |q|) ↔ |α| ≤ 1 := by
  rw [chordCoherent_iff_lipschitzWith_one convexHull_range_pmOnePayoff]
  constructor
  · intro h
    simpa [Real.dist_eq] using h.dist_le_mul 1 0
  · intro h
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show -α * |x| - -α * |y| = -α * (|x| - |y|) by ring, abs_mul, abs_neg]
    calc |α| * |(|x| - |y|)| ≤ 1 * |x - y| :=
          mul_le_mul h (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg _) zero_le_one
      _ = |x - y| := one_mul _

/-- For `α > 0` the cost `C q = -α |q|` admits no affine minorant: one would need slope at most
`-α` and at least `α` at once (Section 3). -/
theorem not_hasAffineMinorant_neg_mul_abs {α : ℝ} (h0 : 0 < α) :
    ¬ HasAffineMinorant (fun q => -α * |q|) := by
  rintro ⟨a, b, h⟩
  have hα : α ≠ 0 := h0.ne'
  have ht : 0 < (|b| + 1) / α := div_pos (by positivity) h0
  have e : α * ((|b| + 1) / α) = |b| + 1 := by field_simp
  have h1 := h ((|b| + 1) / α)
  have h2 := h (-((|b| + 1) / α))
  simp only [abs_neg, abs_of_pos ht] at h1 h2
  linarith [neg_abs_le b]

/-- For `α > 0` the trader's supremum against `C q = -α |q|` at `q = 0` and `μ = 0` is
`sup_s α |s| = +∞` (Section 3). -/
theorem traderProfit_neg_mul_abs_eq_top {α : ℝ} (h0 : 0 < α) :
    traderProfit (fun q => -α * |q|) 0 0 = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hα : α ≠ 0 := h0.ne'
  have ht : 0 < (|y| + 1) / α := div_pos (by positivity) h0
  have e : α * ((|y| + 1) / α) = |y| + 1 := by field_simp
  refine lt_iSup_iff.2 ⟨(|y| + 1) / α, EReal.coe_lt_coe_iff.2 ?_⟩
  simp only [charge, zero_add, abs_zero, mul_zero, sub_zero, zero_mul, abs_of_pos ht]
  linarith [le_abs_self y]

/-- **Example** (Section 3, lines 262-270): for `0 < α < 1` the cost `C q = -α |q|` is
chord-coherent for the hull `[-1, 1]`, yet it admits no affine minorant: `C^* ≡ +∞`,
`C^{**} ≡ -∞`, and at `q = 0`, `μ = 0` the trader's supremum is infinite. Coherence bounds what
a single fill extracts for sure, not speculative profit against a belief. The hypothesis `0 < α`
is implicit in the paper ("`α`-Lipschitz", slope "at most `-α` and at least `α` at once") and is
made explicit here. -/
theorem negAbs_coherent_unbounded_profit {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ChordCoherent pmOnePayoff (fun q => -α * |q|) ∧ ¬ HasAffineMinorant (fun q => -α * |q|) ∧
      (∀ μ, conj (fun q => -α * |q|) μ = ⊤) ∧ (∀ x, biconj (fun q => -α * |q|) x = ⊥) ∧
      traderProfit (fun q => -α * |q|) 0 0 = ⊤ := by
  have hC := not_hasAffineMinorant_neg_mul_abs h0
  refine ⟨chordCoherent_neg_mul_abs_iff.2 ?_, hC, conj_eq_top_of_not_hasAffineMinorant hC,
    biconj_eq_bot_of_not_hasAffineMinorant hC, traderProfit_neg_mul_abs_eq_top h0⟩
  rw [abs_of_pos h0]
  exact h1.le

/-- Non-vacuity of `negAbs_coherent_unbounded_profit`: `α = 1/2` satisfies its hypotheses. -/
example : traderProfit (fun q => -(1 / 2 : ℝ) * |q|) 0 0 = ⊤ :=
  (negAbs_coherent_unbounded_profit (by norm_num) (by norm_num)).2.2.2.2

/-- **Formalization note** (Section 3, lines 262-266): the example `C q = -α |q|` presupposes
`0 < α`, implicit in the paper's wording ("`α`-Lipschitz", slope "at most `-α` and at least `α`
at once") and explicit in `negAbs_coherent_unbounded_profit`. For `α ≤ 0` its conclusions do not
hold: the cost `-α |q|` is convex with the affine minorant `0`, `C^*(0) = 0` is finite,
`C^{**}(0) = 0`, and the trader's supremum at `q = 0`, `μ = 0` is `0`. -/
theorem negAbs_of_nonpos {α : ℝ} (h0 : α ≤ 0) :
    HasAffineMinorant (fun q => -α * |q|) ∧ conj (fun q => -α * |q|) 0 = 0 ∧
      biconj (fun q => -α * |q|) 0 = 0 ∧ traderProfit (fun q => -α * |q|) 0 0 = 0 := by
  have hmin : ∀ y, 0 * y + 0 ≤ -α * |y| := fun y => by nlinarith [abs_nonneg y]
  refine ⟨⟨0, 0, hmin⟩, le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [← EReal.coe_zero, conj_le_coe_iff]
    intro x
    nlinarith [abs_nonneg x]
  · refine le_trans ?_ (coe_le_conj _ 0 0)
    simp
  · simpa using biconj_le (fun q => -α * |q|) 0
  · simpa using affine_le_biconj hmin 0
  · rw [← EReal.coe_zero]
    refine iSup_le fun s => EReal.coe_le_coe_iff.2 ?_
    simp only [charge, zero_add, abs_zero, mul_zero, sub_zero, zero_mul]
    nlinarith [abs_nonneg s]
  · refine le_iSup_of_le 0 ?_
    simp [charge]

/-! ### Proposition 2 (contact and pass-through) -/

/-- In `EReal`, adding a real constant commutes with suprema. -/
private theorem iSup_add_coe {ι : Sort*} (f : ι → EReal) (c : ℝ) :
    ⨆ i, (f i + (c : EReal)) = (⨆ i, f i) + (c : EReal) := by
  apply le_antisymm
  · exact iSup_le fun i => add_le_add (le_iSup f i) le_rfl
  · have h : ⨆ i, f i ≤ (⨆ i, (f i + (c : EReal))) - (c : EReal) := iSup_le fun i =>
      calc f i = f i + (c : EReal) - (c : EReal) := EReal.add_sub_cancel_right.symm
        _ ≤ (⨆ i, (f i + (c : EReal))) - (c : EReal) :=
          EReal.sub_le_sub (le_iSup (fun i => f i + (c : EReal)) i) le_rfl
    calc (⨆ i, f i) + (c : EReal)
        ≤ (⨆ i, (f i + (c : EReal))) - (c : EReal) + (c : EReal) := add_le_add h le_rfl
      _ = ⨆ i, (f i + (c : EReal)) := EReal.sub_add_cancel

/-- In `EReal`, `x + (b - a) = x - a + b` for real `a, b`. -/
private theorem add_coe_sub_eq (x : EReal) (a b : ℝ) :
    x + ((b - a : ℝ) : EReal) = x - (a : EReal) + (b : EReal) := by
  induction x with
  | bot => simp
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_add_coe]
  | coe x =>
    rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring

/-- The trader's profit is the conjugate up to terms in `q` alone (proof of Proposition 2):
`Π_C(q, μ) = C^*(μ) - μ q + C(q)`, for every cost `C`, state `q` and belief `μ`. -/
theorem traderProfit_eq_conj_sub_add (C : ℝ → ℝ) (q μ : ℝ) :
    traderProfit C q μ = conj C μ - ((μ * q : ℝ) : EReal) + (C q : EReal) := by
  have h1 : traderProfit C q μ =
      ⨆ s, (((μ * (q + s) - C (q + s) : ℝ) : EReal) + ((C q - μ * q : ℝ) : EReal)) := by
    refine iSup_congr fun s => ?_
    rw [← EReal.coe_add]
    congr 1
    simp only [charge]
    ring
  have h2 : (⨆ s, (((μ * (q + s) - C (q + s) : ℝ) : EReal) + ((C q - μ * q : ℝ) : EReal))) =
      ⨆ x, (((μ * x - C x : ℝ) : EReal) + ((C q - μ * q : ℝ) : EReal)) :=
    (Equiv.addLeft q).iSup_comp
      (g := fun x => ((μ * x - C x : ℝ) : EReal) + ((C q - μ * q : ℝ) : EReal))
  rw [h1, h2, iSup_add_coe, ← add_coe_sub_eq]
  rfl

/-- **Proposition 2 (ii)** (pass-through): if `C` admits an affine minorant, then for every
state `q` and every belief `μ` the maximal expected profit satisfies
`Π_C(q, μ) = Π_Ĉ(q, μ) + g(q)`, the envelope profit plus the gap at the starting state, as an
identity of extended-real suprema, whether or not either supremum is attained or finite. The
paper's hypotheses "`μ` in the hull" and "`C^*(μ) < ∞`" are not needed: when `C^*(μ) = ∞` both
sides are `+∞`. -/
theorem traderProfit_eq_envelope_add_gap {C : ℝ → ℝ} (hC : HasAffineMinorant C) (q μ : ℝ) :
    traderProfit C q μ = traderProfit (envelope C) q μ + (gap C q : EReal) := by
  rw [traderProfit_eq_conj_sub_add, traderProfit_eq_conj_sub_add, conj_envelope hC, gap,
    add_assoc, ← EReal.coe_add, add_sub_cancel]

/-- An optimal fill `s` from state `q` makes `q + s` a maximizer of `x ↦ μ x - C x`. -/
theorem forall_sub_le_of_traderProfit_eq {C : ℝ → ℝ} {q μ s : ℝ}
    (hs : traderProfit C q μ = ((μ * s - charge C q s : ℝ) : EReal)) (y : ℝ) :
    μ * y - C y ≤ μ * (q + s) - C (q + s) := by
  have h : ((μ * (y - q) - charge C q (y - q) : ℝ) : EReal) ≤ traderProfit C q μ :=
    le_iSup (fun t => ((μ * t - charge C q t : ℝ) : EReal)) (y - q)
  rw [hs, EReal.coe_le_coe_iff] at h
  simp only [charge, add_sub_cancel] at h
  linarith

/-- A maximizer `x` of `y ↦ μ y - C y` lies on the contact set: the affine minorant
`y ↦ C x + μ (y - x)` of `C` touches `C` at `x` (proof of Proposition 2 (i)). -/
theorem mem_contactSet_of_forall_sub_le {C : ℝ → ℝ} {μ x : ℝ}
    (hx : ∀ y, μ * y - C y ≤ μ * x - C x) : x ∈ contactSet C := by
  have hmin : ∀ y, μ * y + (C x - μ * x) ≤ C y := fun y => by linarith [hx y]
  change biconj C x = (C x : EReal)
  refine le_antisymm (biconj_le C x) ?_
  have h := affine_le_biconj hmin x
  rwa [show μ * x + (C x - μ * x) = C x by ring] at h

/-- **Proposition 2 (i)** (contact): every attained optimal fill lands on the contact set
`{C = Ĉ}`. If the fill `s` attains the trader's supremum `Π_C(q, μ)` at state `q` and belief
`μ`, then `q + s` lies in the contact set. No hypothesis is needed: the attained optimum itself
supplies an affine minorant touching `C` there. -/
theorem add_mem_contactSet_of_traderProfit_eq {C : ℝ → ℝ} {q μ s : ℝ}
    (hs : traderProfit C q μ = ((μ * s - charge C q s : ℝ) : EReal)) : q + s ∈ contactSet C :=
  mem_contactSet_of_forall_sub_le (forall_sub_le_of_traderProfit_eq hs)

/-- **Proposition 2 (i)** (existence): an optimal fill exists from every state whenever
`x ↦ C x - μ x` attains its infimum. -/
theorem exists_traderProfit_eq_of_exists_forall_le {C : ℝ → ℝ} {μ : ℝ}
    (h : ∃ x₀, ∀ x, C x₀ - μ * x₀ ≤ C x - μ * x) (q : ℝ) :
    ∃ s, traderProfit C q μ = ((μ * s - charge C q s : ℝ) : EReal) := by
  obtain ⟨x₀, hx₀⟩ := h
  refine ⟨x₀ - q, le_antisymm (iSup_le fun s => EReal.coe_le_coe_iff.2 ?_)
    (le_iSup (fun t => ((μ * t - charge C q t : ℝ) : EReal)) (x₀ - q))⟩
  have := hx₀ (q + s)
  simp only [charge, add_sub_cancel]
  linarith

/-- Conversely, an optimal fill from any state attains the infimum of `x ↦ C x - μ x`. -/
theorem exists_forall_le_of_traderProfit_eq {C : ℝ → ℝ} {q μ s : ℝ}
    (hs : traderProfit C q μ = ((μ * s - charge C q s : ℝ) : EReal)) :
    ∃ x₀, ∀ x, C x₀ - μ * x₀ ≤ C x - μ * x :=
  ⟨q + s, fun x => by linarith [forall_sub_le_of_traderProfit_eq hs x]⟩

/-- The finite cost `C x = x²` for `x ≠ 0` and `C 0 = 1`: coercive and bounded below, with
infimum `0` not attained (the counterexample to "for instance when it is coercive" in
Proposition 2). -/
def coerciveNoMinCost (x : ℝ) : ℝ :=
  if x = 0 then 1 else x ^ 2

/-- **Formalization note** (Proposition 2, line 277): "an optimum existing whenever
`x ↦ C(x) - μx` attains its infimum (for instance when it is coercive)" fails for a merely
finite `C`. The cost `coerciveNoMinCost` admits an affine minorant, the belief `μ = 0` lies in
the hull `[-1, 1]` with `C^*(0) < ∞`, and `x ↦ C x - 0 x` is coercive, yet no state has an
optimal fill. -/
theorem coerciveNoMinCost_no_optimal_fill :
    HasAffineMinorant coerciveNoMinCost ∧ (0 : ℝ) ∈ convexHull ℝ (range pmOnePayoff) ∧
      conj coerciveNoMinCost 0 < ⊤ ∧
      Tendsto (fun x => coerciveNoMinCost x - 0 * x) (cocompact ℝ) atTop ∧
      ∀ q, ¬ ∃ s, traderProfit coerciveNoMinCost q 0 =
        ((0 * s - charge coerciveNoMinCost q s : ℝ) : EReal) := by
  have hpos : ∀ x, 0 < coerciveNoMinCost x := fun x => by
    unfold coerciveNoMinCost
    split_ifs with h
    · exact one_pos
    · exact lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h))
  have hge : ∀ x, |x| - 1 ≤ coerciveNoMinCost x := fun x => by
    unfold coerciveNoMinCost
    split_ifs with h
    · subst h
      norm_num
    · nlinarith [sq_abs x, abs_nonneg x]
  have hnomin : ¬ ∃ x₀, ∀ x, coerciveNoMinCost x₀ - 0 * x₀ ≤ coerciveNoMinCost x - 0 * x := by
    rintro ⟨x₀, hx₀⟩
    by_cases h0 : x₀ = 0
    · have := hx₀ (1 / 2)
      norm_num [coerciveNoMinCost, h0] at this
    · have h2 : x₀ / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
      have := hx₀ (x₀ / 2)
      simp only [coerciveNoMinCost, h0, h2, ite_false, zero_mul, sub_zero] at this
      nlinarith [lt_of_le_of_ne (sq_nonneg x₀) (Ne.symm (pow_ne_zero 2 h0))]
  refine ⟨⟨0, 0, fun x => by simpa using (hpos x).le⟩, ?_, ?_, ?_,
    fun q ⟨s, hs⟩ => hnomin (exists_forall_le_of_traderProfit_eq hs)⟩
  · rw [convexHull_range_pmOnePayoff]
    norm_num
  · exact lt_of_le_of_lt (conj_le_coe_iff.2 fun x => by linarith [hpos x])
      (EReal.coe_lt_top 0)
  · refine tendsto_atTop.2 fun b =>
      (tendsto_norm_cocompact_atTop.eventually_ge_atTop (b + 1)).mono fun x hx => ?_
    rw [Real.norm_eq_abs] at hx
    linarith [hge x]

/-- A lower semicontinuous coercive function on `ℝ` attains its infimum. -/
theorem exists_forall_le_of_lowerSemicontinuous_of_tendsto {f : ℝ → ℝ}
    (hf : LowerSemicontinuous f) (hlim : Tendsto f (cocompact ℝ) atTop) :
    ∃ x₀, ∀ x, f x₀ ≤ f x := by
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 (hlim.eventually (eventually_ge_atTop (f 0)))
  obtain ⟨a, -, hamin⟩ := (hf.lowerSemicontinuousOn (K ∪ {0})).exists_isMinOn
    ⟨0, Or.inr rfl⟩ (hK.union isCompact_singleton)
  refine ⟨a, fun x => ?_⟩
  by_cases hx : x ∈ K ∪ {0}
  · exact hamin hx
  · have h0 : f a ≤ f 0 := hamin (Or.inr rfl)
    have hxK : f 0 ≤ f x := hKc fun h => hx (Or.inl h)
    exact h0.trans hxK

/-- **Proposition 2 (i)**, existence repaired: if `C` is lower semicontinuous and
`x ↦ C x - μ x` is coercive, an optimal fill exists from every state. -/
theorem exists_traderProfit_eq_of_lowerSemicontinuous_of_tendsto {C : ℝ → ℝ} {μ : ℝ}
    (hC : LowerSemicontinuous C)
    (hcoer : Tendsto (fun x => C x - μ * x) (cocompact ℝ) atTop) (q : ℝ) :
    ∃ s, traderProfit C q μ = ((μ * s - charge C q s : ℝ) : EReal) := by
  have hf : LowerSemicontinuous fun x => C x - μ * x := by
    have h := hC.add (by fun_prop : Continuous fun x : ℝ => -(μ * x)).lowerSemicontinuous
    simpa only [← sub_eq_add_neg] using h
  exact exists_traderProfit_eq_of_exists_forall_le
    (exists_forall_le_of_lowerSemicontinuous_of_tendsto hf hcoer) q

/-- **Proposition 2 (i)**, existence repaired for a continuous cost: if `C` is continuous and
`x ↦ C x - μ x` is coercive, an optimal fill exists from every state. -/
theorem exists_traderProfit_eq_of_continuous_of_tendsto {C : ℝ → ℝ} {μ : ℝ}
    (hC : Continuous C) (hcoer : Tendsto (fun x => C x - μ * x) (cocompact ℝ) atTop) (q : ℝ) :
    ∃ s, traderProfit C q μ = ((μ * s - charge C q s : ℝ) : EReal) :=
  exists_traderProfit_eq_of_lowerSemicontinuous_of_tendsto hC.lowerSemicontinuous hcoer q

/-- In the bounded regime the repair is automatic: a cost chord-coherent for payoffs `±1` is
1-Lipschitz, hence continuous, so coercivity of `x ↦ C x - μ x` gives an optimal fill from every
state (Proposition 2 (i)). -/
theorem exists_traderProfit_eq_of_chordCoherent_of_tendsto {C : ℝ → ℝ} {μ : ℝ}
    (hC : ChordCoherent pmOnePayoff C)
    (hcoer : Tendsto (fun x => C x - μ * x) (cocompact ℝ) atTop) (q : ℝ) :
    ∃ s, traderProfit C q μ = ((μ * s - charge C q s : ℝ) : EReal) :=
  exists_traderProfit_eq_of_continuous_of_tendsto
    ((chordCoherent_iff_lipschitzWith_one convexHull_range_pmOnePayoff).1 hC).continuous hcoer q

/-- Non-vacuity of the repaired existence statements: `C x = |x|` is chord-coherent for payoffs
`±1` (so continuous) and coercive at `μ = 0`. -/
example (q : ℝ) : ∃ s, traderProfit (fun x => |x|) q 0 =
    ((0 * s - charge (fun x => |x|) q s : ℝ) : EReal) := by
  refine exists_traderProfit_eq_of_chordCoherent_of_tendsto ?_ ?_ q
  · rw [chordCoherent_iff_lipschitzWith_one convexHull_range_pmOnePayoff]
    exact LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  · have h : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop :=
      tendsto_norm_cocompact_atTop.congr fun x => Real.norm_eq_abs x
    simpa using h

/-! ### The example `C x = arctan x` (Section 3) -/

/-- If `C` is bounded above, `C^*(μ) = +∞` for every `μ ≠ 0`. -/
theorem conj_eq_top_of_bddAbove {C : ℝ → ℝ} (hC : BddAbove (range C)) {μ : ℝ} (hμ : μ ≠ 0) :
    conj C μ = ⊤ := by
  obtain ⟨B, hB⟩ := hC
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have e : μ * ((y + B + 1) / μ) = y + B + 1 := by field_simp
  refine lt_iSup_iff.2 ⟨(y + B + 1) / μ, EReal.coe_lt_coe_iff.2 ?_⟩
  have := hB (mem_range_self ((y + B + 1) / μ))
  linarith

/-- If `C` is bounded above, its biconjugate is the constant `-C^*(0)`. -/
theorem biconj_eq_neg_conj_zero_of_bddAbove {C : ℝ → ℝ} (hC : BddAbove (range C)) (x : ℝ) :
    biconj C x = -conj C 0 := by
  apply le_antisymm
  · refine iSup_le fun μ => ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · rw [conj_eq_top_of_bddAbove hC hμ, EReal.sub_top]
      exact bot_le
  · refine le_iSup_of_le 0 ?_
    simp

/-- The arctangent is chord-coherent for payoffs `±1`: it is 1-Lipschitz (Section 3). -/
theorem chordCoherent_arctan : ChordCoherent pmOnePayoff Real.arctan := by
  rw [chordCoherent_iff_lipschitzWith_one convexHull_range_pmOnePayoff]
  refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x => ?_
  have h : deriv Real.arctan x = 1 / (1 + x ^ 2) := by rw [Real.deriv_arctan]
  rw [h, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg x]

/-- `C^*(0) = π/2` for `C = arctan` (Section 3). -/
theorem conj_arctan_zero : conj Real.arctan 0 = ((Real.pi / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · exact conj_le_coe_iff.2 fun x => by linarith [Real.neg_pi_div_two_lt_arctan x]
  · refine le_iSup_iff_forall_lt.2 fun b hb => ?_
    obtain ⟨y, hby, hy⟩ := EReal.exists_between_coe_real hb
    have hy' : y < Real.pi / 2 := EReal.coe_lt_coe_iff.1 hy
    obtain ⟨x, hx⟩ := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show -(Real.pi / 2) < -y by linarith))).exists
    exact ⟨x, hby.trans (EReal.coe_lt_coe_iff.2 (by linarith))⟩

/-- The lower convex envelope of `arctan` is the constant `-π/2` (Section 3). -/
theorem biconj_arctan (x : ℝ) : biconj Real.arctan x = ((-(Real.pi / 2) : ℝ) : EReal) := by
  rw [biconj_eq_neg_conj_zero_of_bddAbove ⟨Real.pi / 2, ?_⟩ x, conj_arctan_zero, EReal.coe_neg]
  rintro _ ⟨y, rfl⟩
  exact (Real.arctan_lt_pi_div_two y).le

/-- **Example** (Section 3, lines 296-301, "Attainment can fail"): the chord-coherent cost
`C x = arctan x` has lower convex envelope the constant `-π/2` and hence an empty contact set;
at `μ = 0` the supremum `C^*(0) = π/2` is not attained by any `x`, and it is approached as
`x → -∞`. -/
theorem arctan_attainment_fails :
    ChordCoherent pmOnePayoff Real.arctan ∧ envelope Real.arctan = (fun _ => -(Real.pi / 2)) ∧
      contactSet Real.arctan = ∅ ∧ conj Real.arctan 0 = ((Real.pi / 2 : ℝ) : EReal) ∧
      (¬ ∃ x, ((0 * x - Real.arctan x : ℝ) : EReal) = conj Real.arctan 0) ∧
      Tendsto (fun x => 0 * x - Real.arctan x) atBot (𝓝 (Real.pi / 2)) := by
  refine ⟨chordCoherent_arctan, ?_, ?_, conj_arctan_zero, ?_, ?_⟩
  · funext x
    rw [envelope, biconj_arctan, EReal.toReal_coe]
  · ext x
    simp only [contactSet, mem_ofPred_eq, biconj_arctan, EReal.coe_eq_coe_iff,
      mem_empty_iff_false, iff_false]
    exact (Real.neg_pi_div_two_lt_arctan x).ne
  · rintro ⟨x, hx⟩
    rw [conj_arctan_zero, EReal.coe_eq_coe_iff] at hx
    linarith [Real.neg_pi_div_two_lt_arctan x]
  · simpa using (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).neg

/-- For `C = arctan` no state and no belief admit an optimal fill: by Proposition 2 (i) it
would land on the empty contact set (Section 3, "When the contact set is empty, statements
about flow landing on contact points ... describe a limit that no fill realizes"). -/
theorem arctan_no_optimal_fill (q μ : ℝ) :
    ¬ ∃ s, traderProfit Real.arctan q μ = ((μ * s - charge Real.arctan q s : ℝ) : EReal) := by
  rintro ⟨s, hs⟩
  have h := add_mem_contactSet_of_traderProfit_eq hs
  rw [arctan_attainment_fails.2.2.1] at h
  exact h

/-! ### Value equivalence (Sections 3 and 9) -/

/-- **Value equivalence** (Section 3, lines 303-306, and Section 9, lines 811-812): the optimal
endpoints of `C` are exactly the envelope-optimal endpoints lying in the contact set,
`argmax_x {μ x - C x} = argmax_x {μ x - Ĉ x} ∩ {C = Ĉ}`. The paper states it within the
proper-envelope class; the identity holds for every finite cost: without an affine minorant both
sides are empty (a maximizer would supply an affine minorant, and the contact set is empty), so
the identity does not depend on the value of `envelope C` there. -/
theorem argmax_eq_argmax_envelope_inter_contactSet (C : ℝ → ℝ) (μ : ℝ) :
    {x | ∀ y, μ * y - C y ≤ μ * x - C x} =
      {x | ∀ y, μ * y - envelope C y ≤ μ * x - envelope C x} ∩ contactSet C := by
  ext x
  constructor
  · intro hx
    have hx' : ∀ y, μ * y - C y ≤ μ * x - C x := hx
    have hcon := mem_contactSet_of_forall_sub_le hx'
    have hC := hasAffineMinorant_of_mem_contactSet hcon
    have hEx : gap C x = 0 := (mem_contactSet_iff_gap_eq_zero hC).1 hcon
    have hmin : ∀ z, μ * z + (C x - μ * x) ≤ C z := fun z => by linarith [hx' z]
    refine ⟨fun y => ?_, hcon⟩
    rw [gap] at hEx
    linarith [affine_le_envelope hmin y]
  · rintro ⟨hx, hcon⟩
    have hx' : ∀ y, μ * y - envelope C y ≤ μ * x - envelope C x := hx
    have hC := hasAffineMinorant_of_mem_contactSet hcon
    have hEx : gap C x = 0 := (mem_contactSet_iff_gap_eq_zero hC).1 hcon
    rw [gap] at hEx
    change ∀ y, μ * y - C y ≤ μ * x - C x
    intro y
    linarith [hx' y, envelope_le hC y]

/-- **Value equivalence** (Section 9, line 811, "`C` and `Ĉ` give the same optimal value"): if
`C` admits an affine minorant, `sup_x [μ x - Ĉ x] = sup_x [μ x - C x]` for every belief `μ`. -/
theorem iSup_sub_envelope_eq {C : ℝ → ℝ} (hC : HasAffineMinorant C) (μ : ℝ) :
    ⨆ x, ((μ * x - envelope C x : ℝ) : EReal) = ⨆ x, ((μ * x - C x : ℝ) : EReal) :=
  congrFun (conj_envelope hC) μ

/-! ### The envelope between contact points (Section 3) -/

/-- A finite cost whose lower convex envelope `|y|` has a kink strictly between two consecutive
contact points (the counterexample to "Between contact points `q₁ < q₂` the envelope is affine"
in Section 3): `C 0 = 1`, `C y = 2 |y| - y²` for `0 < |y| ≤ 1`, and `C y = |y|` for
`|y| > 1`. -/
def kinkedEnvelopeCost (y : ℝ) : ℝ :=
  if y = 0 then 1 else if |y| ≤ 1 then 2 * |y| - y ^ 2 else |y|

/-- `kinkedEnvelopeCost` lies above `|y|`. -/
theorem abs_le_kinkedEnvelopeCost (y : ℝ) : |y| ≤ kinkedEnvelopeCost y := by
  unfold kinkedEnvelopeCost
  split_ifs with h0 h1
  · subst h0
    norm_num
  · nlinarith [abs_nonneg y, sq_abs y]
  · exact le_rfl

/-- `C^*(μ) ≥ 0` for `C = kinkedEnvelopeCost` and `|μ| ≤ 1`: the supremum is approached as
`x → 0`. -/
theorem conj_kinkedEnvelopeCost_nonneg {μ : ℝ} (hμ : |μ| ≤ 1) :
    0 ≤ conj kinkedEnvelopeCost μ := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨β, hcβ, hβ⟩ := EReal.exists_between_coe_real hc
  have hβ' : β < 0 := EReal.coe_neg'.1 hβ
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = min (-β / 6) (1 / 2) := ⟨_, rfl⟩
  have hxpos : 0 < x := hx ▸ lt_min (by linarith) (by norm_num)
  have hx1 : x ≤ 1 / 2 := hx ▸ min_le_right _ _
  have hxβ : x ≤ -β / 6 := hx ▸ min_le_left _ _
  have hC : kinkedEnvelopeCost x = 2 * x - x ^ 2 := by
    unfold kinkedEnvelopeCost
    rw [ite_eq_right hxpos.ne', abs_of_pos hxpos, ite_eq_left (by linarith)]
  have hμ1 : -1 ≤ μ := by linarith [neg_abs_le μ]
  refine hcβ.trans (lt_of_lt_of_le ?_ (coe_le_conj _ μ x))
  rw [EReal.coe_lt_coe_iff, hC]
  nlinarith [sq_nonneg x]

/-- `C^*(μ) = +∞` for `C = kinkedEnvelopeCost` and `|μ| > 1`. -/
theorem conj_kinkedEnvelopeCost_eq_top {μ : ℝ} (hμ : 1 < |μ|) :
    conj kinkedEnvelopeCost μ = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  have hk : 0 < |μ| - 1 := by linarith
  have hk' : |μ| - 1 ≠ 0 := hk.ne'
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (|r| + 1) / (|μ| - 1) + 2 := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := by
    have : 0 ≤ (|r| + 1) / (|μ| - 1) := div_nonneg (by positivity) hk.le
    linarith
  have hRk : |r| + 1 ≤ (|μ| - 1) * R := by
    have e : (|μ| - 1) * ((|r| + 1) / (|μ| - 1)) = |r| + 1 := by field_simp
    rw [hR, mul_add, e]
    nlinarith
  rcases le_or_gt 0 μ with h | h
  · refine lt_iSup_iff.2 ⟨R, EReal.coe_lt_coe_iff.2 ?_⟩
    have hC : kinkedEnvelopeCost R = R := by
      unfold kinkedEnvelopeCost
      rw [ite_eq_right (by linarith), abs_of_pos (by linarith), ite_eq_right (by linarith)]
    rw [hC]
    rw [abs_of_nonneg h] at hRk
    linarith [le_abs_self r]
  · refine lt_iSup_iff.2 ⟨-R, EReal.coe_lt_coe_iff.2 ?_⟩
    have hC : kinkedEnvelopeCost (-R) = R := by
      unfold kinkedEnvelopeCost
      rw [ite_eq_right (by linarith), abs_neg, abs_of_pos (by linarith), ite_eq_right (by linarith)]
    rw [hC]
    rw [abs_of_neg h] at hRk
    linarith [le_abs_self r]

/-- The lower convex envelope of `kinkedEnvelopeCost` is `|y|`. -/
theorem biconj_kinkedEnvelopeCost (y : ℝ) :
    biconj kinkedEnvelopeCost y = ((|y| : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun μ => ?_
    rcases le_or_gt |μ| 1 with hμ | hμ
    · have hle : μ * y ≤ |y| :=
        calc μ * y ≤ |μ * y| := le_abs_self _
          _ = |μ| * |y| := abs_mul μ y
          _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right hμ (abs_nonneg y)
          _ = |y| := one_mul _
      calc ((μ * y : ℝ) : EReal) - conj kinkedEnvelopeCost μ ≤ ((μ * y : ℝ) : EReal) - 0 :=
            EReal.sub_le_sub le_rfl (conj_kinkedEnvelopeCost_nonneg hμ)
        _ = ((μ * y : ℝ) : EReal) := sub_zero _
        _ ≤ ((|y| : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hle
    · rw [conj_kinkedEnvelopeCost_eq_top hμ, EReal.sub_top]
      exact bot_le
  · rcases le_or_gt 0 y with hy | hy
    · have h := affine_le_biconj (C := kinkedEnvelopeCost) (a := 1) (b := 0)
        (fun z => by linarith [abs_le_kinkedEnvelopeCost z, le_abs_self z]) y
      have e : (1 * y + 0 : ℝ) = |y| := by
        rw [abs_of_nonneg hy]
        ring
      rwa [e] at h
    · have h := affine_le_biconj (C := kinkedEnvelopeCost) (a := -1) (b := 0)
        (fun z => by linarith [abs_le_kinkedEnvelopeCost z, neg_abs_le z]) y
      have e : (-1 * y + 0 : ℝ) = |y| := by
        rw [abs_of_neg hy]
        ring
      rwa [e] at h

/-- The contact set of `kinkedEnvelopeCost` is `{y | 1 ≤ |y|}`. -/
theorem contactSet_kinkedEnvelopeCost : contactSet kinkedEnvelopeCost = {y | 1 ≤ |y|} := by
  ext y
  simp only [contactSet, mem_ofPred_eq, biconj_kinkedEnvelopeCost, EReal.coe_eq_coe_iff]
  unfold kinkedEnvelopeCost
  split_ifs with h0 h1
  · subst h0
    norm_num
  · have hpos : 0 < |y| := abs_pos.2 h0
    constructor
    · intro h
      nlinarith [sq_abs y]
    · intro h
      have h' : |y| = 1 := le_antisymm h1 h
      rw [← sq_abs y, h']
      norm_num
  · exact ⟨fun _ => (not_le.1 h1).le, fun _ => rfl⟩

/-- **Formalization note** (Section 3, lines 321-323): "Between contact points `q₁ < q₂` the
envelope is affine with a single supporting slope" fails for a merely finite cost.
`kinkedEnvelopeCost` admits an affine minorant, `-1` and `1` are contact points with no contact
point between them, yet its lower convex envelope is `|y|`, which is not affine on `[-1, 1]`. The
cost is discontinuous at `0`; `envelope_eq_chord_of_continuous` is the repaired statement. -/
theorem kinkedEnvelopeCost_not_affine_between_contact :
    HasAffineMinorant kinkedEnvelopeCost ∧ envelope kinkedEnvelopeCost = (fun y => |y|) ∧
      (-1 : ℝ) ∈ contactSet kinkedEnvelopeCost ∧ (1 : ℝ) ∈ contactSet kinkedEnvelopeCost ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, x ∉ contactSet kinkedEnvelopeCost) ∧
      ¬ ∃ a b : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, envelope kinkedEnvelopeCost y = a * y + b := by
  have henv : envelope kinkedEnvelopeCost = (fun y => |y|) := by
    funext y
    rw [envelope, biconj_kinkedEnvelopeCost, EReal.toReal_coe]
  refine ⟨⟨0, 0, fun y => by linarith [abs_le_kinkedEnvelopeCost y, abs_nonneg y]⟩, henv,
    ?_, ?_, ?_, ?_⟩
  · rw [contactSet_kinkedEnvelopeCost]
    norm_num
  · rw [contactSet_kinkedEnvelopeCost]
    norm_num
  · intro x hx
    rw [contactSet_kinkedEnvelopeCost, mem_ofPred_eq, not_le]
    exact abs_lt.2 hx
  · rintro ⟨a, b, h⟩
    have h1 := h (-1) (by norm_num)
    have h2 := h 0 (by norm_num)
    have h3 := h 1 (by norm_num)
    simp only [henv] at h1 h2 h3
    norm_num at h1 h2 h3
    linarith

/-- **Section 3, lines 321-323, repaired** ("Between contact points `q₁ < q₂` the envelope is
affine with a single supporting slope `μ₀`"): if `C` is continuous and admits an affine minorant,
then on any interval `[q₁, q₂]` with no contact point strictly inside, the lower convex envelope
is affine: it is its chord, of slope `μ₀ = (Ĉ q₂ - Ĉ q₁) / (q₂ - q₁)`. The endpoints need not be
contact points. -/
theorem envelope_eq_chord_of_continuous {C : ℝ → ℝ} (hC : Continuous C)
    (hmin : HasAffineMinorant C) {q₁ q₂ : ℝ} (hq : q₁ < q₂)
    (hgap : ∀ x ∈ Ioo q₁ q₂, x ∉ contactSet C) {y : ℝ} (hy : y ∈ Icc q₁ q₂) :
    envelope C y =
      envelope C q₁ + (envelope C q₂ - envelope C q₁) / (q₂ - q₁) * (y - q₁) := by
  have hconv := convexOn_envelope hmin
  have hcont : Continuous (envelope C) :=
    continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hconv)
  have hd : 0 < q₂ - q₁ := sub_pos.2 hq
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (envelope C q₂ - envelope C q₁) / (q₂ - q₁) := ⟨_, rfl⟩
  have hmq : m * (q₂ - q₁) = envelope C q₂ - envelope C q₁ := by
    rw [hm]
    field_simp
  rw [← hm]
  -- the defect `h z` of the envelope below its chord over `[q₁, q₂]`
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, ∀ z, h z = envelope C q₁ + m * (z - q₁) - envelope C z :=
    ⟨_, fun _ => rfl⟩
  have hhc : Continuous h := by
    rw [show h = fun z => envelope C q₁ + m * (z - q₁) - envelope C z from funext hh]
    fun_prop
  have hh₁ : h q₁ = 0 := by
    rw [hh]
    ring
  have hh₂ : h q₂ = 0 := by
    rw [hh]
    linarith [hmq]
  have hh_nonneg : ∀ z ∈ Icc q₁ q₂, 0 ≤ h z := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hz₁
    · rw [hh₁]
    rcases hz.2.eq_or_lt with rfl | hz₂
    · rw [hh₂]
    have key := ConvexOn.secant_mono_aux1 hconv (mem_univ q₁) (mem_univ q₂) hz₁ hz₂
    have h2 : m * (q₂ - q₁) * (z - q₁) = (envelope C q₂ - envelope C q₁) * (z - q₁) := by
      rw [hmq]
    have h1 : (q₂ - q₁) * 0 ≤ (q₂ - q₁) * h z := by
      rw [hh]
      nlinarith [key, h2]
    exact le_of_mul_le_mul_left h1 hd
  by_contra hne
  have hy0 : 0 < h y := lt_of_le_of_ne (hh_nonneg y hy) fun h0 => hne (by linarith [hh y])
  -- a point `x` where the defect is maximal, and the supporting line `ℓ` of slope `m` there
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hq.le) hhc.continuousOn
  have hxpos : 0 < h x := lt_of_lt_of_le hy0 (hxmax hy)
  have hxq₁ : q₁ < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  have hxq₂ : x < q₂ := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
  have hgx : ∀ z, envelope C z - (envelope C x + m * (z - x)) = h x - h z := fun z => by
    rw [hh, hh]
    ring
  have hright : ∀ z, q₂ ≤ z → h x ≤ envelope C z - (envelope C x + m * (z - x)) := by
    intro z hz
    rcases hz.eq_or_lt with rfl | hz'
    · rw [hgx, hh₂, sub_zero]
    have key := ConvexOn.secant_mono_aux1 hconv (mem_univ x) (mem_univ z) hxq₂ hz'
    have hH := hgx q₂
    rw [hh₂, sub_zero] at hH
    have h1 : (z - x) * h x ≤ (q₂ - x) * (envelope C z - (envelope C x + m * (z - x))) := by
      rw [← hH]
      nlinarith [key]
    have h2 : (q₂ - x) * h x ≤ (z - x) * h x :=
      mul_le_mul_of_nonneg_right (by linarith) hxpos.le
    exact le_of_mul_le_mul_left (h2.trans h1) (by linarith)
  have hleft : ∀ z, z ≤ q₁ → h x ≤ envelope C z - (envelope C x + m * (z - x)) := by
    intro z hz
    rcases hz.eq_or_lt with rfl | hz'
    · rw [hgx, hh₁, sub_zero]
    have key := ConvexOn.secant_mono_aux1 hconv (mem_univ z) (mem_univ x) hz' hxq₁
    have hH := hgx q₁
    rw [hh₁, sub_zero] at hH
    have h1 : (x - z) * h x ≤ (x - q₁) * (envelope C z - (envelope C x + m * (z - x))) := by
      rw [← hH]
      nlinarith [key]
    have h2 : (x - q₁) * h x ≤ (x - z) * h x :=
      mul_le_mul_of_nonneg_right (by linarith) hxpos.le
    exact le_of_mul_le_mul_left (h2.trans h1) (by linarith)
  -- `C - ℓ` attains `0` on `[q₁, q₂]`, else `ℓ + δ` would be an affine minorant above `Ĉ x`
  obtain ⟨z₀, hz₀, hz₀min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hq.le)
    (show Continuous fun z => C z - (envelope C x + m * (z - x)) by fun_prop).continuousOn
  have hzero : C z₀ - (envelope C x + m * (z₀ - x)) ≤ 0 := by
    by_contra hcon
    replace hcon := not_le.1 hcon
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (C z₀ - (envelope C x + m * (z₀ - x))) (h x) :=
      ⟨_, rfl⟩
    have hδ₁ : δ ≤ C z₀ - (envelope C x + m * (z₀ - x)) := hδ ▸ min_le_left _ _
    have hδ₂ : δ ≤ h x := hδ ▸ min_le_right _ _
    have hδpos : 0 < δ := hδ ▸ lt_min hcon hxpos
    have hminor : ∀ z, m * z + (envelope C x - m * x + δ) ≤ C z := by
      intro z
      by_cases hz : z ∈ Icc q₁ q₂
      · have hle : C z₀ - (envelope C x + m * (z₀ - x)) ≤ C z - (envelope C x + m * (z - x)) :=
          hz₀min hz
        linarith
      · have hEz := envelope_le hmin z
        rw [mem_Icc, not_and_or] at hz
        rcases hz with hz | hz
        · linarith [hleft z (not_le.1 hz).le]
        · linarith [hright z (not_le.1 hz).le]
    linarith [affine_le_envelope hminor x]
  have hz₀x : h z₀ = h x := by
    have h3 : h z₀ ≤ h x := hxmax hz₀
    linarith [envelope_le hmin z₀, hgx z₀]
  have hz₀c : z₀ ∈ contactSet C := by
    rw [mem_contactSet_iff_gap_eq_zero hmin, gap]
    linarith [envelope_le hmin z₀, hgx z₀]
  have hz₀Ioo : z₀ ∈ Ioo q₁ q₂ := by
    refine ⟨lt_of_le_of_ne hz₀.1 ?_, lt_of_le_of_ne hz₀.2 ?_⟩
    · rintro rfl
      linarith
    · rintro rfl
      linarith
  exact hgap z₀ hz₀Ioo hz₀c

/-- In the bounded regime the repair is automatic: a cost chord-coherent for payoffs `±1` is
1-Lipschitz, hence continuous, so between contact points its lower convex envelope is affine
(Section 3, lines 321-323). -/
theorem envelope_eq_chord_of_chordCoherent {C : ℝ → ℝ} (hC : ChordCoherent pmOnePayoff C)
    (hmin : HasAffineMinorant C) {q₁ q₂ : ℝ} (hq : q₁ < q₂)
    (hgap : ∀ x ∈ Ioo q₁ q₂, x ∉ contactSet C) {y : ℝ} (hy : y ∈ Icc q₁ q₂) :
    envelope C y =
      envelope C q₁ + (envelope C q₂ - envelope C q₁) / (q₂ - q₁) * (y - q₁) :=
  envelope_eq_chord_of_continuous
    ((chordCoherent_iff_lipschitzWith_one convexHull_range_pmOnePayoff).1 hC).continuous hmin hq
    hgap hy

/-- Non-vacuity of `envelope_eq_chord_of_chordCoherent`: the chord-coherent cost `arctan` has an
affine minorant and an empty contact set, so its envelope is affine on `[0, 1]`. -/
example : envelope Real.arctan (1 / 2) =
    envelope Real.arctan 0 + (envelope Real.arctan 1 - envelope Real.arctan 0) / (1 - 0) *
      (1 / 2 - 0) :=
  envelope_eq_chord_of_chordCoherent chordCoherent_arctan
    ⟨0, -(Real.pi / 2), fun x => by linarith [Real.neg_pi_div_two_lt_arctan x]⟩ one_pos
    (fun x _ => by rw [arctan_attainment_fails.2.2.1]; exact Set.notMem_empty x)
    (by norm_num)

/-! ### The double well and the convexity of `C^*` (Section 3) -/

/-- **Double-well trade costs** (Section 3, lines 329-332): for the symmetric double well
`C y = α min (|y - c|, |y + c|)` of Proposition 9 with `c ≥ 0`, the full trade from `-c` to `c`
costs nothing, `C c - C (-c) = 0`, while the half trade from `-c` to `0` costs
`C 0 - C (-c) = α c`. -/
theorem doubleWell_trade_costs (α : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    charge (fun y => α * min |y - c| |y + c|) (-c) (2 * c) = 0 ∧
      charge (fun y => α * min |y - c| |y + c|) (-c) c = α * c := by
  have hc1 : min |c - c| |c + c| = 0 := by
    rw [sub_self, abs_zero]
    exact min_eq_left (abs_nonneg _)
  have hc2 : min |-c - c| |-c + c| = 0 := by
    rw [neg_add_cancel, abs_zero]
    exact min_eq_right (abs_nonneg _)
  have hc0 : min |0 - c| |0 + c| = c := by
    rw [zero_sub, zero_add, abs_neg, min_self, abs_of_nonneg hc]
  have hc2' : min |-c - c| |(0 : ℝ)| = 0 := by
    rw [abs_zero]
    exact min_eq_right (abs_nonneg _)
  constructor
  · rw [charge, show -c + 2 * c = c by ring]
    simp only [hc1, hc2, mul_zero, sub_zero]
  · rw [charge, neg_add_cancel]
    simp only [hc0, hc2', mul_zero, sub_zero]

/-- **Between contact points the envelope is affine**, tested on the symmetric double well
`C y = α min (|y - c|, |y + c|)` with `0 < α ≤ 1` and `c > 0` (Section 3, lines 321-323 and
329-332): the cost is chord-coherent for payoffs `±1`, `-c` and `c` are contact points, no point
strictly between them is, and on `[-c, c]` the envelope is the chord between them
(`envelope_eq_chord_of_chordCoherent`). -/
theorem doubleWell_envelope_eq_chord {α c : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c) :
    ChordCoherent pmOnePayoff (fun y => α * min |y - c| |y + c|) ∧
      -c ∈ contactSet (fun y => α * min |y - c| |y + c|) ∧
      c ∈ contactSet (fun y => α * min |y - c| |y + c|) ∧
      (∀ x ∈ Ioo (-c) c, x ∉ contactSet (fun y => α * min |y - c| |y + c|)) ∧
      ∀ y ∈ Icc (-c) c, envelope (fun y => α * min |y - c| |y + c|) y =
        envelope (fun y => α * min |y - c| |y + c|) (-c) +
          (envelope (fun y => α * min |y - c| |y + c|) c -
            envelope (fun y => α * min |y - c| |y + c|) (-c)) / (c - -c) * (y - -c) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ → ℝ, C = fun y => α * min |y - c| |y + c| := ⟨_, rfl⟩
  rw [← hC]
  have hCy : ∀ y, C y = α * min |y - c| |y + c| := fun y => by rw [hC]
  have hmin : ∀ y, 0 * y + 0 ≤ C y := fun y => by
    have := mul_nonneg hα.le (le_min (abs_nonneg (y - c)) (abs_nonneg (y + c)))
    rw [hCy]
    linarith
  have hlip : ∀ x y : ℝ, |(min |x - c| |x + c| - min |y - c| |y + c|)| ≤ |x - y| :=
    fun x y => by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
      · simpa using abs_abs_sub_abs_le_abs_sub (x - c) (y - c)
      · simpa using abs_abs_sub_abs_le_abs_sub (x + c) (y + c)
  have hcoh : ChordCoherent pmOnePayoff C := by
    rw [chordCoherent_iff_lipschitzWith_one convexHull_range_pmOnePayoff]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, hCy, hCy, ← mul_sub, abs_mul,
      abs_of_pos hα]
    calc α * |(min |x - c| |x + c| - min |y - c| |y + c|)| ≤ 1 * |x - y| :=
          mul_le_mul hα1 (hlip x y) (abs_nonneg _) zero_le_one
      _ = |x - y| := one_mul _
  have hcontact : ∀ x, C x = 0 → x ∈ contactSet C := fun x hx => by
    change biconj C x = (C x : EReal)
    refine le_antisymm (biconj_le C x) ?_
    rw [hx]
    simpa using affine_le_biconj hmin x
  have hCc : C c = 0 := by
    rw [hCy, sub_self, abs_zero, min_eq_left (abs_nonneg _), mul_zero]
  have hCnc : C (-c) = 0 := by
    rw [hCy, neg_add_cancel, abs_zero, min_eq_right (abs_nonneg _), mul_zero]
  have hgap : ∀ x ∈ Ioo (-c) c, x ∉ contactSet C := by
    intro x hx hcon
    have hseg : x ∈ segment ℝ (-c) c := by
      rw [segment_eq_Icc (by linarith)]
      exact Ioo_subset_Icc_self hx
    have henv := (convexOn_envelope ⟨0, 0, hmin⟩).le_on_segment (mem_univ _) (mem_univ _) hseg
    have h1 : envelope C (-c) ≤ 0 := (envelope_le ⟨0, 0, hmin⟩ (-c)).trans_eq hCnc
    have h2 : envelope C c ≤ 0 := (envelope_le ⟨0, 0, hmin⟩ c).trans_eq hCc
    have hpos : 0 < C x := by
      rw [hCy]
      refine mul_pos hα (lt_min ?_ ?_)
      · exact abs_pos.2 (sub_ne_zero.2 hx.2.ne)
      · exact abs_pos.2 (by linarith [hx.1] : (0 : ℝ) < x + c).ne'
    have hEx : gap C x = 0 := (mem_contactSet_iff_gap_eq_zero ⟨0, 0, hmin⟩).1 hcon
    rw [gap] at hEx
    linarith [max_le h1 h2]
  exact ⟨hcoh, hcontact _ hCnc, hcontact _ hCc, hgap, fun y hy =>
    envelope_eq_chord_of_chordCoherent hcoh ⟨0, 0, hmin⟩ (by linarith) hgap hy⟩

/-- **`C^*` is convex** (Section 3, line 335): the conjugate is convex on its effective domain
`{μ | C^*(μ) < ∞}`, which is itself convex. -/
theorem convexOn_conj (C : ℝ → ℝ) :
    ConvexOn ℝ {μ | conj C μ ≠ ⊤} (fun μ => (conj C μ).toReal) := by
  have key : ∀ μ₁ μ₂ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → conj C μ₁ ≠ ⊤ → conj C μ₂ ≠ ⊤ →
      conj C (a * μ₁ + b * μ₂) ≤
        ((a * (conj C μ₁).toReal + b * (conj C μ₂).toReal : ℝ) : EReal) := by
    intro μ₁ μ₂ a b ha hb hab h₁ h₂
    refine conj_le_coe_iff.2 fun x => ?_
    have e₁ : μ₁ * x - C x ≤ (conj C μ₁).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal h₁ (conj_ne_bot C μ₁)]
      exact coe_le_conj C μ₁ x
    have e₂ : μ₂ * x - C x ≤ (conj C μ₂).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal h₂ (conj_ne_bot C μ₂)]
      exact coe_le_conj C μ₂ x
    have e : (a * μ₁ + b * μ₂) * x - C x = a * (μ₁ * x - C x) + b * (μ₂ * x - C x) := by
      linear_combination (C x) * hab
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left e₁ ha, mul_le_mul_of_nonneg_left e₂ hb]
  refine ⟨fun μ₁ h₁ μ₂ h₂ a b ha hb hab => ?_, fun μ₁ h₁ μ₂ h₂ a b ha hb hab => ?_⟩
  · have hk := key μ₁ μ₂ a b ha hb hab h₁ h₂
    change conj C (a • μ₁ + b • μ₂) ≠ ⊤
    rw [smul_eq_mul, smul_eq_mul]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hk
  · have hk := key μ₁ μ₂ a b ha hb hab h₁ h₂
    have hne : conj C (a * μ₁ + b * μ₂) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hk
    simp only [smul_eq_mul]
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne (conj_ne_bot C _)]
    exact hk

/-! ### The last claim of Lemma 5 (Section 5) -/

/-- **Lemma 5**, last claim, first step (Section 5, lines 447-449, "off the contact set
Proposition 2 gives every belief a strictly positive frictionless profit"): off the contact set,
every belief `μ` has a strictly profitable frictionless trade, `C (q + s) - C q < μ s` for some
`s`. The paper assumes chord coherence and that Proposition 2's supremum is attained; neither
is needed, nor is an affine minorant (without one, `Π_C(q, μ) = +∞`). -/
theorem exists_charge_lt_of_not_mem_contactSet {C : ℝ → ℝ} {q : ℝ} (hq : q ∉ contactSet C)
    (μ : ℝ) : ∃ s, charge C q s < μ * s := by
  have hpos : (0 : EReal) < traderProfit C q μ := by
    by_cases hC : HasAffineMinorant C
    · have hgap : 0 < gap C q := lt_of_le_of_ne (gap_nonneg hC q)
        fun h => hq ((mem_contactSet_iff_gap_eq_zero hC).2 h.symm)
      have h0 : (0 : EReal) ≤ traderProfit (envelope C) q μ :=
        le_iSup_of_le 0 (by simp [charge])
      rw [traderProfit_eq_envelope_add_gap hC]
      calc (0 : EReal) < (gap C q : EReal) := EReal.coe_pos.2 hgap
        _ = 0 + (gap C q : EReal) := (zero_add _).symm
        _ ≤ traderProfit (envelope C) q μ + (gap C q : EReal) := add_le_add h0 le_rfl
    · rw [traderProfit_eq_conj_sub_add, conj_eq_top_of_not_hasAffineMinorant hC,
        EReal.top_sub_coe, EReal.top_add_coe]
      exact EReal.zero_lt_top
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 hpos
  exact ⟨s, by linarith [EReal.coe_pos.1 hs]⟩

/-- **Lemma 5**, last claim (Section 5, line 437, "If `C` is chord-coherent and Proposition 2's
supremum is attained, then off the contact set `Δ_q > 0`"): off the contact set the one-sided
chord-slope bounds are strictly ordered, `sup_{s<0} d_q(s) > inf_{s>0} d_q(s)`, as extended
reals. Neither chord coherence, nor attainment, nor an affine minorant is needed. -/
theorem iInf_chordSlope_lt_iSup_chordSlope {C : ℝ → ℝ} {q : ℝ} (hq : q ∉ contactSet C) :
    (⨅ s ∈ Ioi (0 : ℝ), (chordSlope C q s : EReal)) <
      ⨆ s ∈ Iio (0 : ℝ), (chordSlope C q s : EReal) := by
  by_contra hle
  rw [not_lt] at hle
  have hL : (⨆ s ∈ Iio (0 : ℝ), (chordSlope C q s : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (chordSlope C q (-1)))
      (le_iSup₂_of_le (-1 : ℝ) (by norm_num : (-1 : ℝ) ∈ Iio 0) le_rfl)
  have hU : (⨅ s ∈ Ioi (0 : ℝ), (chordSlope C q s : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (chordSlope C q 1))
      (iInf₂_le_of_le (1 : ℝ) (by norm_num : (1 : ℝ) ∈ Ioi 0) le_rfl)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, (⨆ s ∈ Iio (0 : ℝ), (chordSlope C q s : EReal)) = μ :=
    ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top hU hle) hL).symm⟩
  obtain ⟨s, hs⟩ := exists_charge_lt_of_not_mem_contactSet hq μ
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have h1 : (chordSlope C q s : EReal) ≤ μ := by
      rw [← hμ]
      exact le_iSup₂_of_le s hneg le_rfl
    rw [EReal.coe_le_coe_iff, chordSlope, div_le_iff_of_neg hneg] at h1
    linarith
  · simp [charge] at hs
  · have h1 : (μ : EReal) ≤ chordSlope C q s := by
      rw [← hμ]
      exact hle.trans (iInf₂_le_of_le s hpos le_rfl)
    rw [EReal.coe_le_coe_iff, chordSlope, le_div_iff₀ hpos] at h1
    linarith

/-- **Lemma 5**, last claim, in the paper's notation: off the contact set
`Δ_q = sup_{s<0} d_q(s) - inf_{s>0} d_q(s) > 0`, as an extended real. -/
theorem zero_lt_iSup_chordSlope_sub_iInf {C : ℝ → ℝ} {q : ℝ} (hq : q ∉ contactSet C) :
    0 < (⨆ s ∈ Iio (0 : ℝ), (chordSlope C q s : EReal)) -
      ⨅ s ∈ Ioi (0 : ℝ), (chordSlope C q s : EReal) :=
  EReal.sub_pos.2 (iInf_chordSlope_lt_iSup_chordSlope hq)

/-! ### The example `C q = a sin q` (Section 5) -/

/-- `C^*(0) = a` for `C q = a sin q` with `a > 0`, attained at `q = -π/2` (Section 5). -/
theorem conj_mul_sin_zero {a : ℝ} (ha : 0 < a) :
    conj (fun q => a * Real.sin q) 0 = (a : EReal) := by
  apply le_antisymm
  · exact conj_le_coe_iff.2 fun x => by nlinarith [Real.neg_one_le_sin x]
  · refine le_trans (le_of_eq ?_) (coe_le_conj _ 0 (-(Real.pi / 2)))
    rw [EReal.coe_eq_coe_iff]
    simp [Real.sin_neg, Real.sin_pi_div_two]

/-- **Example** (Section 5, lines 462-464): for `a > 0` the lower convex envelope of
`C q = a sin q` is the constant `-a`. -/
theorem envelope_mul_sin {a : ℝ} (ha : 0 < a) :
    envelope (fun q => a * Real.sin q) = fun _ => -a := by
  funext x
  rw [envelope, biconj_eq_neg_conj_zero_of_bddAbove ⟨a, ?_⟩ x, conj_mul_sin_zero ha,
    ← EReal.coe_neg, EReal.toReal_coe]
  rintro _ ⟨y, rfl⟩
  change a * Real.sin y ≤ a
  nlinarith [Real.sin_le_one y]

/-- **Example** (Section 5, line 463): for `a > 0` the state `q = 0` of `C q = a sin q` sits `a`
above its flat envelope, `g(0) = a`. -/
theorem gap_mul_sin_zero {a : ℝ} (ha : 0 < a) : gap (fun q => a * Real.sin q) 0 = a := by
  rw [gap, envelope_mul_sin ha]
  simp

/-- For `a > 0` the state `q = 0` of `C q = a sin q` lies off the contact set (Section 5). -/
theorem zero_not_mem_contactSet_mul_sin {a : ℝ} (ha : 0 < a) :
    (0 : ℝ) ∉ contactSet (fun q => a * Real.sin q) := by
  have hC : HasAffineMinorant (fun q => a * Real.sin q) :=
    ⟨0, -a, fun x => by nlinarith [Real.neg_one_le_sin x]⟩
  rw [mem_contactSet_iff_gap_eq_zero hC, gap_mul_sin_zero ha]
  exact ha.ne'

/-- For `C q = a sin q` with `a > 0` every belief has a strictly profitable frictionless trade at
the state `q = 0` (Section 5, line 464, "though every belief profits there frictionlessly"), by
the last claim of Lemma 5. -/
theorem mul_sin_exists_charge_lt {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    ∃ s, charge (fun q => a * Real.sin q) 0 s < μ * s :=
  exists_charge_lt_of_not_mem_contactSet (zero_not_mem_contactSet_mul_sin ha) μ

/-- Non-vacuity of the last claim of Lemma 5: the state `q = 0` of `C q = sin q` is off the
contact set, so there `sup_{s<0} d_0(s) > inf_{s>0} d_0(s)`. -/
example : (⨅ s ∈ Ioi (0 : ℝ), (chordSlope (fun q => 1 * Real.sin q) 0 s : EReal)) <
    ⨆ s ∈ Iio (0 : ℝ), (chordSlope (fun q => 1 * Real.sin q) 0 s : EReal) :=
  iInf_chordSlope_lt_iSup_chordSlope (zero_not_mem_contactSet_mul_sin one_pos)

end Papers.arxiv_2611_00502
