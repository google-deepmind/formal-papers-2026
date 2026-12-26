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
public import Papers.arxiv_2611_00502.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Data.Fintype.Order

/-!
# Coherence is a chord condition, and arbitrage depth

This file formalizes Sections 1, 2 and 4 of arXiv:2611.00502v1 (P. Cotton, *Non-Convex Market
Makers*) and the arbitrage-depth formula of Section 9.

## Main results

* `noArbitrage_zero_iff_worstPayoff_le_charge`: **Proposition 1** (no-arbitrage without
  convexity) for finitely many outcomes, `C (q + s) - C q ≥ min_ω φ ω * s`, with
  `exists_worstPayoff_eq` (the minimum is attained) and `convexHull_range_eq_Icc` (the payoff
  hull is `[min φ, max φ]`).
* `noArbitrage_iff_chordCoherent`: **Proposition 1**, chord-slope form. It holds for every
  outcome type, finite or not.
* `noArbitrage_bounded_iff_lipschitzWith`: the bounded regime `φ ω = ω ∈ [-1, 1]` of Section 1,
  where no-arbitrage is the 1-Lipschitz property ("scalar: `C` is 1-Lipschitz").
* `roundTrip_charge_eq_zero`, `sum_charge_closedPath_eq_zero`: round trips are refunds for any
  cost (Section 2).
* `sin_div_two_coherent_not_convex`: a coherent non-convex maker (Section 2).
* `noArbitrage_of_exitsHullByAtMost`: **Proposition 3** (fees buy bounded incoherence).
* `noArbitrage_bounded_of_exitsHullByAtMost`, `noArbitrage_bounded_iff_arbitrageDepth_le`,
  `isLeast_arbitrageDepth_bounded`: Proposition 3, the friction characterization and the
  smallest admissible `ε` in the bounded regime `φ ω = ω ∈ [-1, 1]`, an infinite outcome set
  (`worstPayoff_bounded`: the worst payoff there is `-|s|`).
* `arbitrageDepth`, `arbitrageDepth_eq_iInf`, `isLeast_arbitrageDepth`: the arbitrage depth of
  Section 4, defined by the supremum formula of Section 9, is the smallest admissible `ε` in
  Proposition 3.
* `noArbitrage_iff_arbitrageDepth_le`: the friction characterization of Section 9: a cost admits
  a coherent implementation under the friction `f ≥ 0` exactly when its arbitrage depth is at
  most `f`; `chordCoherent_iff_arbitrageDepth_eq_zero` is its case `f = 0`.
* `hullInfInner_eq_iInf`, `vectorNoArbitrage_iff_vectorArbitrageDepth_le`,
  `vectorArbitrageDepth_real`: the vector version of the arbitrage depth (Section 9) for payoff
  vectors in a real inner product space, and its agreement with the scalar depth on `ℝ`.

## Formalization notes

* The paper does not assume finitely many outcomes, and its bounded regime `ω ∈ [-1, 1]` is
  infinite. What the displayed form of Proposition 1, Proposition 3 and the friction
  characterization use is that every worst payoff `min_ω φ ω * s` is attained; the `_of_attained`
  versions assume exactly that, and the versions for finitely many outcomes
  (`[Finite Ω] [Nonempty Ω]`) and for the bounded regime (`_bounded`) follow. The chord-slope
  form of Proposition 1 needs no such hypothesis: it holds for every outcome type, because a
  point of the convex hull of the payoffs lies between two payoffs.
* The arbitrage depth is the smallest admissible `ε ≥ 0` in Proposition 3, not the smallest real
  `ε`: for a cost whose chord slopes stay strictly inside the hull the hypothesis also holds for
  some `ε < 0`, while the positive part `[·]_+` in the formula of Section 9 makes the depth `0`
  (`exitsHullByAtMost_neg_one_of_zero_cost`). The friction characterization accordingly needs
  `f ≥ 0`.

The prose of Sections 1, 2 and 4 that carries no mathematical claim (the comparison with the
axiomatics of Abernethy et al., the transaction-cost literature, and the reading of the spread)
is not formalized.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2611_00502

open Set

variable {Ω : Type*}

/-! ### Unfolding no-arbitrage -/

/-- No-arbitrage at fee `f`, unfolded (Section 2): from every state `q`, every fill `s` breaks even
or loses in some outcome, `φ ω * s ≤ C (q + s) - C q + f |s|`. -/
theorem noArbitrage_iff_forall_exists_le {φ : Ω → ℝ} {C : ℝ → ℝ} {f : ℝ} :
    NoArbitrage φ C f ↔ ∀ q s, ∃ ω, φ ω * s ≤ charge C q s + f * |s| := by
  simp only [NoArbitrage, IsSureProfit, fillProfit, not_forall, not_lt]
  refine forall₂_congr fun q s => exists_congr fun ω => ?_
  constructor <;> intro h <;> linarith

/-! ### Round trips (Section 2) -/

/-- **Round trips are refunds** (Section 2): a fill of `s` shares from state `q` followed by its
reversal is charged nothing in total, for any cost `C`, convex or not. -/
theorem roundTrip_charge_eq_zero (C : ℝ → ℝ) (q s : ℝ) :
    charge C q s + charge C (q + s) (-s) = 0 := by
  simp only [charge, add_neg_cancel_right]
  ring

/-- Path independence (Section 2): along a path of inventory states `q 0, q 1, …, q n`, the
charges of the successive fills `q (i + 1) - q i` telescope to `C (q n) - C (q 0)`. -/
theorem sum_charge_path_eq (C : ℝ → ℝ) (q : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, charge C (q i) (q (i + 1) - q i) = C (q n) - C (q 0) := by
  have h : ∀ i, charge C (q i) (q (i + 1) - q i) = C (q (i + 1)) - C (q i) := fun i => by
    simp [charge]
  simp only [h]
  exact Finset.sum_range_sub (fun i => C (q i)) n

/-- **Round trips are refunds** (Section 2): for any cost `C`, convex or not, the charges along a
closed path of inventory states (`q n = q 0`) sum to zero, because the charge telescopes. -/
theorem sum_charge_closedPath_eq_zero (C : ℝ → ℝ) (q : ℕ → ℝ) (n : ℕ) (hq : q n = q 0) :
    ∑ i ∈ Finset.range n, charge C (q i) (q (i + 1) - q i) = 0 := by
  rw [sum_charge_path_eq, hq, sub_self]

/-! ### Proposition 1 with attained worst payoffs -/

/-- A worst payoff attained at `ω₀`: then `ω₀` minimizes the payoff `φ ω * s` of the position
`s`. -/
theorem le_of_worstPayoff_eq {φ : Ω → ℝ} {s : ℝ} {ω₀ : Ω}
    (h : worstPayoff φ s = ((φ ω₀ * s : ℝ) : EReal)) (ω : Ω) : φ ω₀ * s ≤ φ ω * s := by
  have hle : worstPayoff φ s ≤ ((φ ω * s : ℝ) : EReal) :=
    iInf_le (fun ω => ((φ ω * s : ℝ) : EReal)) ω
  rw [h] at hle
  exact EReal.coe_le_coe_iff.1 hle

/-- An outcome `ω₀` minimizing the payoff of the position `s` attains the worst payoff. -/
theorem worstPayoff_eq_of_forall_le {φ : Ω → ℝ} {s : ℝ} {ω₀ : Ω}
    (h : ∀ ω, φ ω₀ * s ≤ φ ω * s) : worstPayoff φ s = ((φ ω₀ * s : ℝ) : EReal) :=
  le_antisymm (iInf_le (fun ω => ((φ ω * s : ℝ) : EReal)) ω₀)
    (le_iInf fun ω => EReal.coe_le_coe_iff.2 (h ω))

/-- When the worst payoff `min_ω φ ω * s` is attained, it is at most `c` exactly when some outcome
pays at most `c` on the position `s`. -/
theorem worstPayoff_le_coe_iff_of_exists_eq {φ : Ω → ℝ} {s c : ℝ}
    (hatt : ∃ ω₀, worstPayoff φ s = ((φ ω₀ * s : ℝ) : EReal)) :
    worstPayoff φ s ≤ (c : EReal) ↔ ∃ ω, φ ω * s ≤ c := by
  obtain ⟨ω₀, h₀⟩ := hatt
  rw [h₀, EReal.coe_le_coe_iff]
  exact ⟨fun h => ⟨ω₀, h⟩, fun ⟨ω, hω⟩ => (le_of_worstPayoff_eq h₀ ω).trans hω⟩

/-- **Proposition 1** (no-arbitrage without convexity), displayed form with a proportional fee,
whenever every worst payoff `min_ω φ ω * s` is attained (as for finitely many outcomes, and in the
bounded regime of Section 1): no state admits a sure-profit fill at fee `f` if and only if
`C (q + s) - C q + f |s| ≥ min_ω φ ω * s` for all `q, s`. -/
theorem noArbitrage_iff_worstPayoff_le_of_attained {φ : Ω → ℝ} {C : ℝ → ℝ} {f : ℝ}
    (hatt : ∀ s, ∃ ω, worstPayoff φ s = ((φ ω * s : ℝ) : EReal)) :
    NoArbitrage φ C f ↔ ∀ q s, worstPayoff φ s ≤ ((charge C q s + f * |s| : ℝ) : EReal) := by
  rw [noArbitrage_iff_forall_exists_le]
  exact forall₂_congr fun q s => (worstPayoff_le_coe_iff_of_exists_eq (hatt s)).symm

/-- **Proposition 1** (no-arbitrage without convexity), whenever every worst payoff is attained:
a path-independent maker with cost `C`, no convexity assumed, admits no outcome-independent
strictly profitable fill from any state if and only if `C (q + s) - C q ≥ min_ω φ ω * s` for all
`q, s`. -/
theorem noArbitrage_zero_iff_worstPayoff_le_charge_of_attained {φ : Ω → ℝ} {C : ℝ → ℝ}
    (hatt : ∀ s, ∃ ω, worstPayoff φ s = ((φ ω * s : ℝ) : EReal)) :
    NoArbitrage φ C 0 ↔ ∀ q s, worstPayoff φ s ≤ (charge C q s : EReal) := by
  simp only [noArbitrage_iff_worstPayoff_le_of_attained hatt, zero_mul, add_zero]

/-! ### Proposition 1 for finitely many outcomes -/

/-- With finitely many outcomes the worst payoff `min_ω φ ω * s` of Proposition 1 is attained. -/
theorem exists_worstPayoff_eq [Finite Ω] [Nonempty Ω] (φ : Ω → ℝ) (s : ℝ) :
    ∃ ω₀, worstPayoff φ s = ((φ ω₀ * s : ℝ) : EReal) ∧ ∀ ω, φ ω₀ * s ≤ φ ω * s := by
  obtain ⟨ω₀, h₀⟩ := Finite.exists_min fun ω => φ ω * s
  refine ⟨ω₀, le_antisymm ?_ ?_, h₀⟩
  · exact iInf_le (fun ω => ((φ ω * s : ℝ) : EReal)) ω₀
  · exact le_iInf fun ω => EReal.coe_le_coe_iff.2 (h₀ ω)

/-- With finitely many outcomes every worst payoff `min_ω φ ω * s` is attained. -/
theorem forall_exists_worstPayoff_eq [Finite Ω] [Nonempty Ω] (φ : Ω → ℝ) :
    ∀ s, ∃ ω, worstPayoff φ s = ((φ ω * s : ℝ) : EReal) :=
  fun s => (exists_worstPayoff_eq φ s).imp fun _ h => h.1

/-- With finitely many outcomes, `min_ω φ ω * s ≤ c` exactly when some outcome pays at most `c`
on the position `s`. -/
theorem worstPayoff_le_coe_iff [Finite Ω] [Nonempty Ω] {φ : Ω → ℝ} {s c : ℝ} :
    worstPayoff φ s ≤ (c : EReal) ↔ ∃ ω, φ ω * s ≤ c :=
  worstPayoff_le_coe_iff_of_exists_eq (forall_exists_worstPayoff_eq φ s)

/-- **Proposition 1** (no-arbitrage without convexity), displayed form with a proportional fee:
with finitely many outcomes, no state admits a sure-profit fill at fee `f` if and only if
`C (q + s) - C q + f |s| ≥ min_ω φ ω * s` for all `q, s`. -/
theorem noArbitrage_iff_worstPayoff_le [Finite Ω] [Nonempty Ω] {φ : Ω → ℝ} {C : ℝ → ℝ}
    {f : ℝ} :
    NoArbitrage φ C f ↔ ∀ q s, worstPayoff φ s ≤ ((charge C q s + f * |s| : ℝ) : EReal) :=
  noArbitrage_iff_worstPayoff_le_of_attained (forall_exists_worstPayoff_eq φ)

/-- **Proposition 1** (no-arbitrage without convexity): with finitely many outcomes, a
path-independent maker with cost `C`, no convexity assumed, admits no outcome-independent strictly
profitable fill from any state if and only if `C (q + s) - C q ≥ min_ω φ ω * s` for all `q, s`. -/
theorem noArbitrage_zero_iff_worstPayoff_le_charge [Finite Ω] [Nonempty Ω] {φ : Ω → ℝ}
    {C : ℝ → ℝ} : NoArbitrage φ C 0 ↔ ∀ q s, worstPayoff φ s ≤ (charge C q s : EReal) := by
  simp only [noArbitrage_iff_worstPayoff_le, zero_mul, add_zero]

/-- With finitely many outcomes the convex hull of the payoffs is the interval
`[min_ω φ ω, max_ω φ ω]` (Proposition 1). -/
theorem convexHull_range_eq_Icc [Finite Ω] [Nonempty Ω] (φ : Ω → ℝ) :
    convexHull ℝ (range φ) = Icc (⨅ ω, φ ω) (⨆ ω, φ ω) := by
  obtain ⟨ω₀, h₀⟩ := Finite.exists_min φ
  obtain ⟨ω₁, h₁⟩ := Finite.exists_max φ
  have hinf : ⨅ ω, φ ω = φ ω₀ :=
    le_antisymm (ciInf_le (Finite.bddBelow_range φ) ω₀) (le_ciInf h₀)
  have hsup : ⨆ ω, φ ω = φ ω₁ :=
    le_antisymm (ciSup_le h₁) (le_ciSup (Finite.bddAbove_range φ) ω₁)
  rw [hinf, hsup]
  refine Subset.antisymm (convexHull_min (range_subset_iff.2 fun ω => ⟨h₀ ω, h₁ ω⟩)
    (convex_Icc _ _)) ?_
  rw [← segment_eq_Icc (𝕜 := ℝ) (h₀ ω₁)]
  exact segment_subset_convexHull (mem_range_self ω₀) (mem_range_self ω₁)

/-! ### Proposition 1, chord-slope form -/

/-- A convex combination of two reals is at least their minimum. -/
private theorem min_le_convexComb {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    min u v ≤ a * u + b * v := by
  have e : a * u + b * v = a * (u - min u v) + b * (v - min u v) + min u v := by
    linear_combination (min u v) * hab
  have h1 := mul_nonneg ha (sub_nonneg.2 (min_le_left u v))
  have h2 := mul_nonneg hb (sub_nonneg.2 (min_le_right u v))
  linarith

/-- A convex combination of two reals is at most their maximum. -/
private theorem convexComb_le_max {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * u + b * v ≤ max u v := by
  have e : a * u + b * v = max u v - a * (max u v - u) - b * (max u v - v) := by
    linear_combination (max u v) * hab
  have h1 := mul_nonneg ha (sub_nonneg.2 (le_max_left u v))
  have h2 := mul_nonneg hb (sub_nonneg.2 (le_max_right u v))
  linarith

/-- Every point of the convex hull of the payoffs lies between two payoffs. -/
theorem exists_le_and_exists_ge_of_mem_convexHull {φ : Ω → ℝ} {x : ℝ}
    (hx : x ∈ convexHull ℝ (range φ)) : (∃ ω, φ ω ≤ x) ∧ ∃ ω, x ≤ φ ω := by
  constructor
  · refine convexHull_min (t := {y | ∃ ω, φ ω ≤ y}) ?_ ?_ hx
    · rintro _ ⟨ω, rfl⟩
      exact ⟨ω, le_rfl⟩
    · intro y hy z hz a b ha hb hab
      obtain ⟨ω, hω⟩ := hy
      obtain ⟨ω', hω'⟩ := hz
      have hc := min_le_convexComb (u := y) (v := z) ha hb hab
      simp only [smul_eq_mul, mem_ofPred_eq]
      rcases le_total y z with h | h
      · exact ⟨ω, hω.trans ((min_eq_left h).symm.le.trans hc)⟩
      · exact ⟨ω', hω'.trans ((min_eq_right h).symm.le.trans hc)⟩
  · refine convexHull_min (t := {y | ∃ ω, y ≤ φ ω}) ?_ ?_ hx
    · rintro _ ⟨ω, rfl⟩
      exact ⟨ω, le_rfl⟩
    · intro y hy z hz a b ha hb hab
      obtain ⟨ω, hω⟩ := hy
      obtain ⟨ω', hω'⟩ := hz
      have hc := convexComb_le_max (u := y) (v := z) ha hb hab
      simp only [smul_eq_mul, mem_ofPred_eq]
      rcases le_total y z with h | h
      · exact ⟨ω', (hc.trans (max_eq_right h).le).trans hω'⟩
      · exact ⟨ω, (hc.trans (max_eq_left h).le).trans hω⟩

/-- A quotient `c / s` with `a * s ≤ c ≤ b * s` and `s ≠ 0` lies between `a` and `b`. -/
private theorem div_mem_uIcc_of_mul_le {a b c s : ℝ} (hs : s ≠ 0) (ha : a * s ≤ c)
    (hb : c ≤ b * s) : c / s ∈ uIcc a b := by
  rcases hs.lt_or_gt with hneg | hpos
  · exact mem_uIcc_of_ge ((le_div_iff_of_neg hneg).2 hb) ((div_le_iff_of_neg hneg).2 ha)
  · exact mem_uIcc_of_le ((le_div_iff₀ hpos).2 ha) ((div_le_iff₀ hpos).2 hb)

/-- **Proposition 1** (no-arbitrage without convexity), chord-slope form: a path-independent maker
with cost `C`, no convexity assumed, admits no outcome-independent strictly profitable fill from
any state if and only if every chord slope `[C (q + s) - C q] / s` lies in the convex hull of the
payoffs. The proof needs no finiteness: it holds for every outcome type. -/
theorem noArbitrage_iff_chordCoherent {φ : Ω → ℝ} {C : ℝ → ℝ} :
    NoArbitrage φ C 0 ↔ ChordCoherent φ C := by
  simp only [noArbitrage_iff_forall_exists_le, zero_mul, add_zero]
  constructor
  · intro h q s hs
    obtain ⟨ω, hω⟩ := h q s
    obtain ⟨ω', hω'⟩ := h (q + s) (-s)
    have hc : charge C (q + s) (-s) = -charge C q s := by
      simp only [charge, add_neg_cancel_right]
      ring
    rw [hc] at hω'
    have hmem := div_mem_uIcc_of_mul_le hs hω (by linarith : charge C q s ≤ φ ω' * s)
    rw [← segment_eq_uIcc] at hmem
    exact segment_subset_convexHull (mem_range_self ω) (mem_range_self ω') hmem
  · intro h q s
    rcases eq_or_ne s 0 with rfl | hs
    · obtain ⟨⟨ω, -⟩, -⟩ := exists_le_and_exists_ge_of_mem_convexHull (h q 1 one_ne_zero)
      exact ⟨ω, by simp [charge]⟩
    · obtain ⟨⟨ω, hω⟩, ⟨ω', hω'⟩⟩ := exists_le_and_exists_ge_of_mem_convexHull (h q s hs)
      rcases hs.lt_or_gt with hneg | hpos
      · exact ⟨ω', (div_le_iff_of_neg hneg).1 hω'⟩
      · exact ⟨ω, (le_div_iff₀ hpos).1 hω⟩

/-! ### The bounded regime (Sections 1 and 2) -/

/-- For a payoff hull `[-1, 1]`, chord coherence is the 1-Lipschitz property of the cost
(Proposition 1, "scalar: `C` is 1-Lipschitz"). -/
theorem chordCoherent_iff_lipschitzWith_one {φ : Ω → ℝ} {C : ℝ → ℝ}
    (hφ : convexHull ℝ (range φ) = Icc (-1) 1) : ChordCoherent φ C ↔ LipschitzWith 1 C := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [ChordCoherent, hφ, mem_Icc, ← abs_le, chordSlope, NNReal.coe_one, one_mul,
    Real.dist_eq]
  constructor
  · intro h x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · have hs : x - y ≠ 0 := sub_ne_zero.2 hxy
      have h' := h y (x - y) hs
      rw [abs_div, div_le_one (abs_pos.2 hs)] at h'
      simpa [charge] using h'
  · intro h q s hs
    rw [abs_div, div_le_one (abs_pos.2 hs), charge]
    simpa using h (q + s) q

/-- **Proposition 1**, bounded regime (Sections 1 and 2): for the scalar security that settles at
`φ ω = ω` for outcomes `ω ∈ [-1, 1]`, an infinite outcome set whose extreme payoffs `±1` are
attained, the maker admits no sure-profit fill from any state if and only if its cost is
1-Lipschitz ("scalar: `C` is 1-Lipschitz"). -/
theorem noArbitrage_bounded_iff_lipschitzWith {C : ℝ → ℝ} :
    NoArbitrage (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C 0 ↔ LipschitzWith 1 C := by
  rw [noArbitrage_iff_chordCoherent, chordCoherent_iff_lipschitzWith_one]
  rw [Subtype.range_coe, convexHull_eq_self.2 (convex_Icc _ _)]

/-! ### A coherent non-convex maker (Section 2) -/

/-- The payoff of a binary security that settles at `1` or `-1` (the bounded regime of Section 1
with two outcomes), used by the examples of Sections 2, 3 and 5. -/
def pmOnePayoff (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The payoffs `±1` span the hull `[-1, 1]`. -/
theorem convexHull_range_pmOnePayoff : convexHull ℝ (range pmOnePayoff) = Icc (-1) 1 := by
  have h : range pmOnePayoff = {-1, 1} := by
    ext x
    simp only [mem_range, Bool.exists_bool, pmOnePayoff, Bool.false_eq_true, ite_false, ite_true,
      mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  rw [h, convexHull_pair, segment_eq_Icc (by norm_num)]

/-- **A coherent non-convex maker** (Section 2, "dropping information incorporation while keeping
the chord condition leaves a coherent non-convex maker"): the cost `C q = sin q / 2` is
chord-coherent for payoffs `±1`, so it admits no sure-profit fill from any state, yet it is not
convex. -/
theorem sin_div_two_coherent_not_convex :
    ChordCoherent pmOnePayoff (fun q => Real.sin q / 2) ∧
      NoArbitrage pmOnePayoff (fun q => Real.sin q / 2) 0 ∧
      ¬ ConvexOn ℝ univ (fun q => Real.sin q / 2) := by
  have hcoh : ChordCoherent pmOnePayoff (fun q => Real.sin q / 2) := by
    rw [chordCoherent_iff_lipschitzWith_one convexHull_range_pmOnePayoff]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div, abs_two]
    linarith [Real.abs_sin_sub_sin_le x y, abs_nonneg (x - y)]
  refine ⟨hcoh, noArbitrage_iff_chordCoherent.2 hcoh, fun h => ?_⟩
  have key := h.2 (mem_univ 0) (mem_univ Real.pi) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • Real.pi = Real.pi / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [e] at key
  simp only [Real.sin_pi_div_two, Real.sin_zero, Real.sin_pi, smul_eq_mul] at key
  norm_num at key

/-! ### Proposition 3 and arbitrage depth (Section 4) -/

/-- Chord slopes exit the payoff hull by at most `ε` per unit:
`C (q + s) - C q ≥ min_ω φ ω * s - ε |s|` for all `q, s` (the hypothesis of Proposition 3). -/
def ExitsHullByAtMost (φ : Ω → ℝ) (C : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ q s, worstPayoff φ s - ((ε * |s| : ℝ) : EReal) ≤ (charge C q s : EReal)

/-- When every worst payoff is attained, the hypothesis of Proposition 3 says that on every fill
some outcome pays at most `C (q + s) - C q + ε |s|`. -/
theorem exitsHullByAtMost_iff_of_attained {φ : Ω → ℝ} {C : ℝ → ℝ} {ε : ℝ}
    (hatt : ∀ s, ∃ ω, worstPayoff φ s = ((φ ω * s : ℝ) : EReal)) :
    ExitsHullByAtMost φ C ε ↔ ∀ q s, ∃ ω, φ ω * s ≤ charge C q s + ε * |s| := by
  refine forall₂_congr fun q s => ?_
  obtain ⟨ω₀, h₀⟩ := hatt s
  rw [h₀, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact ⟨fun h => ⟨ω₀, by linarith⟩, fun ⟨ω, hω⟩ => by linarith [le_of_worstPayoff_eq h₀ ω]⟩

/-- With finitely many outcomes, the hypothesis of Proposition 3 says that on every fill some
outcome pays at most `C (q + s) - C q + ε |s|`. -/
theorem exitsHullByAtMost_iff [Finite Ω] [Nonempty Ω] {φ : Ω → ℝ} {C : ℝ → ℝ} {ε : ℝ} :
    ExitsHullByAtMost φ C ε ↔ ∀ q s, ∃ ω, φ ω * s ≤ charge C q s + ε * |s| :=
  exitsHullByAtMost_iff_of_attained (forall_exists_worstPayoff_eq φ)

/-- **Proposition 3** (fees buy bounded incoherence), whenever every worst payoff is attained (as
for finitely many outcomes, and in the bounded regime of Section 1): if chord slopes exit the hull
by at most `ε` per unit, `C (q + s) - C q ≥ min_ω φ ω * s - ε |s|`, then a proportional fee
`f ≥ ε` restores no-arbitrage. -/
theorem noArbitrage_of_exitsHullByAtMost_of_attained {φ : Ω → ℝ} {C : ℝ → ℝ} {ε f : ℝ}
    (hatt : ∀ s, ∃ ω, worstPayoff φ s = ((φ ω * s : ℝ) : EReal))
    (h : ExitsHullByAtMost φ C ε) (hf : ε ≤ f) : NoArbitrage φ C f := by
  rw [noArbitrage_iff_forall_exists_le]
  intro q s
  obtain ⟨ω, hω⟩ := (exitsHullByAtMost_iff_of_attained hatt).1 h q s
  exact ⟨ω, by nlinarith [mul_le_mul_of_nonneg_right hf (abs_nonneg s)]⟩

/-- **Proposition 3** (fees buy bounded incoherence): with finitely many outcomes, if chord slopes
exit the hull by at most `ε` per unit, `C (q + s) - C q ≥ min_ω φ ω * s - ε |s|`, then a
proportional fee `f ≥ ε` restores no-arbitrage. -/
theorem noArbitrage_of_exitsHullByAtMost [Finite Ω] [Nonempty Ω] {φ : Ω → ℝ} {C : ℝ → ℝ}
    {ε f : ℝ} (h : ExitsHullByAtMost φ C ε) (hf : ε ≤ f) : NoArbitrage φ C f :=
  noArbitrage_of_exitsHullByAtMost_of_attained (forall_exists_worstPayoff_eq φ) h hf

/-- Non-vacuity of Proposition 3: the cost `C q = 2 q` is arbitrageable without a fee against
payoffs `±1` (its chord slope `2` exits the hull `[-1, 1]`), its chord slopes exit the hull by
at most `1` per unit, and the fee `f = 1` restores no-arbitrage. -/
example : ¬ NoArbitrage pmOnePayoff (fun q => 2 * q) 0 ∧
    ExitsHullByAtMost pmOnePayoff (fun q => 2 * q) 1 ∧
    NoArbitrage pmOnePayoff (fun q => 2 * q) 1 := by
  have hex : ExitsHullByAtMost pmOnePayoff (fun q => 2 * q) 1 := by
    refine exitsHullByAtMost_iff.2 fun q s => ?_
    rcases le_total 0 s with hs | hs
    · refine ⟨false, ?_⟩
      simp only [pmOnePayoff, charge, abs_of_nonneg hs, Bool.false_eq_true, ite_false]
      linarith
    · refine ⟨true, ?_⟩
      simp only [pmOnePayoff, charge, abs_of_nonpos hs, ite_true]
      linarith
  refine ⟨fun h => ?_, hex, noArbitrage_of_exitsHullByAtMost hex le_rfl⟩
  have := (noArbitrage_iff_chordCoherent.1 h) 0 1 one_ne_zero
  rw [convexHull_range_pmOnePayoff] at this
  norm_num [chordSlope, charge] at this

/-- In `EReal`, `[a - b]_+ / n ≤ ε` exactly when `a - ε n ≤ b`, for `n > 0` and `ε ≥ 0`. -/
private theorem posPart_sub_div_le_iff {a : EReal} {b n ε : ℝ} (hn : 0 < n) (hε : 0 ≤ ε) :
    max (a - (b : EReal)) 0 / (n : EReal) ≤ (ε : EReal) ↔
      a - ((ε * n : ℝ) : EReal) ≤ (b : EReal) := by
  induction a with
  | bot =>
    simp only [EReal.bot_sub, bot_le, iff_true]
    rw [max_eq_right bot_le, EReal.zero_div]
    exact EReal.coe_nonneg.2 hε
  | top =>
    simp only [EReal.top_sub_coe]
    rw [max_eq_left le_top, EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 hn)
      (EReal.coe_ne_top n)]
    simp
  | coe x =>
    rw [EReal.div_le_iff_le_mul (EReal.coe_pos.2 hn) (EReal.coe_ne_top n), max_le_iff,
      ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_nonneg,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    constructor
    · rintro ⟨h, -⟩
      linarith [mul_comm n ε]
    · intro h
      exact ⟨by linarith [mul_comm n ε], mul_nonneg hn.le hε⟩

/-- The **arbitrage depth** of the cost `C` against the payoffs `φ` (Section 4, and the formula of
Section 9 in its scalar case `‖·‖ = |·|`):
`ε = sup_{q, s ≠ 0} [min_ω φ ω * s - (C (q + s) - C q)]_+ / |s|`, the worst per-unit excursion of
the chord slopes beyond the payoff hull, as an extended real (`⊤` when it is unbounded). -/
def arbitrageDepth (φ : Ω → ℝ) (C : ℝ → ℝ) : EReal :=
  ⨆ (q : ℝ) (s : ℝ) (_ : s ≠ 0),
    max (worstPayoff φ s - (charge C q s : EReal)) 0 / ((|s| : ℝ) : EReal)

/-- The arbitrage depth is nonnegative (Section 4). -/
theorem arbitrageDepth_nonneg (φ : Ω → ℝ) (C : ℝ → ℝ) : 0 ≤ arbitrageDepth φ C :=
  le_iSup_of_le 0 <| le_iSup_of_le 1 <| le_iSup_of_le one_ne_zero <|
    EReal.div_nonneg (le_max_right _ _) (EReal.coe_nonneg.2 (abs_nonneg 1))

/-- For `ε ≥ 0`, the arbitrage depth is at most `ε` exactly when the hypothesis of Proposition 3
holds with `ε` (Section 4). -/
theorem arbitrageDepth_le_iff [Nonempty Ω] {φ : Ω → ℝ} {C : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    arbitrageDepth φ C ≤ ε ↔ ExitsHullByAtMost φ C ε := by
  simp only [arbitrageDepth, iSup_le_iff, ExitsHullByAtMost]
  refine forall_congr' fun q => ⟨fun h s => ?_, fun h s hs => ?_⟩
  · rcases eq_or_ne s 0 with rfl | hs
    · simp [worstPayoff, charge]
    · exact (posPart_sub_div_le_iff (abs_pos.2 hs) hε).1 (h s hs)
  · exact (posPart_sub_div_le_iff (abs_pos.2 hs) hε).2 (h s)

/-- The arbitrage depth is the smallest `ε ≥ 0` for which the hypothesis of Proposition 3 holds
(Section 4, "Call the smallest `ε` for which the hypothesis of Proposition 3 holds the cost's
arbitrage depth"): it is the infimum of those `ε`, and `⊤` when there is none. -/
theorem arbitrageDepth_eq_iInf [Nonempty Ω] (φ : Ω → ℝ) (C : ℝ → ℝ) :
    arbitrageDepth φ C = ⨅ (ε : ℝ) (_ : 0 ≤ ε ∧ ExitsHullByAtMost φ C ε), (ε : EReal) := by
  apply le_antisymm
  · exact le_iInf₂ fun ε hε => (arbitrageDepth_le_iff hε.1).2 hε.2
  · by_cases htop : arbitrageDepth φ C = ⊤
    · rw [htop]
      exact le_top
    · have hbot : arbitrageDepth φ C ≠ ⊥ :=
        ne_bot_of_le_ne_bot EReal.zero_ne_bot (arbitrageDepth_nonneg φ C)
      obtain ⟨d, hD⟩ : ∃ d : ℝ, arbitrageDepth φ C = d :=
        ⟨_, (EReal.coe_toReal htop hbot).symm⟩
      have hd : 0 ≤ d := EReal.coe_nonneg.1 (hD ▸ arbitrageDepth_nonneg φ C)
      rw [hD]
      exact iInf₂_le_of_le d ⟨hd, (arbitrageDepth_le_iff hd).1 hD.le⟩ le_rfl

/-- When the arbitrage depth is finite it is attained: it is the least `ε ≥ 0` for which the
hypothesis of Proposition 3 holds (Section 4). -/
theorem isLeast_arbitrageDepth [Nonempty Ω] {φ : Ω → ℝ} {C : ℝ → ℝ} {d : ℝ}
    (hd : arbitrageDepth φ C = d) : IsLeast {ε | 0 ≤ ε ∧ ExitsHullByAtMost φ C ε} d := by
  have h0 : 0 ≤ d := EReal.coe_nonneg.1 (hd ▸ arbitrageDepth_nonneg φ C)
  refine ⟨⟨h0, (arbitrageDepth_le_iff h0).1 hd.le⟩, fun ε hε => ?_⟩
  exact EReal.coe_le_coe_iff.1 (hd ▸ (arbitrageDepth_le_iff hε.1).2 hε.2)

/-- **Friction characterization** (Section 9, lines 793-795: "A cost-based predictor admits a
coherent market implementation if and only if its arbitrage depth is dominated by the permitted
friction"), whenever every worst payoff is attained (as for finitely many outcomes, and in the
bounded regime of Section 1): with a permitted friction `f ≥ 0`, no state admits a sure-profit
fill once the fee `f |s|` is charged if and only if the arbitrage depth is at most `f`. -/
theorem noArbitrage_iff_arbitrageDepth_le_of_attained {φ : Ω → ℝ} {C : ℝ → ℝ} {f : ℝ}
    (hatt : ∀ s, ∃ ω, worstPayoff φ s = ((φ ω * s : ℝ) : EReal)) (hf : 0 ≤ f) :
    NoArbitrage φ C f ↔ arbitrageDepth φ C ≤ f := by
  obtain ⟨ω, -⟩ := hatt 0
  have : Nonempty Ω := ⟨ω⟩
  rw [arbitrageDepth_le_iff hf, exitsHullByAtMost_iff_of_attained hatt,
    noArbitrage_iff_forall_exists_le]

/-- **Friction characterization** (Section 9, lines 793-795: "A cost-based predictor admits a
coherent market implementation if and only if its arbitrage depth is dominated by the permitted
friction"): with finitely many outcomes and a permitted friction `f ≥ 0`, no state admits a
sure-profit fill once the fee `f |s|` is charged if and only if the arbitrage depth is at most
`f`. -/
theorem noArbitrage_iff_arbitrageDepth_le [Finite Ω] [Nonempty Ω] {φ : Ω → ℝ} {C : ℝ → ℝ}
    {f : ℝ} (hf : 0 ≤ f) : NoArbitrage φ C f ↔ arbitrageDepth φ C ≤ f :=
  noArbitrage_iff_arbitrageDepth_le_of_attained (forall_exists_worstPayoff_eq φ) hf

/-- Chord coherence is the `f = 0` case of the friction characterization (Section 9, "Chord
coherence is the `f = 0` special case"), whenever every worst payoff is attained: `C` is
chord-coherent exactly when its arbitrage depth is zero. -/
theorem chordCoherent_iff_arbitrageDepth_eq_zero_of_attained {φ : Ω → ℝ} {C : ℝ → ℝ}
    (hatt : ∀ s, ∃ ω, worstPayoff φ s = ((φ ω * s : ℝ) : EReal)) :
    ChordCoherent φ C ↔ arbitrageDepth φ C = 0 := by
  rw [← noArbitrage_iff_chordCoherent, noArbitrage_iff_arbitrageDepth_le_of_attained hatt le_rfl,
    EReal.coe_zero]
  exact ⟨fun h => le_antisymm h (arbitrageDepth_nonneg φ C), le_of_eq⟩

/-- Chord coherence is the `f = 0` case of the friction characterization (Section 9, "Chord
coherence is the `f = 0` special case"): with finitely many outcomes, `C` is chord-coherent
exactly when its arbitrage depth is zero. -/
theorem chordCoherent_iff_arbitrageDepth_eq_zero [Finite Ω] [Nonempty Ω] {φ : Ω → ℝ}
    {C : ℝ → ℝ} : ChordCoherent φ C ↔ arbitrageDepth φ C = 0 :=
  chordCoherent_iff_arbitrageDepth_eq_zero_of_attained (forall_exists_worstPayoff_eq φ)

/-- **Formalization note** (Section 4): the arbitrage depth is the smallest admissible `ε ≥ 0`,
not the smallest real `ε`. For the cost `C = 0` against payoffs `±1`, whose chord slopes stay
strictly inside the hull, the hypothesis of Proposition 3 already holds with `ε = -1`, while the
supremum formula of Section 9 gives depth `0` because of its positive part `[·]_+`. -/
theorem exitsHullByAtMost_neg_one_of_zero_cost :
    ExitsHullByAtMost pmOnePayoff (fun _ => 0) (-1) ∧
      arbitrageDepth pmOnePayoff (fun _ => 0) = 0 := by
  refine ⟨exitsHullByAtMost_iff.2 fun q s => ?_, chordCoherent_iff_arbitrageDepth_eq_zero.1 ?_⟩
  · rcases le_total 0 s with hs | hs
    · refine ⟨false, ?_⟩
      simp only [pmOnePayoff, charge, abs_of_nonneg hs, Bool.false_eq_true, ite_false]
      linarith
    · refine ⟨true, ?_⟩
      simp only [pmOnePayoff, charge, abs_of_nonpos hs, ite_true]
      linarith
  · intro q s _
    rw [convexHull_range_pmOnePayoff]
    norm_num [chordSlope, charge]

/-- Non-vacuity of the depth results: the cost `C q = 2 q` against payoffs `±1` has arbitrage
depth exactly `1`, the smallest admissible fee. -/
example : arbitrageDepth pmOnePayoff (fun q => 2 * q) = 1 := by
  apply le_antisymm
  · rw [← EReal.coe_one, ← noArbitrage_iff_arbitrageDepth_le zero_le_one,
      noArbitrage_iff_forall_exists_le]
    intro q s
    rcases le_total 0 s with hs | hs
    · refine ⟨false, ?_⟩
      simp only [pmOnePayoff, charge, abs_of_nonneg hs, Bool.false_eq_true, ite_false]
      linarith
    · refine ⟨true, ?_⟩
      simp only [pmOnePayoff, charge, abs_of_nonpos hs, ite_true]
      linarith
  · refine le_iSup_of_le 0 <| le_iSup_of_le (-1) <| le_iSup_of_le (by norm_num) ?_
    obtain ⟨ω₀, h₀, hmin⟩ := exists_worstPayoff_eq pmOnePayoff (-1)
    have hw : pmOnePayoff ω₀ * -1 = -1 := by
      cases ω₀
      · have := hmin true
        norm_num [pmOnePayoff] at this
      · norm_num [pmOnePayoff]
    have hc : charge (fun q : ℝ => 2 * q) 0 (-1) = -2 := by norm_num [charge]
    have hx : max (((-1 : ℝ) : EReal) - ((-2 : ℝ) : EReal)) 0 / ((|(-1 : ℝ)| : ℝ) : EReal) = 1 := by
      rw [← EReal.coe_sub, ← EReal.coe_zero, ← EReal.coe_strictMono.monotone.map_max,
        ← EReal.coe_div]
      norm_num
    rw [h₀, hw, hc, hx]

/-! ### Proposition 3 and arbitrage depth in the bounded regime (Sections 1, 4 and 9) -/

/-- In the bounded regime `φ ω = ω ∈ [-1, 1]` of Section 1, an infinite outcome set, every worst
payoff is attained: at `ω = -1` for `s ≥ 0` and at `ω = 1` for `s ≤ 0`. -/
theorem forall_exists_worstPayoff_eq_bounded :
    ∀ s, ∃ ω : Icc (-1 : ℝ) 1,
      worstPayoff (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) s = (((ω : ℝ) * s : ℝ) : EReal) := by
  intro s
  rcases le_total 0 s with hs | hs
  · refine ⟨⟨-1, by norm_num, by norm_num⟩, worstPayoff_eq_of_forall_le fun ω => ?_⟩
    have hω := ω.property.1
    change (-1 : ℝ) * s ≤ (ω : ℝ) * s
    nlinarith
  · refine ⟨⟨1, by norm_num, by norm_num⟩, worstPayoff_eq_of_forall_le fun ω => ?_⟩
    have hω := ω.property.2
    change (1 : ℝ) * s ≤ (ω : ℝ) * s
    nlinarith

/-- In the bounded regime the worst payoff of a position `s` is `min_{ω ∈ [-1, 1]} ω s = -|s|`
(Sections 1 and 2). -/
theorem worstPayoff_bounded (s : ℝ) :
    worstPayoff (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) s = ((-|s| : ℝ) : EReal) := by
  obtain ⟨ω, hω⟩ := forall_exists_worstPayoff_eq_bounded s
  rw [hω, EReal.coe_eq_coe_iff]
  have h1 : (ω : ℝ) * s ≤ -1 * s := le_of_worstPayoff_eq hω ⟨-1, by norm_num, by norm_num⟩
  have h2 : (ω : ℝ) * s ≤ 1 * s := le_of_worstPayoff_eq hω ⟨1, by norm_num, by norm_num⟩
  have h3 : |(ω : ℝ)| ≤ 1 := abs_le.2 ω.property
  have h4 := neg_abs_le ((ω : ℝ) * s)
  rw [abs_mul] at h4
  have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg s)
  rcases abs_cases s with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] at h4 h5 ⊢ <;> linarith

/-- **Proposition 3** (fees buy bounded incoherence) in the bounded regime `φ ω = ω ∈ [-1, 1]` of
Section 1, an infinite outcome set: if chord slopes exit the hull `[-1, 1]` by at most `ε` per
unit, `C (q + s) - C q ≥ -|s| - ε |s|`, then a proportional fee `f ≥ ε` restores
no-arbitrage. -/
theorem noArbitrage_bounded_of_exitsHullByAtMost {C : ℝ → ℝ} {ε f : ℝ}
    (h : ExitsHullByAtMost (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C ε) (hf : ε ≤ f) :
    NoArbitrage (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C f :=
  noArbitrage_of_exitsHullByAtMost_of_attained forall_exists_worstPayoff_eq_bounded h hf

/-- **Friction characterization** (Section 9, lines 793-795) in the bounded regime
`φ ω = ω ∈ [-1, 1]` of Section 1: with a permitted friction `f ≥ 0`, no state admits a
sure-profit fill once the fee `f |s|` is charged if and only if the arbitrage depth is at most
`f`. -/
theorem noArbitrage_bounded_iff_arbitrageDepth_le {C : ℝ → ℝ} {f : ℝ} (hf : 0 ≤ f) :
    NoArbitrage (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C f ↔
      arbitrageDepth (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C ≤ f :=
  noArbitrage_iff_arbitrageDepth_le_of_attained forall_exists_worstPayoff_eq_bounded hf

/-- In the bounded regime the arbitrage depth is the smallest `ε ≥ 0` for which the hypothesis of
Proposition 3 holds (Section 4), and `⊤` when there is none. -/
theorem arbitrageDepth_bounded_eq_iInf (C : ℝ → ℝ) :
    arbitrageDepth (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C =
      ⨅ (ε : ℝ) (_ : 0 ≤ ε ∧ ExitsHullByAtMost (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C ε),
        (ε : EReal) :=
  have : Nonempty (Icc (-1 : ℝ) 1) := nonempty_Icc_subtype (by norm_num)
  arbitrageDepth_eq_iInf _ C

/-- In the bounded regime, a finite arbitrage depth is the least `ε ≥ 0` for which the
hypothesis of Proposition 3 holds (Section 4). -/
theorem isLeast_arbitrageDepth_bounded {C : ℝ → ℝ} {d : ℝ}
    (hd : arbitrageDepth (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C = d) :
    IsLeast {ε | 0 ≤ ε ∧ ExitsHullByAtMost (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C ε} d :=
  have : Nonempty (Icc (-1 : ℝ) 1) := nonempty_Icc_subtype (by norm_num)
  isLeast_arbitrageDepth hd

/-- Non-vacuity of the bounded-regime results: against payoffs `ω ∈ [-1, 1]` the cost
`C q = 2 q` is arbitrageable without a fee, its chord slopes exit the hull by at most `1` per
unit, and the fee `f = 1` restores no-arbitrage. -/
example : ¬ NoArbitrage (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) (fun q => 2 * q) 0 ∧
    ExitsHullByAtMost (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) (fun q => 2 * q) 1 ∧
    NoArbitrage (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) (fun q => 2 * q) 1 := by
  have hex : ExitsHullByAtMost (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) (fun q => 2 * q) 1 := by
    intro q s
    rw [worstPayoff_bounded, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    simp only [charge]
    rcases abs_cases s with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;> rw [hs] <;> linarith
  refine ⟨fun h => ?_, hex, noArbitrage_bounded_of_exitsHullByAtMost hex le_rfl⟩
  have h2 := (noArbitrage_bounded_iff_lipschitzWith.1 h).dist_le_mul 1 0
  norm_num [Real.dist_eq] at h2

/-! ### Vector inventories (Section 9) -/

section Vector

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For vector inventories in a real inner product space `E` (Section 9), the settlement profit,
in outcome `ω`, of the fill `s` from state `q` net of the fee `f ‖s‖`:
`⟪φ ω, s⟫ - [C (q + s) - C q] - f ‖s‖`. -/
def vectorFillProfit (φ : Ω → E) (C : E → ℝ) (f : ℝ) (q s : E) (ω : Ω) : ℝ :=
  ⟪φ ω, s⟫_ℝ - (C (q + s) - C q) - f * ‖s‖

/-- No-arbitrage at fee `f` for vector inventories (Section 9): no state admits a fill whose
profit, net of the fee `f ‖s‖`, is strictly positive in every outcome. -/
def VectorNoArbitrage (φ : Ω → E) (C : E → ℝ) (f : ℝ) : Prop :=
  ∀ q s, ¬ ∀ ω, 0 < vectorFillProfit φ C f q s ω

/-- The infimum `inf_{z ∈ K} ⟪z, s⟫` over the convex hull `K` of the payoff vectors (Section 9),
as an extended real. -/
def hullInfInner (φ : Ω → E) (s : E) : EReal :=
  ⨅ z ∈ convexHull ℝ (range φ), ((⟪z, s⟫_ℝ : ℝ) : EReal)

/-- The **arbitrage depth** for vector inventories (Section 9, line 790):
`ε = sup_{q, s ≠ 0} [inf_{z ∈ K} ⟪z, s⟫ - C (q + s) + C q]_+ / ‖s‖`, as an extended real. -/
def vectorArbitrageDepth (φ : Ω → E) (C : E → ℝ) : EReal :=
  ⨆ (q : E) (s : E) (_ : s ≠ 0),
    max (hullInfInner φ s - ((C (q + s) - C q : ℝ) : EReal)) 0 / ((‖s‖ : ℝ) : EReal)

/-- The infimum of `⟪z, s⟫` over the convex hull `K` of the payoff vectors equals the infimum over
the payoff vectors themselves (Section 9). It holds for every outcome type. -/
theorem hullInfInner_eq_iInf (φ : Ω → E) (s : E) :
    hullInfInner φ s = ⨅ ω, ((⟪φ ω, s⟫_ℝ : ℝ) : EReal) := by
  apply le_antisymm
  · exact le_iInf fun ω => iInf₂_le (φ ω) (subset_convexHull ℝ (range φ) (mem_range_self ω))
  · refine le_iInf₂ fun z hz => ?_
    refine convexHull_min
      (t := {z | (⨅ ω, ((⟪φ ω, s⟫_ℝ : ℝ) : EReal)) ≤ ((⟪z, s⟫_ℝ : ℝ) : EReal)}) ?_ ?_ hz
    · rintro _ ⟨ω, rfl⟩
      exact iInf_le (fun ω => ((⟪φ ω, s⟫_ℝ : ℝ) : EReal)) ω
    · intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
      have hc := min_le_convexComb (u := ⟪x, s⟫_ℝ) (v := ⟪y, s⟫_ℝ) ha hb hab
      rcases le_total ⟪x, s⟫_ℝ ⟪y, s⟫_ℝ with h | h
      · exact hx.trans (EReal.coe_le_coe_iff.2 ((min_eq_left h).symm.le.trans hc))
      · exact hy.trans (EReal.coe_le_coe_iff.2 ((min_eq_right h).symm.le.trans hc))

/-- With finitely many outcomes, the infimum of `⟪z, s⟫` over the convex hull of the payoff
vectors is the minimum over the payoff vectors, and it is attained (Section 9). -/
theorem exists_hullInfInner_eq [Finite Ω] [Nonempty Ω] (φ : Ω → E) (s : E) :
    ∃ ω₀, hullInfInner φ s = ((⟪φ ω₀, s⟫_ℝ : ℝ) : EReal) ∧ ∀ ω, ⟪φ ω₀, s⟫_ℝ ≤ ⟪φ ω, s⟫_ℝ := by
  obtain ⟨ω₀, h₀⟩ := Finite.exists_min fun ω => ⟪φ ω, s⟫_ℝ
  refine ⟨ω₀, ?_, h₀⟩
  rw [hullInfInner_eq_iInf]
  exact le_antisymm (iInf_le (fun ω => ((⟪φ ω, s⟫_ℝ : ℝ) : EReal)) ω₀)
    (le_iInf fun ω => EReal.coe_le_coe_iff.2 (h₀ ω))

/-- Vector no-arbitrage at fee `f`, unfolded (Section 9): from every state `q`, every fill `s`
breaks even or loses in some outcome, `⟪φ ω, s⟫ ≤ C (q + s) - C q + f ‖s‖`. -/
theorem vectorNoArbitrage_iff_forall_exists_le {φ : Ω → E} {C : E → ℝ} {f : ℝ} :
    VectorNoArbitrage φ C f ↔ ∀ q s, ∃ ω, ⟪φ ω, s⟫_ℝ ≤ C (q + s) - C q + f * ‖s‖ := by
  simp only [VectorNoArbitrage, vectorFillProfit, not_forall, not_lt]
  refine forall₂_congr fun q s => exists_congr fun ω => ?_
  constructor <;> intro h <;> linarith

/-- An infimum `inf_{z ∈ K} ⟪z, s⟫` attained at a payoff vector `φ ω₀`: then `ω₀` minimizes
`⟪φ ω, s⟫`. -/
theorem le_of_hullInfInner_eq {φ : Ω → E} {s : E} {ω₀ : Ω}
    (h : hullInfInner φ s = ((⟪φ ω₀, s⟫_ℝ : ℝ) : EReal)) (ω : Ω) :
    ⟪φ ω₀, s⟫_ℝ ≤ ⟪φ ω, s⟫_ℝ := by
  have hle : hullInfInner φ s ≤ ((⟪φ ω, s⟫_ℝ : ℝ) : EReal) := by
    rw [hullInfInner_eq_iInf]
    exact iInf_le (fun ω => ((⟪φ ω, s⟫_ℝ : ℝ) : EReal)) ω
  rw [h] at hle
  exact EReal.coe_le_coe_iff.1 hle

/-- For `ε ≥ 0`, whenever every infimum `inf_{z ∈ K} ⟪z, s⟫` is attained at a payoff vector, the
vector arbitrage depth is at most `ε` exactly when on every fill some outcome pays at most
`C (q + s) - C q + ε ‖s‖` (Section 9). -/
theorem vectorArbitrageDepth_le_iff_of_attained {φ : Ω → E} {C : E → ℝ} {ε : ℝ}
    (hatt : ∀ s, ∃ ω, hullInfInner φ s = ((⟪φ ω, s⟫_ℝ : ℝ) : EReal)) (hε : 0 ≤ ε) :
    vectorArbitrageDepth φ C ≤ ε ↔ ∀ q s, ∃ ω, ⟪φ ω, s⟫_ℝ ≤ C (q + s) - C q + ε * ‖s‖ := by
  simp only [vectorArbitrageDepth, iSup_le_iff]
  refine forall_congr' fun q => ⟨fun h s => ?_, fun h s hs => ?_⟩
  · obtain ⟨ω₀, h₀⟩ := hatt s
    refine ⟨ω₀, ?_⟩
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · have key := (posPart_sub_div_le_iff (norm_pos_iff.2 hs) hε).1 (h s hs)
      rw [h₀, ← EReal.coe_sub, EReal.coe_le_coe_iff] at key
      linarith
  · obtain ⟨ω₀, h₀⟩ := hatt s
    obtain ⟨ω, hω⟩ := h s
    refine (posPart_sub_div_le_iff (norm_pos_iff.2 hs) hε).2 ?_
    rw [h₀, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [le_of_hullInfInner_eq h₀ ω]

/-- For `ε ≥ 0`, the vector arbitrage depth is at most `ε` exactly when on every fill some outcome
pays at most `C (q + s) - C q + ε ‖s‖` (Section 9). -/
theorem vectorArbitrageDepth_le_iff [Finite Ω] [Nonempty Ω] {φ : Ω → E} {C : E → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) :
    vectorArbitrageDepth φ C ≤ ε ↔ ∀ q s, ∃ ω, ⟪φ ω, s⟫_ℝ ≤ C (q + s) - C q + ε * ‖s‖ :=
  vectorArbitrageDepth_le_iff_of_attained
    (fun s => (exists_hullInfInner_eq φ s).imp fun _ h => h.1) hε

/-- **Friction characterization for vector inventories** (Section 9, lines 785-795), whenever
every infimum `inf_{z ∈ K} ⟪z, s⟫` is attained at a payoff vector: with a permitted friction
`f ≥ 0`, no state admits a fill whose profit `⟪φ ω, s⟫ - [C (q + s) - C q] - f ‖s‖` is strictly
positive in every outcome if and only if the vector arbitrage depth is at most `f`. -/
theorem vectorNoArbitrage_iff_vectorArbitrageDepth_le_of_attained {φ : Ω → E} {C : E → ℝ}
    {f : ℝ} (hatt : ∀ s, ∃ ω, hullInfInner φ s = ((⟪φ ω, s⟫_ℝ : ℝ) : EReal)) (hf : 0 ≤ f) :
    VectorNoArbitrage φ C f ↔ vectorArbitrageDepth φ C ≤ f := by
  rw [vectorNoArbitrage_iff_forall_exists_le, vectorArbitrageDepth_le_iff_of_attained hatt hf]

/-- **Friction characterization for vector inventories** (Section 9, lines 785-795): with
finitely many payoff vectors in a real inner product space and a permitted friction `f ≥ 0`, no
state admits a fill `s` whose profit `⟪φ ω, s⟫ - [C (q + s) - C q] - f ‖s‖` is strictly positive
in every outcome if and only if the vector arbitrage depth is at most `f`. -/
theorem vectorNoArbitrage_iff_vectorArbitrageDepth_le [Finite Ω] [Nonempty Ω] {φ : Ω → E}
    {C : E → ℝ} {f : ℝ} (hf : 0 ≤ f) : VectorNoArbitrage φ C f ↔ vectorArbitrageDepth φ C ≤ f := by
  rw [vectorNoArbitrage_iff_forall_exists_le, vectorArbitrageDepth_le_iff hf]

end Vector

/-- In the scalar case `E = ℝ`, `‖·‖ = |·|` (Section 9, "the scalar case being
`‖·‖ = |·|`"), the vector formula is the arbitrage depth of Section 4. -/
theorem vectorArbitrageDepth_real (φ : Ω → ℝ) (C : ℝ → ℝ) :
    vectorArbitrageDepth φ C = arbitrageDepth φ C := by
  simp only [vectorArbitrageDepth, arbitrageDepth, hullInfInner_eq_iInf, Real.inner_apply,
    Real.norm_eq_abs, worstPayoff, charge]

/-- In the scalar case `E = ℝ` the infimum of `z s` over the payoff hull is the worst payoff
`min_ω φ ω * s` (Section 9). -/
theorem hullInfInner_real (φ : Ω → ℝ) (s : ℝ) : hullInfInner φ s = worstPayoff φ s := by
  simp only [hullInfInner_eq_iInf, Real.inner_apply, worstPayoff]

/-- Non-vacuity of `vectorNoArbitrage_iff_vectorArbitrageDepth_le_of_attained` for an infinite
outcome set: the bounded regime `φ ω = ω ∈ [-1, 1]`, read with `E = ℝ`. -/
example (C : ℝ → ℝ) {f : ℝ} (hf : 0 ≤ f) :
    VectorNoArbitrage (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C f ↔
      vectorArbitrageDepth (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) C ≤ f :=
  vectorNoArbitrage_iff_vectorArbitrageDepth_le_of_attained
    (fun s => by simpa only [hullInfInner_real, Real.inner_apply]
      using forall_exists_worstPayoff_eq_bounded s) hf

end Papers.arxiv_2611_00502
