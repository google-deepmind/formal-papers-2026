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
public import Papers.arxiv_2611_00502.Parallel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The order book of makers in parallel

Formalization of Corollary 8 (the order book) of Section 6 of Peter Cotton, *Non-Convex Market
Makers: Coherence without Convexity, Friction, and Parallel Composition* (arXiv:2611.00502v1),
of the routing of small trades (lines 527-535), and of the example `C(q) = q^4` after
Corollary 8, for the makers in parallel of `Parallel.lean`.

## Main definitions

* `aggregateSupply`: the aggregate supply `S(p) = ∑ i, s_i(p)`.
* `realCubeRoot`: the real cube root, for the example `C(q) = q^4`.

## Main results

* `makerSupply_continuousOn`, `makerSupply_lt_of_active`, `makerSupply_hasDerivAt_of_ask_lt`,
  `makerSupply_hasDerivAt_of_lt_bid`, `makerSupply_hasDerivAt_of_mem_band`: one maker's supply
  is continuous, strictly increasing where the maker is active, with derivative `1 / C''`.
* `aggregateSupply_monotoneOn`, `aggregateSupply_eq_zero_of_mem_Ioo`, `aggregateSupply_flat`,
  `aggregateSupply_continuousOn`, `aggregateSupply_lt_of_active`,
  `aggregateSupply_strictMonoOn`, `aggregateSupply_hasDerivAt`,
  `aggregateSupply_hasDerivAt_of_contDiff`: **Corollary 8**.
* `makerSupply_pos_iff_ask_lt`, `small_buy_routes_to_best_ask`,
  `small_buy_routes_to_unique_best_ask`, `small_sell_routes_to_best_bid`: small trades route to
  the best quote, and makers are consumed in quote-price order (lines 527-533).
* `makerSupply_pow_four`, `pow_four_active_at_zero`, `not_differentiableAt_supply_pow_four`,
  `aggregateSupply_pow_four`, `pow_four_second_deriv_pos_iff`: the example `C(q) = q^4`.

## Formalization notes

* Corollary 8, "flat on any open interval contained in the interiors of all the bands": such an
  interval lies in `(max_i bid_i, min_i ask_i)`, so this is the zero region again
  (`aggregateSupply_flat`). Continuity holds on the whole domain, not only where some maker is
  active (`aggregateSupply_continuousOn`); strict increase is `S p₁ < S p₂` for `p₁ < p₂` as soon
  as some maker is active at `p₁` or at `p₂` (`aggregateSupply_lt_of_active`).
* The local-depth formula needs less than "`C²` with `C_i'' > 0`": `C_i'` differentiable at
  `q_i + s_i(p)` with positive derivative there, for the active makers
  (`aggregateSupply_hasDerivAt`); with the paper's hypotheses it is
  `aggregateSupply_hasDerivAt_of_contDiff`.
* The routing results (lines 527-533) assume, as the paper does on line 487, that internal
  cross-trades have been cleared: every bid is at most every ask. Without it a small net order can
  be filled by makers far from the best quote, crossing against each other. They also assume that
  every supply is defined at every price.
* The example `C(q) = q^4` is read with fee `0`, which the formula `S(p) = (p/4)^{1/3} + 1`
  requires; `(p/4)^{1/3}` is the real cube root `realCubeRoot`, since `Real.rpow` of a negative
  base is not the real root.

Prose without mathematical content is not formalized: the order-book reading of Corollary 8
(Marshall's horizontal summation, Mas-Colell et al., Glosten, Biais et al.).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2611_00502

open Set Filter Topology

/-! ### One maker's supply: continuity, activity and depth -/

section Supply

variable {C : ℝ → ℝ} {q f p : ℝ}

/-- The range of the marginal price `C'` of a strictly convex differentiable cost is open: it is
order-connected by Darboux's theorem and has no largest or smallest element. -/
theorem isOpen_range_deriv (hd : Differentiable ℝ C) (hsm : StrictMono (deriv C)) :
    IsOpen (range (deriv C)) := by
  have hoc : (range (deriv C)).OrdConnected := by
    rw [← image_univ]
    exact ordConnected_univ.image_deriv fun x _ => hd x
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, rfl⟩
  exact mem_of_superset (Ioo_mem_nhds (hsm (sub_one_lt x)) (hsm (lt_add_one x)))
    (Ioo_subset_Icc_self.trans (hoc.out ⟨x - 1, rfl⟩ ⟨x + 1, rfl⟩))

/-- The prices at which the supply is defined form an open set. -/
theorem isOpen_supplyDomain (hd : Differentiable ℝ C) (hsm : StrictMono (deriv C)) :
    IsOpen (supplyDomain C q f) := by
  have hR := isOpen_range_deriv hd hsm
  have h : supplyDomain C q f =
      (Iio (deriv C q + f) ∪ (fun p => p - f) ⁻¹' range (deriv C)) ∩
        (Ioi (deriv C q - f) ∪ (fun p => p + f) ⁻¹' range (deriv C)) := by
    ext p
    simp only [supplyDomain, mem_ofPred_eq, mem_inter_iff, mem_union, mem_Iio, mem_Ioi,
      mem_preimage, imp_iff_not_or, not_le]
  rw [h]
  exact (isOpen_Iio.union (hR.preimage (continuous_sub_right f))).inter
    (isOpen_Ioi.union (hR.preimage (continuous_id.add continuous_const)))

/-- Every quantity is supplied at some price: the supply maps its domain onto `ℝ`, the fill `v`
being supplied at the price `C'(q + v) + f sign(v)`. -/
theorem image_makerSupply_supplyDomain (hC : StrictConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) : makerSupply C q f '' supplyDomain C q f = univ := by
  have hsm := strictMono_deriv_of_strictConvexOn hC hd
  refine eq_univ_of_forall fun v => ?_
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hlt : deriv C (q + v) < deriv C q := hsm (by linarith)
    refine ⟨deriv C (q + v) - f, ⟨fun h => absurd h (by linarith), fun _ => ⟨q + v, by ring⟩⟩,
      ?_⟩
    rw [makerSupply_of_le_bid hf (by linarith), sub_add_cancel, invFun_deriv_apply hsm]
    ring
  · refine ⟨deriv C q, ⟨fun h => ⟨q, by linarith⟩, fun h => ⟨q, by linarith⟩⟩, ?_⟩
    rcases hf.lt_or_eq with hf0 | hf0
    · exact makerSupply_of_mem_band ⟨by linarith, by linarith⟩
    · rw [makerSupply_of_ask_le (by linarith), ← hf0, sub_zero, invFun_deriv_apply hsm, sub_self]
  · have hlt : deriv C q < deriv C (q + v) := hsm (by linarith)
    refine ⟨deriv C (q + v) + f, ⟨fun _ => ⟨q + v, by ring⟩, fun h => absurd h (by linarith)⟩,
      ?_⟩
    rw [makerSupply_of_ask_le (by linarith), add_sub_cancel_right, invFun_deriv_apply hsm]
    ring

/-- **Corollary 8** (continuity, line 551): each maker's supply is continuous on the prices at
which it is defined. A monotone map of an open set onto `ℝ` is continuous. -/
theorem makerSupply_continuousOn (hC : StrictConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) : ContinuousOn (makerSupply C q f) (supplyDomain C q f) := by
  have hsm := strictMono_deriv_of_strictConvexOn hC hd
  intro p hp
  refine (continuousAt_of_monotoneOn_of_image_mem_nhds (makerSupply_monotoneOn hC hd hf)
    ((isOpen_supplyDomain hd hsm).mem_nhds hp) ?_).continuousWithinAt
  rw [image_makerSupply_supplyDomain hC hd hf]
  exact univ_mem

/-- **Corollary 8** (strict increase, line 551): if the maker is active somewhere in `[p₁, p₂]`,
that is `p₁ < bid` or `ask < p₂`, its supply strictly increases from `p₁` to `p₂`. -/
theorem makerSupply_lt_of_active (hC : StrictConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) {p₁ p₂ : ℝ} (h₁ : p₁ ∈ supplyDomain C q f) (h₂ : p₂ ∈ supplyDomain C q f)
    (hlt : p₁ < p₂) (hact : p₁ < deriv C q - f ∨ deriv C q + f < p₂) :
    makerSupply C q f p₁ < makerSupply C q f p₂ := by
  refine lt_of_le_of_ne (makerSupply_monotoneOn hC hd hf h₁ h₂ hlt.le) fun heq => ?_
  have m₁ := makerSupply_isMin hC hd hf h₁
  have m₂ := makerSupply_isMin hC hd hf h₂
  rw [heq] at m₁
  have c₁ := feeCost_isMin_conditions hC.convexOn hd hf m₁
  have c₂ := feeCost_isMin_conditions hC.convexOn hd hf m₂
  by_cases hs : makerSupply C q f p₂ = 0
  · have a₁ := abs_le.1 (c₁.2 hs)
    have a₂ := abs_le.1 (c₂.2 hs)
    rcases hact with h | h <;> linarith [a₁.1, a₂.2]
  · have := (c₁.1 hs).symm.trans (c₂.1 hs)
    linarith

/-- The ask `C'(q) + f` is a price at which the supply is defined. -/
theorem ask_mem_supplyDomain (hf : 0 ≤ f) : deriv C q + f ∈ supplyDomain C q f :=
  ⟨fun _ => ⟨q, by ring⟩, fun h => ⟨q, by linarith⟩⟩

/-- The bid `C'(q) - f` is a price at which the supply is defined. -/
theorem bid_mem_supplyDomain (hf : 0 ≤ f) : deriv C q - f ∈ supplyDomain C q f :=
  ⟨fun h => ⟨q, by linarith⟩, fun _ => ⟨q, by ring⟩⟩

/-- On the closed band `[bid, ask]` the maker trades nothing: at the ask and at the bid the
formulas of Lemma 6 give `(C')⁻¹(m) - q = 0`. -/
theorem makerSupply_eq_zero_of_mem_Icc (hC : StrictConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) (h : deriv C q - f ≤ p ∧ p ≤ deriv C q + f) : makerSupply C q f p = 0 := by
  have hsm := strictMono_deriv_of_strictConvexOn hC hd
  rcases h.2.lt_or_eq with h2 | h2
  · rcases h.1.lt_or_eq with h1 | h1
    · exact makerSupply_of_mem_band ⟨h1, h2⟩
    · rw [makerSupply_of_le_bid hf h1.ge, ← h1, sub_add_cancel, invFun_deriv_apply hsm,
        sub_self]
  · rw [makerSupply_of_ask_le h2.ge, h2, add_sub_cancel_right, invFun_deriv_apply hsm, sub_self]

/-- Above the ask the maker sells a strictly positive quantity. -/
theorem makerSupply_pos_of_ask_lt (hC : StrictConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) (hp : p ∈ supplyDomain C q f) (h : deriv C q + f < p) :
    0 < makerSupply C q f p :=
  lt_of_eq_of_lt (makerSupply_eq_zero_of_mem_Icc hC hd hf ⟨by linarith, le_rfl⟩).symm
    (makerSupply_lt_of_active hC hd hf (ask_mem_supplyDomain hf) hp h (Or.inr h))

/-- Below the bid the maker buys a strictly positive quantity: its supply is negative. -/
theorem makerSupply_neg_of_lt_bid (hC : StrictConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) (hp : p ∈ supplyDomain C q f) (h : p < deriv C q - f) :
    makerSupply C q f p < 0 :=
  lt_of_lt_of_eq (makerSupply_lt_of_active hC hd hf hp (bid_mem_supplyDomain hf) h (Or.inl h))
    (makerSupply_eq_zero_of_mem_Icc hC hd hf ⟨le_rfl, by linarith⟩)

/-- **Makers are consumed in quote-price order** (lines 529-533): at a price `p` at or above its
bid, a maker sells a positive quantity exactly when its ask is below `p`, and trades nothing
otherwise. So a growing buy order fills the makers in the order of their asks. -/
theorem makerSupply_pos_iff_ask_lt (hC : StrictConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) (hp : p ∈ supplyDomain C q f) (hbid : deriv C q - f ≤ p) :
    0 < makerSupply C q f p ↔ deriv C q + f < p := by
  refine ⟨fun hpos => ?_, makerSupply_pos_of_ask_lt hC hd hf hp⟩
  by_contra hle
  rw [makerSupply_eq_zero_of_mem_Icc hC hd hf ⟨hbid, not_lt.1 hle⟩] at hpos
  exact lt_irrefl 0 hpos

/-- `(C')⁻¹` is non-decreasing on the range of `C'`. -/
theorem invFun_deriv_monotoneOn (hsm : StrictMono (deriv C)) :
    MonotoneOn (Function.invFun (deriv C)) (range (deriv C)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  rw [invFun_deriv_apply hsm, invFun_deriv_apply hsm]
  exact hsm.le_iff_le.1 hxy

/-- `(C')⁻¹` is continuous at every price in the range of `C'`. -/
theorem continuousAt_invFun_deriv (hd : Differentiable ℝ C) (hsm : StrictMono (deriv C))
    {y : ℝ} (hy : y ∈ range (deriv C)) : ContinuousAt (Function.invFun (deriv C)) y := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (invFun_deriv_monotoneOn hsm)
    ((isOpen_range_deriv hd hsm).mem_nhds hy) ?_
  have : Function.invFun (deriv C) '' range (deriv C) = univ :=
    eq_univ_of_forall fun x => ⟨deriv C x, ⟨x, rfl⟩, invFun_deriv_apply hsm x⟩
  rw [this]
  exact univ_mem

/-- The inverse function rule for `(C')⁻¹`: at a price `y` in the range of `C'` where `C'` is
differentiable with nonzero derivative `C''`, `(C')⁻¹` has derivative `1 / C''`. -/
theorem hasDerivAt_invFun_deriv (hd : Differentiable ℝ C) (hsm : StrictMono (deriv C))
    {y : ℝ} (hy : y ∈ range (deriv C))
    (h2 : DifferentiableAt ℝ (deriv C) (Function.invFun (deriv C) y))
    (hne : deriv (deriv C) (Function.invFun (deriv C) y) ≠ 0) :
    HasDerivAt (Function.invFun (deriv C)) (deriv (deriv C) (Function.invFun (deriv C) y))⁻¹
      y :=
  HasDerivAt.of_local_left_inverse (continuousAt_invFun_deriv hd hsm hy) h2.hasDerivAt hne
    (Filter.eventually_of_mem ((isOpen_range_deriv hd hsm).mem_nhds hy) fun _ hz =>
      deriv_invFun_deriv hz)

/-- **Corollary 8** (local depth, above the ask): at a price `p > ask` where `C'` is
differentiable at `q + s(p)` with `C''(q + s(p)) > 0`, the supply has derivative
`1 / C''(q + s(p))`. -/
theorem makerSupply_hasDerivAt_of_ask_lt (hC : StrictConvexOn ℝ univ C)
    (hd : Differentiable ℝ C) (hp : p ∈ supplyDomain C q f) (hact : deriv C q + f < p)
    (h2 : DifferentiableAt ℝ (deriv C) (q + makerSupply C q f p))
    (hpos : 0 < deriv (deriv C) (q + makerSupply C q f p)) :
    HasDerivAt (makerSupply C q f) (1 / deriv (deriv C) (q + makerSupply C q f p)) p := by
  have hsm := strictMono_deriv_of_strictConvexOn hC hd
  have hx : q + makerSupply C q f p = Function.invFun (deriv C) (p - f) := by
    rw [makerSupply_of_ask_le hact.le]
    ring
  rw [hx] at h2 hpos ⊢
  have hcomp := ((hasDerivAt_invFun_deriv hd hsm (hp.1 hact.le) h2 hpos.ne').comp_sub_const p
    f).sub_const q
  rw [one_div]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hact] with p' hp'
  exact makerSupply_of_ask_le (le_of_lt hp')

/-- **Corollary 8** (local depth, below the bid): at a price `p < bid` where `C'` is
differentiable at `q + s(p)` with `C''(q + s(p)) > 0`, the supply has derivative
`1 / C''(q + s(p))`. -/
theorem makerSupply_hasDerivAt_of_lt_bid (hC : StrictConvexOn ℝ univ C)
    (hd : Differentiable ℝ C) (hf : 0 ≤ f) (hp : p ∈ supplyDomain C q f)
    (hact : p < deriv C q - f) (h2 : DifferentiableAt ℝ (deriv C) (q + makerSupply C q f p))
    (hpos : 0 < deriv (deriv C) (q + makerSupply C q f p)) :
    HasDerivAt (makerSupply C q f) (1 / deriv (deriv C) (q + makerSupply C q f p)) p := by
  have hsm := strictMono_deriv_of_strictConvexOn hC hd
  have hx : q + makerSupply C q f p = Function.invFun (deriv C) (p + f) := by
    rw [makerSupply_of_le_bid hf hact.le]
    ring
  rw [hx] at h2 hpos ⊢
  have hcomp := ((hasDerivAt_invFun_deriv hd hsm (hp.2 hact.le) h2 hpos.ne').comp_add_const p
    f).sub_const q
  rw [one_div]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hact] with p' hp'
  exact makerSupply_of_le_bid hf (le_of_lt hp')

/-- **Corollary 8** (local depth, inside the band): strictly inside the band the supply is
locally zero, so its derivative is `0`. -/
theorem makerSupply_hasDerivAt_of_mem_band (h : deriv C q - f < p ∧ p < deriv C q + f) :
    HasDerivAt (makerSupply C q f) 0 p := by
  refine (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h.1 h.2] with p' hp'
  exact makerSupply_of_mem_band hp'

end Supply

/-- The aggregate supply `S(p) = ∑ i, s_i(p)` of `n` makers in parallel (Corollary 8). -/
def aggregateSupply {n : ℕ} (C : Fin n → ℝ → ℝ) (q f : Fin n → ℝ) (p : ℝ) : ℝ :=
  ∑ i, makerSupply (C i) (q i) (f i) p

/-! ### Corollary 8: the order book -/

section Corollary8

variable {n : ℕ} {C : Fin n → ℝ → ℝ} {q f : Fin n → ℝ}

/-- **Corollary 8** (line 548): the aggregate supply `S(p) = ∑ i, s_i(p)` is non-decreasing on
the prices at which every maker's supply is defined. -/
theorem aggregateSupply_monotoneOn (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i) :
    MonotoneOn (aggregateSupply C q f) (⋂ i, supplyDomain (C i) (q i) (f i)) := by
  intro p₁ h₁ p₂ h₂ hle
  rw [mem_iInter] at h₁ h₂
  exact Finset.sum_le_sum fun i _ =>
    makerSupply_monotoneOn (hC i) (hd i) (hf i) (h₁ i) (h₂ i) hle

/-- **Corollary 8** (lines 548-549): the aggregate supply vanishes at every price strictly inside
every maker's band. -/
theorem aggregateSupply_eq_zero_of_forall_mem_band {p : ℝ}
    (h : ∀ i, deriv (C i) (q i) - f i < p ∧ p < deriv (C i) (q i) + f i) :
    aggregateSupply C q f p = 0 :=
  Finset.sum_eq_zero fun i _ => makerSupply_of_mem_band (h i)

/-- **Corollary 8** (lines 548-549): the aggregate supply is identically zero on
`(max_i bid_i, min_i ask_i)`, for `n ≥ 1` makers. -/
theorem aggregateSupply_eq_zero_of_mem_Ioo [NeZero n] {p : ℝ}
    (hp : p ∈ Ioo (Finset.univ.sup' Finset.univ_nonempty fun i => deriv (C i) (q i) - f i)
      (Finset.univ.inf' Finset.univ_nonempty fun i => deriv (C i) (q i) + f i)) :
    aggregateSupply C q f p = 0 :=
  aggregateSupply_eq_zero_of_forall_mem_band fun i =>
    ⟨(Finset.le_sup' (fun i => deriv (C i) (q i) - f i) (Finset.mem_univ i)).trans_lt hp.1,
      hp.2.trans_le (Finset.inf'_le (fun i => deriv (C i) (q i) + f i) (Finset.mem_univ i))⟩

/-- **Corollary 8** (lines 549-550): the aggregate supply is flat on any open interval contained
in the interiors of all the bands. -/
theorem aggregateSupply_flat {a b : ℝ}
    (hab : ∀ i, Ioo a b ⊆ Ioo (deriv (C i) (q i) - f i) (deriv (C i) (q i) + f i)) :
    ∀ p ∈ Ioo a b, ∀ p' ∈ Ioo a b, aggregateSupply C q f p = aggregateSupply C q f p' :=
  fun _ hp _ hp' => by
    rw [aggregateSupply_eq_zero_of_forall_mem_band fun i => hab i hp,
      aggregateSupply_eq_zero_of_forall_mem_band fun i => hab i hp']

/-- **Corollary 8** (continuity, line 551): the aggregate supply is continuous on the prices at
which every maker's supply is defined. -/
theorem aggregateSupply_continuousOn (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i) :
    ContinuousOn (aggregateSupply C q f) (⋂ i, supplyDomain (C i) (q i) (f i)) :=
  continuousOn_finsetSum _ fun i _ =>
    (makerSupply_continuousOn (hC i) (hd i) (hf i)).mono (iInter_subset _ i)

/-- **Corollary 8** (strict increase, line 551): if some maker is active somewhere in
`[p₁, p₂]` (`p₁ < bid_i` or `ask_i < p₂`), the aggregate supply strictly increases from `p₁` to
`p₂`. -/
theorem aggregateSupply_lt_of_active (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i) {p₁ p₂ : ℝ}
    (h₁ : p₁ ∈ ⋂ i, supplyDomain (C i) (q i) (f i))
    (h₂ : p₂ ∈ ⋂ i, supplyDomain (C i) (q i) (f i)) (hlt : p₁ < p₂)
    (hact : ∃ i, p₁ < deriv (C i) (q i) - f i ∨ deriv (C i) (q i) + f i < p₂) :
    aggregateSupply C q f p₁ < aggregateSupply C q f p₂ := by
  obtain ⟨j, hj⟩ := hact
  rw [mem_iInter] at h₁ h₂
  exact Finset.sum_lt_sum
    (fun i _ => makerSupply_monotoneOn (hC i) (hd i) (hf i) (h₁ i) (h₂ i) hlt.le)
    ⟨j, Finset.mem_univ j, makerSupply_lt_of_active (hC j) (hd j) (hf j) (h₁ j) (h₂ j) hlt hj⟩

/-- **Corollary 8** (strict increase, line 551): the aggregate supply is strictly increasing on
the prices where some maker is active (`p > ask_i` or `p < bid_i` for some `i`). -/
theorem aggregateSupply_strictMonoOn (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i) :
    StrictMonoOn (aggregateSupply C q f) {p | p ∈ ⋂ i, supplyDomain (C i) (q i) (f i) ∧
      ∃ i, deriv (C i) (q i) + f i < p ∨ p < deriv (C i) (q i) - f i} := by
  rintro p₁ ⟨h₁, i, hi⟩ p₂ ⟨h₂, -⟩ hlt
  refine aggregateSupply_lt_of_active hC hd hf h₁ h₂ hlt ⟨i, ?_⟩
  rcases hi with hi | hi
  · exact Or.inr (hi.trans hlt)
  · exact Or.inl hi

/-- **Corollary 8** (local depth, lines 551-553): at a price `p` away from every band boundary,
if every active maker (`p > ask_i` or `p < bid_i`) has `C_i'` differentiable at `q_i + s_i(p)`
with `C_i''(q_i + s_i(p)) > 0`, the aggregate supply has derivative
`S'(p) = ∑_{i active} 1 / C_i''(q_i + s_i(p))`. The paper asks the active makers to be `C²` with
`C_i'' > 0`; only the second derivative at `q_i + s_i(p)` is used. -/
theorem aggregateSupply_hasDerivAt (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i) {p : ℝ}
    (hp : ∀ i, p ∈ supplyDomain (C i) (q i) (f i))
    (hb : ∀ i, p ≠ deriv (C i) (q i) - f i ∧ p ≠ deriv (C i) (q i) + f i)
    (h2 : ∀ i, (deriv (C i) (q i) + f i < p ∨ p < deriv (C i) (q i) - f i) →
      DifferentiableAt ℝ (deriv (C i)) (q i + makerSupply (C i) (q i) (f i) p) ∧
        0 < deriv (deriv (C i)) (q i + makerSupply (C i) (q i) (f i) p)) :
    HasDerivAt (aggregateSupply C q f)
      (∑ i ∈ Finset.univ.filter
          (fun i => deriv (C i) (q i) + f i < p ∨ p < deriv (C i) (q i) - f i),
        1 / deriv (deriv (C i)) (q i + makerSupply (C i) (q i) (f i) p)) p := by
  rw [Finset.sum_filter]
  have hterm : ∀ i ∈ Finset.univ, HasDerivAt (makerSupply (C i) (q i) (f i))
      (if deriv (C i) (q i) + f i < p ∨ p < deriv (C i) (q i) - f i then
        1 / deriv (deriv (C i)) (q i + makerSupply (C i) (q i) (f i) p) else 0) p := by
    intro i _
    split_ifs with hact
    · rcases hact with h | h
      · exact makerSupply_hasDerivAt_of_ask_lt (hC i) (hd i) (hp i) h
          (h2 i (Or.inl h)).1 (h2 i (Or.inl h)).2
      · exact makerSupply_hasDerivAt_of_lt_bid (hC i) (hd i) (hf i) (hp i) h
          (h2 i (Or.inr h)).1 (h2 i (Or.inr h)).2
    · obtain ⟨ha, hb'⟩ := not_or.1 hact
      exact makerSupply_hasDerivAt_of_mem_band
        ⟨lt_of_le_of_ne (not_lt.1 hb') (hb i).1.symm, lt_of_le_of_ne (not_lt.1 ha) (hb i).2⟩
  exact HasDerivAt.fun_sum hterm

/-- **Corollary 8** (local depth, lines 551-553), with the paper's hypotheses: at a price `p` away
from every band boundary, if every active maker is `C²` with `C_i'' > 0`, the aggregate supply
has derivative `S'(p) = ∑_{i active} 1 / C_i''(q_i + s_i(p))`. -/
theorem aggregateSupply_hasDerivAt_of_contDiff (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i) {p : ℝ}
    (hp : ∀ i, p ∈ supplyDomain (C i) (q i) (f i))
    (hb : ∀ i, p ≠ deriv (C i) (q i) - f i ∧ p ≠ deriv (C i) (q i) + f i)
    (h2 : ∀ i, (deriv (C i) (q i) + f i < p ∨ p < deriv (C i) (q i) - f i) →
      ContDiff ℝ 2 (C i) ∧ ∀ x, 0 < deriv (deriv (C i)) x) :
    HasDerivAt (aggregateSupply C q f)
      (∑ i ∈ Finset.univ.filter
          (fun i => deriv (C i) (q i) + f i < p ∨ p < deriv (C i) (q i) - f i),
        1 / deriv (deriv (C i)) (q i + makerSupply (C i) (q i) (f i) p)) p :=
  aggregateSupply_hasDerivAt hC hd hf hp hb fun i hi => by
    have hdd := (h2 i hi).1.differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at hdd
    exact ⟨hdd _, (h2 i hi).2 _⟩

/-- Non-vacuity of `aggregateSupply_hasDerivAt_of_contDiff`: the maker `exp` at inventory `0`
with fee `0` (marginal price `1`, `C'` onto `(0, ∞)` only) is active at `p = 2`. -/
example : ∃ d, HasDerivAt (aggregateSupply (fun _ : Fin 1 => Real.exp) (fun _ => 0)
    (fun _ => 0)) d 2 := by
  have hm : deriv Real.exp 0 = 1 := by rw [Real.deriv_exp, Real.exp_zero]
  refine ⟨_, aggregateSupply_hasDerivAt_of_contDiff (C := fun _ : Fin 1 => Real.exp)
    (q := fun _ => 0) (f := fun _ => 0) (fun _ => strictConvexOn_exp)
    (fun _ => Real.differentiable_exp) (fun _ => le_rfl) (fun _ => ⟨fun _ => ⟨Real.log 2, ?_⟩,
      fun h => ?_⟩) (fun _ => ?_) (fun _ _ => ⟨Real.contDiff_exp, fun x => ?_⟩)⟩
  · rw [Real.deriv_exp, Real.exp_log (by norm_num)]
    norm_num
  · rw [hm] at h
    norm_num at h
  · rw [hm]
    norm_num
  · simp only [Real.deriv_exp]
    exact Real.exp_pos x

/-- **A small buy order routes to the best ask** (lines 527-529). Suppose the bands overlap,
every bid at most every ask, which is the clearing of internal cross-trades assumed on line 487,
and every maker's supply is defined at every price. Then there is `δ > 0` such that at the
clearing price `p` of any buy order of size `0 < S(p) < δ`, every maker that trades posts the
lowest ask. -/
theorem small_buy_routes_to_best_ask [NeZero n] (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i)
    (hdom : ∀ i, supplyDomain (C i) (q i) (f i) = univ)
    (hover : ∀ i j, deriv (C i) (q i) - f i ≤ deriv (C j) (q j) + f j) :
    ∃ δ > 0, ∀ p, 0 < aggregateSupply C q f p → aggregateSupply C q f p < δ →
      ∀ i, makerSupply (C i) (q i) (f i) p ≠ 0 →
        deriv (C i) (q i) + f i =
          Finset.univ.inf' Finset.univ_nonempty fun j => deriv (C j) (q j) + f j := by
  set ask : Fin n → ℝ := fun j => deriv (C j) (q j) + f j
  set a := Finset.univ.inf' Finset.univ_nonempty ask
  have hD : ∀ p, p ∈ ⋂ i, supplyDomain (C i) (q i) (f i) := fun p =>
    mem_iInter.2 fun i => by rw [hdom i]; exact mem_univ p
  have hle : ∀ i, a ≤ ask i := fun i => Finset.inf'_le ask (Finset.mem_univ i)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ask
  have hbid : ∀ i, deriv (C i) (q i) - f i ≤ a := fun i =>
    (hover i i₀).trans (le_of_eq hi₀.symm)
  have hSa : aggregateSupply C q f a = 0 := Finset.sum_eq_zero fun i _ =>
    makerSupply_eq_zero_of_mem_Icc (hC i) (hd i) (hf i) ⟨hbid i, hle i⟩
  have hmono := aggregateSupply_monotoneOn (q := q) hC hd hf
  by_cases hsec : ∃ j, a < ask j
  · have hT : (Finset.univ.filter fun j => a < ask j).Nonempty := by
      obtain ⟨j, hj⟩ := hsec
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
    set a₂ := (Finset.univ.filter fun j => a < ask j).inf' hT ask
    have ha₂ : a < a₂ := (Finset.lt_inf'_iff hT).2 fun j hj => (Finset.mem_filter.1 hj).2
    refine ⟨aggregateSupply C q f a₂, hSa ▸ aggregateSupply_lt_of_active hC hd hf (hD a) (hD a₂)
      ha₂ ⟨i₀, Or.inr (lt_of_eq_of_lt hi₀.symm ha₂)⟩, fun p hpos hlt i hi => ?_⟩
    by_contra hne
    have hai : a < ask i := lt_of_le_of_ne (hle i) (Ne.symm hne)
    have ha₂i : a₂ ≤ ask i := Finset.inf'_le ask (Finset.mem_filter.2 ⟨Finset.mem_univ i, hai⟩)
    have hpa₂ : p < a₂ := by
      by_contra h
      exact absurd (hmono (hD a₂) (hD p) (not_lt.1 h)) (not_le.2 hlt)
    have hap : a < p := by
      by_contra h
      have := hmono (hD p) (hD a) (not_lt.1 h)
      rw [hSa] at this
      linarith
    exact hi (makerSupply_of_mem_band ⟨(hbid i).trans_lt hap, hpa₂.trans_le ha₂i⟩)
  · exact ⟨1, one_pos, fun p _ _ i _ => le_antisymm (not_lt.1 fun h => hsec ⟨i, h⟩) (hle i)⟩

/-- **A small buy order routes to the best ask alone unless it is tied** (lines 527-529): if
moreover maker `i₀` alone posts the lowest ask, a small enough buy order is filled by maker `i₀`
alone. -/
theorem small_buy_routes_to_unique_best_ask [NeZero n] (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i)
    (hdom : ∀ i, supplyDomain (C i) (q i) (f i) = univ)
    (hover : ∀ i j, deriv (C i) (q i) - f i ≤ deriv (C j) (q j) + f j) {i₀ : Fin n}
    (hbest : ∀ j, j ≠ i₀ → deriv (C i₀) (q i₀) + f i₀ < deriv (C j) (q j) + f j) :
    ∃ δ > 0, ∀ p, 0 < aggregateSupply C q f p → aggregateSupply C q f p < δ →
      ∀ i, makerSupply (C i) (q i) (f i) p ≠ 0 → i = i₀ := by
  obtain ⟨δ, hδ, h⟩ := small_buy_routes_to_best_ask hC hd hf hdom hover
  refine ⟨δ, hδ, fun p h₁ h₂ i hi => ?_⟩
  by_contra hne
  have e := h p h₁ h₂ i hi
  have hlt := hbest i hne
  have hle : Finset.univ.inf' Finset.univ_nonempty (fun j => deriv (C j) (q j) + f j) ≤
      deriv (C i₀) (q i₀) + f i₀ := Finset.inf'_le _ (Finset.mem_univ i₀)
  linarith

/-- **A small sell order routes to the best bid** (lines 527-529), the mirror image of
`small_buy_routes_to_best_ask`: with overlapping bands and supplies defined at every price,
there is `δ > 0` such that at the clearing price `p` of any sell order of size
`-δ < S(p) < 0`, every maker that trades posts the highest bid. -/
theorem small_sell_routes_to_best_bid [NeZero n] (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i)
    (hdom : ∀ i, supplyDomain (C i) (q i) (f i) = univ)
    (hover : ∀ i j, deriv (C i) (q i) - f i ≤ deriv (C j) (q j) + f j) :
    ∃ δ > 0, ∀ p, -δ < aggregateSupply C q f p → aggregateSupply C q f p < 0 →
      ∀ i, makerSupply (C i) (q i) (f i) p ≠ 0 →
        deriv (C i) (q i) - f i =
          Finset.univ.sup' Finset.univ_nonempty fun j => deriv (C j) (q j) - f j := by
  set bid : Fin n → ℝ := fun j => deriv (C j) (q j) - f j
  set b := Finset.univ.sup' Finset.univ_nonempty bid
  have hD : ∀ p, p ∈ ⋂ i, supplyDomain (C i) (q i) (f i) := fun p =>
    mem_iInter.2 fun i => by rw [hdom i]; exact mem_univ p
  have hge : ∀ i, bid i ≤ b := fun i => Finset.le_sup' bid (Finset.mem_univ i)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty bid
  have hask : ∀ i, b ≤ deriv (C i) (q i) + f i := fun i => (le_of_eq hi₀).trans (hover i₀ i)
  have hSb : aggregateSupply C q f b = 0 := Finset.sum_eq_zero fun i _ =>
    makerSupply_eq_zero_of_mem_Icc (hC i) (hd i) (hf i) ⟨hge i, hask i⟩
  have hmono := aggregateSupply_monotoneOn (q := q) hC hd hf
  by_cases hsec : ∃ j, bid j < b
  · have hT : (Finset.univ.filter fun j => bid j < b).Nonempty := by
      obtain ⟨j, hj⟩ := hsec
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
    set b₂ := (Finset.univ.filter fun j => bid j < b).sup' hT bid
    have hb₂ : b₂ < b := (Finset.sup'_lt_iff hT).2 fun j hj => (Finset.mem_filter.1 hj).2
    have hneg : aggregateSupply C q f b₂ < 0 := hSb ▸ aggregateSupply_lt_of_active hC hd hf
      (hD b₂) (hD b) hb₂ ⟨i₀, Or.inl (lt_of_lt_of_eq hb₂ hi₀)⟩
    refine ⟨-aggregateSupply C q f b₂, by linarith, fun p hgt hlt i hi => ?_⟩
    by_contra hne
    have hbi : bid i < b := lt_of_le_of_ne (hge i) hne
    have hb₂i : bid i ≤ b₂ := Finset.le_sup' bid (Finset.mem_filter.2 ⟨Finset.mem_univ i, hbi⟩)
    have hpb₂ : b₂ < p := by
      by_contra h
      have := hmono (hD p) (hD b₂) (not_lt.1 h)
      linarith
    have hpb : p < b := by
      by_contra h
      have := hmono (hD b) (hD p) (not_lt.1 h)
      rw [hSb] at this
      linarith
    exact hi (makerSupply_of_mem_band ⟨hb₂i.trans_lt hpb₂, hpb.trans_le (hask i)⟩)
  · exact ⟨1, one_pos, fun p _ _ i _ => le_antisymm (hge i) (not_lt.1 fun h => hsec ⟨i, h⟩)⟩

/-- Non-vacuity of the routing results: two makers with cost `x^2` at inventory `0` and fees `1`
and `2` have overlapping bands `[-1, 1]` and `[-2, 2]`; maker `0` alone posts the best ask `1`,
so a small buy order is filled by maker `0` alone. -/
example : ∃ δ > 0, ∀ p, 0 < aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0)
      ![1, 2] p →
    aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0) ![1, 2] p < δ →
      ∀ i, makerSupply (fun x : ℝ => x ^ 2) 0 (![1, 2] i) p ≠ 0 → i = 0 := by
  refine small_buy_routes_to_unique_best_ask (C := fun _ : Fin 2 => fun x : ℝ => x ^ 2)
    (q := fun _ => 0) (f := ![1, 2]) (fun _ => Even.strictConvexOn_pow even_two two_ne_zero)
    (fun _ => differentiable_pow 2) (fun i => ?_) (fun _ => supplyDomain_sq_cost _ _)
    (fun i j => ?_) (fun j hj => ?_)
  · fin_cases i <;> norm_num
  · simp only [deriv_sq_cost]
    fin_cases i <;> fin_cases j <;> norm_num
  · simp only [deriv_sq_cost]
    fin_cases j
    · exact absurd rfl hj
    · norm_num

/-- Non-vacuity of the monotonicity, continuity and strict-increase parts of Corollary 8: two
makers with cost `x^2`, inventory `0` and fee `1` (band `(-1, 1)`); the maker is active at `2`,
so the aggregate supply strictly increases from `0` to `2`. -/
example : MonotoneOn (aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0)
      (fun _ => 1)) univ ∧
    ContinuousOn (aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0)
      (fun _ => 1)) univ ∧
    aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0) (fun _ => 1) 0 <
      aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0) (fun _ => 1) 2 ∧
    StrictMonoOn (aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0)
      (fun _ => 1)) (Ioi 1) := by
  have hC : ∀ _ : Fin 2, StrictConvexOn ℝ univ (fun x : ℝ => x ^ 2) :=
    fun _ => Even.strictConvexOn_pow even_two two_ne_zero
  have hd : ∀ _ : Fin 2, Differentiable ℝ (fun x : ℝ => x ^ 2) := fun _ => differentiable_pow 2
  have hdom : (⋂ _i : Fin 2, supplyDomain (fun x : ℝ => x ^ 2) 0 1) = univ := by
    simp [supplyDomain_sq_cost]
  have hmono := aggregateSupply_monotoneOn (C := fun _ : Fin 2 => fun x : ℝ => x ^ 2)
    (q := fun _ => 0) (f := fun _ => 1) hC hd (fun _ => zero_le_one)
  have hcont := aggregateSupply_continuousOn (C := fun _ : Fin 2 => fun x : ℝ => x ^ 2)
    (q := fun _ => 0) (f := fun _ => 1) hC hd (fun _ => zero_le_one)
  simp only [hdom] at hmono hcont
  refine ⟨hmono, hcont, aggregateSupply_lt_of_active hC hd (fun _ => zero_le_one)
    (by simp [supplyDomain_sq_cost]) (by simp [supplyDomain_sq_cost]) (by norm_num) ⟨0, Or.inr ?_⟩,
    (aggregateSupply_strictMonoOn hC hd (fun _ => zero_le_one)).mono fun p hp =>
      ⟨by simp [supplyDomain_sq_cost], 0, Or.inl ?_⟩⟩
  · simp only [deriv_sq_cost]
    norm_num
  · simp only [deriv_sq_cost]
    linarith [mem_Ioi.1 hp]

/-- Non-vacuity of `aggregateSupply_eq_zero_of_mem_Ioo` and `aggregateSupply_flat`: for two
makers with cost `x^2`, inventory `0` and fee `1`, `(max_i bid_i, min_i ask_i) = (-1, 1)`
contains `0`, and the aggregate supply is flat on `(-1/2, 1/2)`. -/
example : aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0) (fun _ => 1) 0 = 0 ∧
    ∀ p ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ p' ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0) (fun _ => 1) p =
        aggregateSupply (fun _ : Fin 2 => fun x : ℝ => x ^ 2) (fun _ => 0) (fun _ => 1) p' := by
  refine ⟨aggregateSupply_eq_zero_of_mem_Ioo ⟨(Finset.sup'_lt_iff _).2 fun i _ => ?_,
    (Finset.lt_inf'_iff _).2 fun i _ => ?_⟩, aggregateSupply_flat fun i => Ioo_subset_Ioo ?_ ?_⟩ <;>
  · simp only [deriv_sq_cost]
    norm_num

end Corollary8

/-! ### The example `C(q) = q^4` (lines 556-558) -/

/-- The real cube root `∛x = sign(x) |x|^{1/3}`. `Real.rpow` of a negative base is not the real
cube root, so the sign is split off. -/
def realCubeRoot (x : ℝ) : ℝ :=
  Real.sign x * |x| ^ ((1 : ℝ) / 3)

/-- `realCubeRoot` is the real cube root: `(∛x)^3 = x`. -/
theorem realCubeRoot_pow_three (x : ℝ) : realCubeRoot x ^ 3 = x := by
  have h : (|x| ^ ((1 : ℝ) / 3)) ^ 3 = |x| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
    norm_num
  rw [realCubeRoot, mul_pow, h]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]
    ring

/-- `∛x = 0` exactly when `x = 0`. -/
theorem realCubeRoot_eq_zero_iff {x : ℝ} : realCubeRoot x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← realCubeRoot_pow_three x, h]
    norm_num
  · rintro rfl
    simp [realCubeRoot]

/-- The cost `C(q) = q^4` has marginal price `4 q^3`. -/
theorem deriv_pow_four : deriv (fun x : ℝ => x ^ 4) = fun x => 4 * x ^ 3 := by
  funext x
  rw [deriv_pow_field]
  norm_num

/-- The cost `C(q) = q^4` has `C''(q) = 12 q^2`. -/
theorem deriv_deriv_pow_four : deriv (deriv fun x : ℝ => x ^ 4) = fun x => 12 * x ^ 2 := by
  rw [deriv_pow_four]
  funext x
  rw [((hasDerivAt_pow 3 x).const_mul 4).deriv]
  push_cast
  ring

/-- The marginal price `4 q^3` of `q^4` is strictly increasing. -/
theorem strictMono_deriv_pow_four : StrictMono (deriv fun x : ℝ => x ^ 4) := by
  rw [deriv_pow_four]
  exact (Odd.strictMono_pow ⟨1, rfl⟩).const_mul (by norm_num)

/-- `C'(∛(y/4)) = y` for `C(q) = q^4`. -/
theorem deriv_pow_four_realCubeRoot (y : ℝ) :
    deriv (fun x : ℝ => x ^ 4) (realCubeRoot (y / 4)) = y := by
  rw [deriv_pow_four]
  change 4 * realCubeRoot (y / 4) ^ 3 = y
  rw [realCubeRoot_pow_three]
  ring

/-- `(C')⁻¹(y) = ∛(y/4)` for `C(q) = q^4`. -/
theorem invFun_deriv_pow_four (y : ℝ) :
    Function.invFun (deriv fun x : ℝ => x ^ 4) y = realCubeRoot (y / 4) := by
  calc Function.invFun (deriv fun x : ℝ => x ^ 4) y
      = Function.invFun (deriv fun x : ℝ => x ^ 4)
          (deriv (fun x : ℝ => x ^ 4) (realCubeRoot (y / 4))) := by
        rw [deriv_pow_four_realCubeRoot]
    _ = realCubeRoot (y / 4) := invFun_deriv_apply strictMono_deriv_pow_four _

/-- **The example `C(q) = q^4`** (lines 556-557): the maker `C(q) = q^4` at inventory `q = -1`,
with fee `0`, is differentiable and strictly convex, its supply is defined at every price, and
it is `S(p) = ∛(p/4) + 1`. -/
theorem makerSupply_pow_four :
    Differentiable ℝ (fun x : ℝ => x ^ 4) ∧ StrictConvexOn ℝ univ (fun x : ℝ => x ^ 4) ∧
      supplyDomain (fun x : ℝ => x ^ 4) (-1) 0 = univ ∧
      ∀ p, makerSupply (fun x : ℝ => x ^ 4) (-1) 0 p = realCubeRoot (p / 4) + 1 := by
  refine ⟨differentiable_pow 4, Even.strictConvexOn_pow ⟨2, rfl⟩ (by norm_num),
    supplyDomain_eq_univ_of_surjective fun y => ⟨_, deriv_pow_four_realCubeRoot y⟩,
    fun p => ?_⟩
  unfold makerSupply
  split_ifs with h1 h2
  · rw [sub_zero, invFun_deriv_pow_four]
    ring
  · rw [add_zero, invFun_deriv_pow_four]
    ring
  · exfalso
    linarith [not_le.1 h1, not_le.1 h2]

/-- **The example `C(q) = q^4`** (line 557): the maker is active at `p = 0`, above its ask
`C'(-1) = -4`, where it supplies `S(0) = 1`. -/
theorem pow_four_active_at_zero :
    deriv (fun x : ℝ => x ^ 4) (-1) + 0 < 0 ∧ makerSupply (fun x : ℝ => x ^ 4) (-1) 0 0 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [deriv_pow_four]
    norm_num
  · rw [makerSupply_pow_four.2.2.2]
    simp [realCubeRoot]

/-- **The example `C(q) = q^4`** (line 557): the supply is not differentiable at `p = 0`. -/
theorem not_differentiableAt_supply_pow_four :
    ¬ DifferentiableAt ℝ (makerSupply (fun x : ℝ => x ^ 4) (-1) 0) 0 := by
  intro h
  rw [show makerSupply (fun x : ℝ => x ^ 4) (-1) 0 = fun p => realCubeRoot (p / 4) + 1 from
    funext makerSupply_pow_four.2.2.2] at h
  have h1 := (h.hasDerivAt.sub_const 1).pow 3
  have e : (fun p : ℝ => realCubeRoot (p / 4) + 1 - 1) ^ 3 = fun p => p / 4 := by
    funext p
    simp only [Pi.pow_apply, add_sub_cancel_right, realCubeRoot_pow_three]
  rw [e] at h1
  have h2 : HasDerivAt (fun p : ℝ => p / 4) (1 / 4) 0 := (hasDerivAt_id' 0).div_const 4
  have := h1.unique h2
  simp [realCubeRoot] at this

/-- **The example `C(q) = q^4`** (lines 556-557), as an order book with this one maker: the
aggregate supply `S` is the maker's supply `∛(p/4) + 1`, and it is not differentiable at the
active price `p = 0`. -/
theorem aggregateSupply_pow_four :
    aggregateSupply (fun _ : Fin 1 => fun x : ℝ => x ^ 4) (fun _ => -1) (fun _ => 0) =
        (fun p => realCubeRoot (p / 4) + 1) ∧
      ¬ DifferentiableAt ℝ
        (aggregateSupply (fun _ : Fin 1 => fun x : ℝ => x ^ 4) (fun _ => -1) (fun _ => 0)) 0 := by
  have e : aggregateSupply (fun _ : Fin 1 => fun x : ℝ => x ^ 4) (fun _ => -1) (fun _ => 0) =
      makerSupply (fun x : ℝ => x ^ 4) (-1) 0 := by
    funext p
    simp [aggregateSupply]
  rw [e]
  exact ⟨funext makerSupply_pow_four.2.2.2, not_differentiableAt_supply_pow_four⟩

/-- **The example `C(q) = q^4`** (lines 557-558): `C''(q + s(p)) = 12 ∛(p/4)^2` is positive
exactly when `p ≠ 0`, so the depth formula's hypothesis `C'' > 0` fails exactly at `p = 0`,
where `q + s(0) = 0`. -/
theorem pow_four_second_deriv_pos_iff (p : ℝ) :
    0 < deriv (deriv fun x : ℝ => x ^ 4) (-1 + makerSupply (fun x : ℝ => x ^ 4) (-1) 0 p) ↔
      p ≠ 0 := by
  rw [makerSupply_pow_four.2.2.2, deriv_deriv_pow_four,
    show -1 + (realCubeRoot (p / 4) + 1) = realCubeRoot (p / 4) by ring]
  change 0 < 12 * realCubeRoot (p / 4) ^ 2 ↔ p ≠ 0
  constructor
  · rintro h rfl
    simp [realCubeRoot] at h
  · intro hp
    have : realCubeRoot (p / 4) ≠ 0 := fun h0 => hp (by
      have := realCubeRoot_eq_zero_iff.1 h0
      linarith)
    have := sq_pos_of_ne_zero this
    linarith

/-- Non-vacuity of the local-depth formula `aggregateSupply_hasDerivAt`: the maker `q^4` at
`q = -1` with fee `0` is active at `p = 1`, away from its band `{-4}`, with
`C''(q + s(1)) > 0`. -/
example : HasDerivAt (aggregateSupply (fun _ : Fin 1 => fun x : ℝ => x ^ 4) (fun _ => -1)
      (fun _ => 0))
    (∑ _i ∈ Finset.univ.filter (fun _ : Fin 1 =>
        deriv (fun x : ℝ => x ^ 4) (-1) + 0 < 1 ∨ 1 < deriv (fun x : ℝ => x ^ 4) (-1) - 0),
      1 / deriv (deriv fun x : ℝ => x ^ 4)
        (-1 + makerSupply (fun x : ℝ => x ^ 4) (-1) 0 1)) 1 := by
  have hm4 : deriv (fun x : ℝ => x ^ 4) (-1) = -4 := by
    rw [deriv_pow_four]
    norm_num
  refine aggregateSupply_hasDerivAt (C := fun _ : Fin 1 => fun x : ℝ => x ^ 4)
    (q := fun _ => -1) (f := fun _ => 0) (fun _ => makerSupply_pow_four.2.1)
    (fun _ => makerSupply_pow_four.1) (fun _ => le_rfl)
    (fun _ => by rw [makerSupply_pow_four.2.2.1]; exact mem_univ _) (fun _ => ?_)
    (fun _ _ => ⟨?_, ?_⟩)
  · simp only [hm4]
    norm_num
  · rw [deriv_pow_four]
    exact ((differentiable_pow 3).const_mul 4).differentiableAt
  · exact (pow_four_second_deriv_pos_iff 1).2 one_ne_zero

end Papers.arxiv_2611_00502
