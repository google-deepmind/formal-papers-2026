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
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.EReal.Operations
public import Mathlib.Basic.Real.Sign

/-!
# Cost-function market makers: shared definitions

Definitions shared by the modules of the formalization of Peter Cotton, *Non-Convex Market
Makers: Coherence without Convexity, Friction, and Parallel Composition* (arXiv:2611.00502v1).

A path-independent cost-function market maker posts a potential `C : ℝ → ℝ` over its inventory
`q` of outstanding shares and charges `C (q + s) - C q` for a fill of `s` shares (Section 1).
A scalar security settles at `φ ω` in outcome `ω`, so the trader who takes the fill `s` is paid
`φ ω * s`. Suprema and infima that can be infinite (conjugates, trader profits, infimal
convolutions, Moreau envelopes, worst payoffs) take values in `EReal`, so that no statement
relies on the junk value of a real supremum of an unbounded set.

## Main definitions

* `charge`, `chordSlope`: the maker's charge `C (q + s) - C q` and the chord slope `d_q(s)`.
* `fillProfit`, `IsSureProfit`, `NoArbitrage`, `ChordCoherent`, `worstPayoff`: Section 2.
* `conj`, `biconj`, `HasAffineMinorant`, `envelope`, `gap`, `contactSet`, `traderProfit`:
  Section 3.
* `softThreshold`, `feeCost`: Lemma 4.
* `infConv`, `infConvFin`: Section 6. `moreau`: Proposition 9.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2611_00502

open Set

variable {Ω : Type*}

/-- The charge `C (q + s) - C q` that a path-independent maker with cost `C` takes for a fill of
`s` shares from inventory state `q` (Section 1). -/
def charge (C : ℝ → ℝ) (q s : ℝ) : ℝ :=
  C (q + s) - C q

/-- The chord slope `d_q(s) = [C (q + s) - C q] / s` of the cost `C` at state `q`
(Proposition 1 and Lemma 5). Only its values at `s ≠ 0` are used. -/
def chordSlope (C : ℝ → ℝ) (q s : ℝ) : ℝ :=
  charge C q s / s

/-- The settlement profit, in outcome `ω`, of the trader who takes the fill `s` from state `q`,
net of a proportional fee `f |s|`: `φ ω * s - [C (q + s) - C q] - f |s|` (Section 2 and
Proposition 3). With `f = 0` it is the frictionless profit of Proposition 1. -/
def fillProfit (φ : Ω → ℝ) (C : ℝ → ℝ) (f q s : ℝ) (ω : Ω) : ℝ :=
  φ ω * s - charge C q s - f * |s|

/-- An arbitrage in the strong (sure-loss) convention of Section 2: a fill whose profit, net of
the fee `f |s|`, is strictly positive in every outcome. -/
def IsSureProfit (φ : Ω → ℝ) (C : ℝ → ℝ) (f q s : ℝ) : Prop :=
  ∀ ω, 0 < fillProfit φ C f q s ω

/-- No-arbitrage at fee `f`: no state admits a sure-profit fill. `NoArbitrage φ C 0` is the
frictionless notion of Proposition 1. -/
def NoArbitrage (φ : Ω → ℝ) (C : ℝ → ℝ) (f : ℝ) : Prop :=
  ∀ q s, ¬ IsSureProfit φ C f q s

/-- Chord coherence (Proposition 1): every chord slope of `C` lies in the convex hull of the
payoffs `φ`. -/
def ChordCoherent (φ : Ω → ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ q s, s ≠ 0 → chordSlope C q s ∈ convexHull ℝ (range φ)

/-- The worst payoff `min_ω φ ω * s` of a position of `s` shares, as an extended-real infimum over
the outcomes. It is `⊤` when there are no outcomes and `⊥` when the payoffs are unbounded in the
direction of the position. -/
def worstPayoff (φ : Ω → ℝ) (s : ℝ) : EReal :=
  ⨅ ω, ((φ ω * s : ℝ) : EReal)

/-- The convex conjugate `C^*(μ) = sup_x [μ x - C x]` as an extended real (Section 3). -/
def conj (C : ℝ → ℝ) (μ : ℝ) : EReal :=
  ⨆ x, ((μ * x - C x : ℝ) : EReal)

/-- The biconjugate `C^{**}(x) = sup_μ [μ x - C^*(μ)]`, the lower convex envelope `Ĉ` of
Section 3. In `EReal`, `a - ⊤ = ⊥`, so it is `⊥` everywhere when `C^*` is identically `⊤`. -/
def biconj (C : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨆ μ, ((μ * x : ℝ) : EReal) - conj C μ

/-- `C` admits an affine minorant: some line `x ↦ a x + b` lies below `C` everywhere
(Section 3). -/
def HasAffineMinorant (C : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x, a * x + b ≤ C x

/-- The lower convex envelope `Ĉ = C^{**}` as a real-valued function. It is meaningful when `C`
admits an affine minorant, which makes `C^{**}` finite everywhere; statements that use its values
assume one (a statement without that hypothesis must hold for the junk value `0` as well). -/
def envelope (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  (biconj C x).toReal

/-- The gap `g = C - Ĉ` between the cost and its lower convex envelope (Section 3), meaningful
when `C` admits an affine minorant. -/
def gap (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  C x - envelope C x

/-- The contact set `{C = Ĉ}` (Proposition 2), stated with the extended-real biconjugate. -/
def contactSet (C : ℝ → ℝ) : Set ℝ :=
  {x | biconj C x = (C x : EReal)}

/-- The maximal expected profit `Π_C(q, μ) = sup_s [μ s - (C (q + s) - C q)]` of a myopic
risk-neutral trader with believed mean `μ` facing the maker at state `q`, as an extended-real
supremum (Proposition 2). -/
def traderProfit (C : ℝ → ℝ) (q μ : ℝ) : EReal :=
  ⨆ s, ((μ * s - charge C q s : ℝ) : EReal)

/-- The soft-threshold `T_f(x) = sign(x) max(|x| - f, 0)` (Lemma 4). -/
def softThreshold (f x : ℝ) : ℝ :=
  Real.sign x * max (|x| - f) 0

/-- The fee-bearing incremental cost `C̃_q(s) = [C (q + s) - C q] + f |s|` of Lemma 4. -/
def feeCost (C : ℝ → ℝ) (q f s : ℝ) : ℝ :=
  charge C q s + f * |s|

/-- The infimal convolution `(g₁ □ g₂)(x) = inf_y [g₁ y + g₂ (x - y)]` (Section 6). -/
def infConv (g₁ g₂ : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨅ y, ((g₁ y + g₂ (x - y) : ℝ) : EReal)

/-- The infimal convolution of finitely many costs,
`(g_1 □ ⋯ □ g_n)(Δ) = inf {∑ i, g_i (s_i) : ∑ i, s_i = Δ}` (Lemma 6). -/
def infConvFin {n : ℕ} (g : Fin n → ℝ → ℝ) (Δ : ℝ) : EReal :=
  ⨅ (s : Fin n → ℝ) (_ : ∑ i, s i = Δ), ((∑ i, g i (s i) : ℝ) : EReal)

/-- The Moreau envelope `e_λ C(x) = inf_y [C y + (x - y)^2 / (2 λ)]` of Proposition 9, the
infimal convolution of `C` with a quadratic co-quoter of liquidity `λ`. -/
def moreau (lam : ℝ) (C : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨅ y, ((C y + (x - y) ^ 2 / (2 * lam) : ℝ) : EReal)

end Papers.arxiv_2611_00502
