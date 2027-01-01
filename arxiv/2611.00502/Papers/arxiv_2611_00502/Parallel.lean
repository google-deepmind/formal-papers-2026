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
public import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2611_00502.FeeSpread
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Data.EReal.BigOperators

/-!
# Makers in parallel

Formalization of Section 6 of Peter Cotton, *Non-Convex Market Makers: Coherence without
Convexity, Friction, and Parallel Composition* (arXiv:2611.00502v1), through Lemma 6 and
Remark 7, with the remark of Section 1 on precision-weighted estimation (lines 141-148).
Corollary 8, the routing of small trades and the example `C(q) = q^4` are in
`ParallelOrderBook.lean`.

Makers `i : Fin n` hold inventories `q i` and have costs `C i` that are differentiable and
strictly convex, fees `f i ≥ 0`, marginal prices `m_i = C_i'(q_i)`, asks `m_i + f_i` and bids
`m_i - f_i`. Their merge is the infimal convolution `C̃ = C̃_1 □ ⋯ □ C̃_n` (`infConvFin`) of the
fee-bearing incremental costs `C̃_i = feeCost (C i) (q i) (f i)` of Lemma 4.

## Main definitions

* `conjEReal`: the conjugate of an extended-real-valued function, such as an infimal
  convolution.
* `quadraticMaker`: the zero-fee quadratic maker `m s + s^2 / (2 λ)`; `perspectiveCost`: the
  perspective family `C_b(q) = b C₁(q / b)`.
* `makerSupply`, `supplyDomain`: the supply `s_i(p)` of Lemma 6 and the prices at which
  `(C_i')⁻¹` is defined.

## Main results

* `quadraticMakers_infConv_zero`, `quadraticMakers_infConv_zero_lt_zero_iff`: the normalization
  example (lines 478-491).
* `conjEReal_infConvFin`: the conjugate of an infimal convolution of real-valued costs is the sum
  of the conjugates; `lemma6_conj_infConvFin_feeCost`: **Lemma 6 (i)**, a sum of soft-thresholded
  profit functions.
* `makerSupply_isMin`, `makerSupply_monotoneOn`: each supply minimizes `C̃_i(s) - p s` and is
  non-decreasing (Lemma 6); `feeCost_isMin_conditions`: the first-order conditions;
  `makerSupply_eq_shift_of_ask_le`, `makerSupply_eq_shift_of_le_bid`: the fee is a horizontal
  shift of the supply curve (lines 525-526).
* `lemma6_split_attains`, `lemma6_optimal_split`: **Lemma 6 (ii)**; `lemma6_sparse`:
  **Lemma 6 (iii)**.
* `remark7_conj_infConvFin_charge`, `perspectiveCost_infConv`, `quadraticMakers_infConv`:
  **Remark 7** (conjugate regularisers add, liquidity adds, Gaussian fusion), and
  `quadraticMakers_infConvFin`: precision-weighted estimation is a market of data points
  (Section 1).

## Formalization notes

* `(C_i')⁻¹` is `Function.invFun (deriv (C i))`. For a strictly convex differentiable cost the
  derivative is strictly increasing, so this is the unique preimage at every price in the range
  of `C_i'` (`deriv_invFun_deriv`, `invFun_deriv_apply`). The paper asks `C_i'` to be onto "the
  price range of interest"; every result assumes only that the prices it uses lie in
  `supplyDomain`: `p - f_i` in the range of `C_i'` when `p ≥ ask_i`, and `p + f_i` when
  `p ≤ bid_i`. When `C_i'` is onto, `supplyDomain` is everything
  (`supplyDomain_eq_univ_of_surjective`).
* Lemma 6 (i) holds for every family of real-valued costs (`conjEReal_infConvFin`, no convexity);
  the soft-threshold form needs each `C_i` convex and differentiable at `q_i` (Lemma 4). The
  conjugate of the extended-real-valued convolution is `conjEReal`, which is `+∞` wherever the
  convolution takes the value `-∞`.
* Lemma 6 (ii) is proved as in the paper's hint without Rockafellar's multiplier rule: each
  `s_i(p*)` minimizes `C̃_i(s) - p* s` (`makerSupply_isMin`), so the split is optimal, and an
  optimal split must minimize every term, which gives the first-order conditions
  (`feeCost_isMin_conditions`).
* "Liquidity adds" (Remark 7) needs the base cost `C₁` to be convex, part of the section's
  standing assumptions but not restated in the remark: for `C₁(q) = -q^2` the merge is `-∞` at `0`
  (`perspectiveCost_infConv_not_convex`).

Not formalized: the remark that without differentiability and strict convexity the statements
hold with `(C_i')⁻¹` read as a subgradient correspondence (lines 474-476), and prose without
mathematical content: the internal arbitrage paid "again and again" (lines 488-490), the reading
of the computation as a scalar monotone root-find, the lasso and transaction-cost analogies, and
the references to Bhaskara et al. and Barrieu and El Karoui.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2611_00502

open Set Filter Topology

/-! ### The conjugate of an infimal convolution (Lemma 6 (i)) -/

/-- The convex conjugate `F^*(p) = sup_x [p x - F x]` of an extended-real-valued function `F`,
such as an infimal convolution (Lemma 6 (i)). In `EReal`, `a - ⊥ = ⊤`, so `F^*` is identically
`+∞` as soon as `F` takes the value `-∞`, the convention of convex analysis. On real-valued
functions it is the conjugate `conj` of Section 3 (`conjEReal_coe`). -/
def conjEReal (F : ℝ → EReal) (p : ℝ) : EReal :=
  ⨆ x, ((p * x : ℝ) : EReal) - F x

/-- On real-valued functions `conjEReal` is the conjugate `conj` of Section 3. -/
theorem conjEReal_coe (C : ℝ → ℝ) (p : ℝ) :
    conjEReal (fun x => (C x : EReal)) p = conj C p :=
  rfl

/-- Every split `s` of `Δ` bounds the infimal convolution from above:
`(g_1 □ ⋯ □ g_n)(Δ) ≤ ∑ i, g_i(s_i)`. -/
theorem infConvFin_le_of_sum_eq {n : ℕ} (g : Fin n → ℝ → ℝ) {Δ : ℝ} (s : Fin n → ℝ)
    (hs : ∑ i, s i = Δ) : infConvFin g Δ ≤ ((∑ i, g i (s i) : ℝ) : EReal) :=
  iInf₂_le (f := fun (t : Fin n → ℝ) (_ : ∑ i, t i = Δ) => ((∑ i, g i (t i) : ℝ) : EReal)) s hs

/-- A lower bound for the cost of every split of `Δ` is a lower bound for the infimal
convolution at `Δ`. -/
theorem le_infConvFin_of_forall {n : ℕ} {g : Fin n → ℝ → ℝ} {Δ : ℝ} {c : EReal}
    (h : ∀ s : Fin n → ℝ, ∑ i, s i = Δ → c ≤ ((∑ i, g i (s i) : ℝ) : EReal)) :
    c ≤ infConvFin g Δ :=
  le_iInf₂ h

/-- In `EReal`, `a - b ≤ c ↔ a - c ≤ b` for a real `a`. -/
private theorem coe_sub_le_comm {a : ℝ} {b c : EReal} :
    (a : EReal) - b ≤ c ↔ (a : EReal) - c ≤ b := by
  induction b with
  | bot =>
    induction c with
    | bot => exact Iff.rfl
    | top => simp [EReal.sub_top]
    | coe c => simp [← EReal.coe_sub]
  | top =>
    induction c with
    | bot => simp [EReal.sub_top]
    | top => exact Iff.rfl
    | coe c => simp [EReal.sub_top]
  | coe b =>
    induction c with
    | bot => simp [← EReal.coe_sub]
    | top => simp [EReal.sub_top]
    | coe c =>
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

/-- In `EReal`, a finite sum of suprema of real families is at most the supremum of the sums
over all choices of one index per family. -/
private theorem sum_iSup_le_iSup_sum {n : ℕ} (h : Fin n → ℝ → ℝ) :
    ∑ i, ⨆ x, ((h i x : ℝ) : EReal) ≤ ⨆ s : Fin n → ℝ, ((∑ i, h i (s i) : ℝ) : EReal) := by
  induction n with
  | zero => exact le_iSup_of_le (fun _ => 0) (by simp)
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    refine (add_le_add le_rfl (ih fun i => h i.succ)).trans ?_
    refine EReal.add_le_of_forall_lt fun a ha b hb => ?_
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 ha
    obtain ⟨t, ht⟩ := lt_iSup_iff.1 hb
    refine le_iSup_of_le (Fin.cons x t : Fin (n + 1) → ℝ) ?_
    rw [Fin.sum_univ_succ, EReal.coe_add]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact add_le_add hx.le ht.le

/-- **Lemma 6 (i)**, general form (the conjugate-sum identity for an infimal convolution, lines
505 and 514): for any real-valued costs `g_1, …, g_n`, the conjugate of their infimal convolution
is the sum of their conjugates, `(g_1 □ ⋯ □ g_n)^* = g_1^* + ⋯ + g_n^*`, an identity of extended
reals. No convexity is needed. -/
theorem conjEReal_infConvFin {n : ℕ} (g : Fin n → ℝ → ℝ) (p : ℝ) :
    conjEReal (infConvFin g) p = ∑ i, conj (g i) p := by
  have hsplit : ∀ s : Fin n → ℝ,
      ((p * ∑ i, s i : ℝ) : EReal) - ((∑ i, g i (s i) : ℝ) : EReal) ≤ ∑ i, conj (g i) p := by
    intro s
    rw [← EReal.coe_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, EReal.coe_finsetSum]
    exact Finset.sum_le_sum fun i _ => le_iSup (fun x => ((p * x - g i x : ℝ) : EReal)) (s i)
  apply le_antisymm
  · refine iSup_le fun x => coe_sub_le_comm.2 (le_infConvFin_of_forall fun s hs =>
      coe_sub_le_comm.1 ?_)
    rw [← hs]
    exact hsplit s
  · refine (sum_iSup_le_iSup_sum fun i x => p * x - g i x).trans (iSup_le fun s => ?_)
    have e : ((∑ i, (p * s i - g i (s i)) : ℝ) : EReal) =
        ((p * ∑ i, s i : ℝ) : EReal) - ((∑ i, g i (s i) : ℝ) : EReal) := by
      rw [← EReal.coe_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [e]
    exact le_iSup_of_le (∑ i, s i)
      (EReal.sub_le_sub le_rfl (infConvFin_le_of_sum_eq g s rfl))

/-- **Lemma 6 (i)** (lines 504-506): the conjugate of the merged fee-bearing cost
`C̃ = C̃_1 □ ⋯ □ C̃_n` is the sum of the makers' conjugates, `C̃^* = ∑ i, C̃_i^*`. -/
theorem lemma6_conj_eq_sum_conj {n : ℕ} (C : Fin n → ℝ → ℝ) (q f : Fin n → ℝ) (p : ℝ) :
    conjEReal (infConvFin fun i => feeCost (C i) (q i) (f i)) p =
      ∑ i, conj (feeCost (C i) (q i) (f i)) p :=
  conjEReal_infConvFin _ p

/-- **Lemma 6 (i)** (lines 504-506, with Lemma 4): `C̃^*` is a sum of soft-thresholded profit
functions, `C̃^*(p) = ∑ i, Π_{C_i}(q_i, m_i + T_{f_i}(p - m_i))` with `m_i = C_i'(q_i)`, where
`Π_C(q, μ) = g_q^*(μ)` is the maximal expected profit of Proposition 2 (`traderProfit`). Only
convexity of each `C_i`, differentiability at `q_i` and `f_i ≥ 0` are used; the paper's makers
are strictly convex and differentiable everywhere. -/
theorem lemma6_conj_infConvFin_feeCost {n : ℕ} {C : Fin n → ℝ → ℝ} {q f : Fin n → ℝ}
    (hC : ∀ i, ConvexOn ℝ univ (C i)) (hd : ∀ i, DifferentiableAt ℝ (C i) (q i))
    (hf : ∀ i, 0 ≤ f i) (p : ℝ) :
    conjEReal (infConvFin fun i => feeCost (C i) (q i) (f i)) p =
      ∑ i, traderProfit (C i) (q i)
        (deriv (C i) (q i) + softThreshold (f i) (p - deriv (C i) (q i))) := by
  rw [conjEReal_infConvFin]
  exact Finset.sum_congr rfl fun i _ => conj_feeCost_eq (hC i) (hd i) (hf i) p

/-- Non-vacuity of `lemma6_conj_infConvFin_feeCost`: two makers with cost `exp` at inventory `0`
(marginal price `1`) and fee `1`. -/
example (p : ℝ) : conjEReal (infConvFin fun _ : Fin 2 => feeCost Real.exp 0 1) p =
    ∑ _i : Fin 2, traderProfit Real.exp 0 (1 + softThreshold 1 (p - 1)) := by
  have h := lemma6_conj_infConvFin_feeCost (C := fun _ : Fin 2 => Real.exp) (q := fun _ => 0)
    (f := fun _ => 1) (fun _ => convexOn_exp) (fun _ => Real.differentiableAt_exp)
    (fun _ => zero_le_one) p
  rw [Real.deriv_exp, Real.exp_zero] at h
  exact h

/-- The binary infimal convolution `g₁ □ g₂` of Section 6 is the case `n = 2` of
`infConvFin`. -/
theorem infConv_eq_infConvFin_two (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    infConv g₁ g₂ x = infConvFin ![g₁, g₂] x := by
  apply le_antisymm
  · refine le_infConvFin_of_forall fun s hs => iInf_le_of_le (s 0) (le_of_eq ?_)
    rw [Fin.sum_univ_two] at hs
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show x - s 0 = s 1 by linarith]
  · refine le_iInf fun y => (infConvFin_le_of_sum_eq _ ![y, x - y]
      (by simp [Fin.sum_univ_two])).trans (le_of_eq ?_)
    simp [Fin.sum_univ_two]

/-! ### Quadratic makers: the normalization example and Gaussian fusion -/

/-- The zero-fee quadratic maker `g(s) = m s + s^2 / (2 λ)` quoting `m` with liquidity
(precision) `λ` (Section 6, line 481; Section 1, lines 141-148). -/
def quadraticMaker (m lam s : ℝ) : ℝ :=
  m * s + s ^ 2 / (2 * lam)

/-- **Remark 7** (Gaussian fusion, lines 543-545): merging two quadratic makers quoting `m_1`,
`m_2` with liquidities (precisions) `λ_1, λ_2 > 0` gives, up to the constant
`-(m_1 - m_2)^2 / (2 (1/λ_1 + 1/λ_2))`, the quadratic maker quoting the precision-weighted mean
`(λ_1 m_1 + λ_2 m_2) / (λ_1 + λ_2)` with liquidity `λ_1 + λ_2`. -/
theorem quadraticMakers_infConv {m₁ m₂ l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (x : ℝ) :
    infConv (quadraticMaker m₁ l₁) (quadraticMaker m₂ l₂) x =
      ((quadraticMaker ((l₁ * m₁ + l₂ * m₂) / (l₁ + l₂)) (l₁ + l₂) x -
        (m₁ - m₂) ^ 2 / (2 * (1 / l₁ + 1 / l₂)) : ℝ) : EReal) := by
  have hl : 0 < l₁ + l₂ := add_pos h₁ h₂
  have h₁' := h₁.ne'
  have h₂' := h₂.ne'
  have hl' := hl.ne'
  have key : ∀ y, quadraticMaker m₁ l₁ y + quadraticMaker m₂ l₂ (x - y) =
      (quadraticMaker ((l₁ * m₁ + l₂ * m₂) / (l₁ + l₂)) (l₁ + l₂) x -
        (m₁ - m₂) ^ 2 / (2 * (1 / l₁ + 1 / l₂))) +
      (l₁ + l₂) / (2 * l₁ * l₂) * (y - l₁ * ((l₁ * m₁ + l₂ * m₂ + x) / (l₁ + l₂) - m₁)) ^ 2 := by
    intro y
    simp only [quadraticMaker]
    field_simp
    ring
  apply le_antisymm
  · refine iInf_le_of_le (l₁ * ((l₁ * m₁ + l₂ * m₂ + x) / (l₁ + l₂) - m₁)) (le_of_eq ?_)
    rw [key]
    congr 1
    ring
  · refine le_iInf fun y => EReal.coe_le_coe_iff.2 ?_
    rw [key y]
    have : 0 ≤ (l₁ + l₂) / (2 * l₁ * l₂) *
        (y - l₁ * ((l₁ * m₁ + l₂ * m₂ + x) / (l₁ + l₂) - m₁)) ^ 2 := by positivity
    linarith

/-- **The normalization example** (lines 478-484): for two zero-fee quadratic makers
`g_i(s) = m_i s + s^2 / (2 λ_i)` with `λ_i > 0`,
`(g_1 □ g_2)(0) = -(m_1 - m_2)^2 / (2 (1/λ_1 + 1/λ_2))`. -/
theorem quadraticMakers_infConv_zero {m₁ m₂ l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    infConv (quadraticMaker m₁ l₁) (quadraticMaker m₂ l₂) 0 =
      ((-(m₁ - m₂) ^ 2 / (2 * (1 / l₁ + 1 / l₂)) : ℝ) : EReal) := by
  rw [quadraticMakers_infConv h₁ h₂]
  congr 1
  simp only [quadraticMaker]
  ring

/-- **The normalization example** (lines 483-486): the merge of two quadratic makers is strictly
negative at zero net demand exactly when their quotes differ, because a profitable internal
cross-trade remains. -/
theorem quadraticMakers_infConv_zero_lt_zero_iff {m₁ m₂ l₁ l₂ : ℝ} (h₁ : 0 < l₁)
    (h₂ : 0 < l₂) : infConv (quadraticMaker m₁ l₁) (quadraticMaker m₂ l₂) 0 < 0 ↔ m₁ ≠ m₂ := by
  rw [quadraticMakers_infConv_zero h₁ h₂, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  have hD : 0 < 2 * (1 / l₁ + 1 / l₂) := by positivity
  constructor
  · rintro h rfl
    simp at h
  · intro h
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.2 h))) hD

/-- Non-vacuity of the normalization example: quotes `0` and `2` with unit liquidities merge to
`-1` at zero net demand. -/
example : infConv (quadraticMaker 0 1) (quadraticMaker 2 1) 0 = ((-1 : ℝ) : EReal) ∧
    infConv (quadraticMaker 0 1) (quadraticMaker 2 1) 0 < 0 := by
  refine ⟨?_, (quadraticMakers_infConv_zero_lt_zero_iff one_pos one_pos).2 (by norm_num)⟩
  rw [quadraticMakers_infConv_zero one_pos one_pos]
  norm_num

/-- `∑ i, (a u_i + b v_i) = a ∑ i, u_i + b ∑ i, v_i`. -/
private theorem sum_linear_two {n : ℕ} (a b : ℝ) (u v : Fin n → ℝ) :
    ∑ i, (a * u i + b * v i) = a * ∑ i, u i + b * ∑ i, v i := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- `∑ i, (a u_i + b v_i + c w_i) = a ∑ i, u_i + b ∑ i, v_i + c ∑ i, w_i`. -/
private theorem sum_linear_three {n : ℕ} (a b c : ℝ) (u v w : Fin n → ℝ) :
    ∑ i, (a * u i + b * v i + c * w i) = a * ∑ i, u i + b * ∑ i, v i + c * ∑ i, w i := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]

/-- **Precision-weighted estimation is a market of data points** (Section 1, lines 141-148, the
`n`-maker form of Remark 7's Gaussian fusion): merging `n ≥ 1` zero-fee quadratic makers quoting
`m_i` with capital (precision) `λ_i > 0` gives, up to the constant
`-(1/2) ∑ i, λ_i (m_i - m̄)^2`, the quadratic maker quoting the precision-weighted mean
`m̄ = ∑ i, λ_i m_i / ∑ i, λ_i` with liquidity the total precision `∑ i, λ_i`. -/
theorem quadraticMakers_infConvFin {n : ℕ} [NeZero n] {m l : Fin n → ℝ} (hl : ∀ i, 0 < l i)
    (x : ℝ) :
    infConvFin (fun i => quadraticMaker (m i) (l i)) x =
      ((quadraticMaker ((∑ i, l i * m i) / ∑ i, l i) (∑ i, l i) x -
        (∑ i, l i * (m i - (∑ j, l j * m j) / ∑ j, l j) ^ 2) / 2 : ℝ) : EReal) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ∑ i, l i := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ i, l i * m i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i, l i * m i ^ 2 := ⟨_, rfl⟩
  have hΛpos : 0 < Λ := hΛ ▸ Finset.sum_pos (fun i _ => hl i) Finset.univ_nonempty
  have hΛ' := hΛpos.ne'
  rw [← hΛ, ← hM]
  obtain ⟨P, hP⟩ : ∃ P, P = (M + x) / Λ := ⟨_, rfl⟩
  have hvar : ∀ a : ℝ, ∑ i, l i * (m i - a) ^ 2 = Q - 2 * a * M + a ^ 2 * Λ := by
    intro a
    rw [Finset.sum_congr rfl fun i _ => (show l i * (m i - a) ^ 2 =
      1 * (l i * m i ^ 2) + (-2 * a) * (l i * m i) + a ^ 2 * l i by ring), sum_linear_three,
      ← hQ, ← hM, ← hΛ]
    ring
  have hsplit : ∑ i, l i * (P - m i) = x := by
    rw [Finset.sum_congr rfl fun i _ => (show l i * (P - m i) = P * l i + (-1) * (l i * m i) by
      ring), sum_linear_two, ← hΛ, ← hM, hP]
    field_simp
    ring
  have hval : ∑ i, quadraticMaker (m i) (l i) (l i * (P - m i)) = (P ^ 2 * Λ - Q) / 2 := by
    rw [Finset.sum_congr rfl fun i _ => (show quadraticMaker (m i) (l i) (l i * (P - m i)) =
      P ^ 2 / 2 * l i + (-1 / 2) * (l i * m i ^ 2) by
        have := (hl i).ne'
        simp only [quadraticMaker]
        field_simp
        ring), sum_linear_two, ← hΛ, ← hQ]
    ring
  have hlow : ∀ s : Fin n → ℝ, ∑ i, s i = x →
      (P ^ 2 * Λ - Q) / 2 ≤ ∑ i, quadraticMaker (m i) (l i) (s i) := by
    intro s hs
    have h1 : ∀ i, P * s i - l i * (P - m i) ^ 2 / 2 ≤ quadraticMaker (m i) (l i) (s i) := by
      intro i
      have hli := hl i
      have key : quadraticMaker (m i) (l i) (s i) - (P * s i - l i * (P - m i) ^ 2 / 2) =
          (s i - l i * (P - m i)) ^ 2 / (2 * l i) := by
        simp only [quadraticMaker]
        field_simp
        ring
      have : 0 ≤ (s i - l i * (P - m i)) ^ 2 / (2 * l i) :=
        div_nonneg (sq_nonneg _) (by linarith)
      linarith
    have e : ∑ i, (P * s i - l i * (P - m i) ^ 2 / 2) =
        P * x - (Q - 2 * P * M + P ^ 2 * Λ) / 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, ← Finset.sum_div,
        show ∑ i, l i * (P - m i) ^ 2 = ∑ i, l i * (m i - P) ^ 2 from
          Finset.sum_congr rfl fun i _ => by ring, hvar P]
    have e' : (P ^ 2 * Λ - Q) / 2 = P * x - (Q - 2 * P * M + P ^ 2 * Λ) / 2 := by
      rw [hP]
      field_simp
      ring
    rw [e', ← e]
    exact Finset.sum_le_sum fun i _ => h1 i
  have hvalue : (P ^ 2 * Λ - Q) / 2 =
      quadraticMaker (M / Λ) Λ x - (Q - 2 * (M / Λ) * M + (M / Λ) ^ 2 * Λ) / 2 := by
    rw [hP]
    simp only [quadraticMaker]
    field_simp
    ring
  rw [hvar (M / Λ), ← hvalue]
  apply le_antisymm
  · rw [← hval]
    exact infConvFin_le_of_sum_eq _ (fun i => l i * (P - m i)) hsplit
  · exact le_infConvFin_of_forall fun s hs => EReal.coe_le_coe_iff.2 (hlow s hs)

/-- Non-vacuity of `quadraticMakers_infConvFin`: three unit-precision makers quoting `0`, `1`,
`2` merge to the maker quoting their mean `1` with liquidity `3`, up to the constant `-1`. -/
example (x : ℝ) : infConvFin (fun i : Fin 3 => quadraticMaker (![0, 1, 2] i) 1) x =
    ((quadraticMaker 1 3 x - 1 : ℝ) : EReal) := by
  rw [quadraticMakers_infConvFin (fun _ => one_pos) x]
  congr 1
  simp [Fin.sum_univ_three]
  norm_num

/-! ### Remark 7: zero fees -/

/-- **Remark 7** (lines 537-538): with zero fee the fee-bearing cost is the plain incremental
cost, `C̃_q = g_q`, so the convolution is the fee-free merge. -/
theorem remark7_feeCost_zero (C : ℝ → ℝ) (q : ℝ) : feeCost C q 0 = charge C q := by
  funext s
  simp [feeCost]

/-- **Remark 7** (conjugate regularisers add, line 538): with `f_i ≡ 0`, the conjugate of the
fee-free merge `g_1 □ ⋯ □ g_n` of the incremental costs `g_i = C_i(q_i + ·) - C_i(q_i)` is the
sum of their conjugates. This is Lemma 6 (i) at `f = 0`. -/
theorem remark7_conj_infConvFin_charge {n : ℕ} (C : Fin n → ℝ → ℝ) (q : Fin n → ℝ) (p : ℝ) :
    conjEReal (infConvFin fun i => feeCost (C i) (q i) 0) p = ∑ i, conj (charge (C i) (q i)) p := by
  simp only [remark7_feeCost_zero]
  exact conjEReal_infConvFin _ p

/-- The perspective family `C_b(q) = b C₁(q / b)` of a base cost `C₁` at liquidity `b > 0`
(Remark 7, line 539). -/
def perspectiveCost (C₁ : ℝ → ℝ) (b q : ℝ) : ℝ :=
  b * C₁ (q / b)

/-- **Remark 7** (liquidity adds, lines 539-540): for a convex base cost `C₁` and liquidities
`b₁, b₂ > 0`, `C_{b₁} □ C_{b₂} = C_{b₁ + b₂}`. The proof is Jensen's inequality with weights
`b_i / (b₁ + b₂)`, with equality at the split `y = b₁ x / (b₁ + b₂)`. -/
theorem perspectiveCost_infConv {C₁ : ℝ → ℝ} (hC : ConvexOn ℝ univ C₁) {b₁ b₂ : ℝ}
    (h₁ : 0 < b₁) (h₂ : 0 < b₂) (x : ℝ) :
    infConv (perspectiveCost C₁ b₁) (perspectiveCost C₁ b₂) x =
      (perspectiveCost C₁ (b₁ + b₂) x : EReal) := by
  have hb : 0 < b₁ + b₂ := add_pos h₁ h₂
  have hb' := hb.ne'
  have h₁' := h₁.ne'
  have h₂' := h₂.ne'
  apply le_antisymm
  · refine iInf_le_of_le (b₁ * x / (b₁ + b₂)) (le_of_eq ?_)
    congr 1
    simp only [perspectiveCost]
    have e₁ : b₁ * x / (b₁ + b₂) / b₁ = x / (b₁ + b₂) := by
      field_simp
    have e₂ : (x - b₁ * x / (b₁ + b₂)) / b₂ = x / (b₁ + b₂) := by
      field_simp
      ring
    rw [e₁, e₂]
    ring
  · refine le_iInf fun y => EReal.coe_le_coe_iff.2 ?_
    simp only [perspectiveCost]
    have hw := hC.2 (mem_univ (y / b₁)) (mem_univ ((x - y) / b₂)) (div_pos h₁ hb).le
      (div_pos h₂ hb).le (by field_simp)
    simp only [smul_eq_mul] at hw
    have e : b₁ / (b₁ + b₂) * (y / b₁) + b₂ / (b₁ + b₂) * ((x - y) / b₂) = x / (b₁ + b₂) := by
      field_simp
      ring
    rw [e] at hw
    calc (b₁ + b₂) * C₁ (x / (b₁ + b₂))
        ≤ (b₁ + b₂) * (b₁ / (b₁ + b₂) * C₁ (y / b₁) + b₂ / (b₁ + b₂) * C₁ ((x - y) / b₂)) :=
          mul_le_mul_of_nonneg_left hw hb.le
      _ = b₁ * C₁ (y / b₁) + b₂ * C₁ ((x - y) / b₂) := by
          field_simp

/-- Non-vacuity of `perspectiveCost_infConv`: two copies of `q ↦ q^2` merge to `q ↦ q^2 / 2`. -/
example (x : ℝ) : infConv (perspectiveCost (fun y : ℝ => y ^ 2) 1)
    (perspectiveCost (fun y : ℝ => y ^ 2) 1) x = ((x ^ 2 / 2 : ℝ) : EReal) := by
  rw [perspectiveCost_infConv (Even.strictConvexOn_pow even_two two_ne_zero).convexOn one_pos
    one_pos]
  congr 1
  simp only [perspectiveCost]
  ring

/-- **Formalization note** (Remark 7, liquidity adds): the convexity of the base cost is needed.
For the concave base `C₁(q) = -q^2`, `C_1 □ C_1` is `-∞` at `0`, while `C_2(0) = 0`. -/
theorem perspectiveCost_infConv_not_convex :
    infConv (perspectiveCost (fun y : ℝ => -y ^ 2) 1)
        (perspectiveCost (fun y : ℝ => -y ^ 2) 1) 0 = ⊥ ∧
      perspectiveCost (fun y : ℝ => -y ^ 2) (1 + 1) 0 = 0 := by
  refine ⟨(EReal.eq_bot_iff_forall_lt _).2 fun b => iInf_lt_iff.2 ⟨|b| + 1, ?_⟩, by
    simp [perspectiveCost]⟩
  rw [EReal.coe_lt_coe_iff]
  simp only [perspectiveCost, div_one, one_mul, zero_sub, even_two, Even.neg_pow]
  nlinarith [abs_nonneg b, neg_abs_le b]

/-! ### The supply of a maker (Lemma 6) -/

/-- Maker `i`'s supply `s_i(p)` at the price `p` (Lemma 6, lines 496-501), for a maker with cost
`C`, inventory `q` and fee `f`, marginal price `m = C'(q)`, ask `m + f` and bid `m - f`:
`(C')⁻¹(p - f) - q` for `p ≥ ask`, `0` strictly inside the band, and `(C')⁻¹(p + f) - q` for
`p ≤ bid`. Here `(C')⁻¹` is `Function.invFun (deriv C)`, the unique preimage under `C'` at every
price in the range of `C'` when `C` is strictly convex and differentiable. -/
def makerSupply (C : ℝ → ℝ) (q f p : ℝ) : ℝ :=
  if deriv C q + f ≤ p then Function.invFun (deriv C) (p - f) - q
  else if p ≤ deriv C q - f then Function.invFun (deriv C) (p + f) - q
  else 0

/-- The prices at which the supply `makerSupply C q f` is defined (Section 6, "`C_i'` onto the
price range of interest so that `(C_i')⁻¹` is defined there"): `p - f` must be a marginal price
of `C` when `p ≥ ask`, and `p + f` when `p ≤ bid`. -/
def supplyDomain (C : ℝ → ℝ) (q f : ℝ) : Set ℝ :=
  {p | (deriv C q + f ≤ p → p - f ∈ range (deriv C)) ∧
    (p ≤ deriv C q - f → p + f ∈ range (deriv C))}

section Supply

variable {C : ℝ → ℝ} {q f p : ℝ}

/-- A strictly convex differentiable cost has a strictly increasing marginal price `C'`. -/
theorem strictMono_deriv_of_strictConvexOn (hC : StrictConvexOn ℝ univ C)
    (hd : Differentiable ℝ C) : StrictMono (deriv C) :=
  strictMonoOn_univ.1 (hC.strictMonoOn_deriv fun x _ => hd x)

/-- `(C')⁻¹` is a right inverse of `C'` on the range of `C'`. -/
theorem deriv_invFun_deriv {y : ℝ} (hy : y ∈ range (deriv C)) :
    deriv C (Function.invFun (deriv C) y) = y :=
  Function.invFun_eq hy

/-- `(C')⁻¹` is a left inverse of a strictly increasing `C'`. -/
theorem invFun_deriv_apply (hsm : StrictMono (deriv C)) (x : ℝ) :
    Function.invFun (deriv C) (deriv C x) = x :=
  Function.leftInverse_invFun hsm.injective x

/-- If `C'` is onto, the supply is defined at every price. -/
theorem supplyDomain_eq_univ_of_surjective (h : Function.Surjective (deriv C)) :
    supplyDomain C q f = univ :=
  eq_univ_of_forall fun _ => ⟨fun _ => h _, fun _ => h _⟩

/-- At or above the ask the supply is `(C')⁻¹(p - f) - q`. -/
theorem makerSupply_of_ask_le (h : deriv C q + f ≤ p) :
    makerSupply C q f p = Function.invFun (deriv C) (p - f) - q := by
  simp only [makerSupply, h, ↓reduceIte]

/-- At or below the bid the supply is `(C')⁻¹(p + f) - q`. -/
theorem makerSupply_of_le_bid (hf : 0 ≤ f) (h : p ≤ deriv C q - f) :
    makerSupply C q f p = Function.invFun (deriv C) (p + f) - q := by
  rw [makerSupply]
  split_ifs with h1
  · have hf0 : f = 0 := by linarith
    rw [hf0, sub_zero, add_zero]
  · rfl

/-- Strictly inside the band `(bid, ask)` the maker trades nothing. -/
theorem makerSupply_of_mem_band (h : deriv C q - f < p ∧ p < deriv C q + f) :
    makerSupply C q f p = 0 := by
  simp only [makerSupply, not_le.2 h.2, not_le.2 h.1, ↓reduceIte]

/-- The fee is a horizontal shift of the supply curve (lines 525-526): at or above the ask, the
supply with fee `f` at the price `p` is the fee-free supply at `p - f`. -/
theorem makerSupply_eq_shift_of_ask_le (h : deriv C q + f ≤ p) :
    makerSupply C q f p = makerSupply C q 0 (p - f) := by
  rw [makerSupply_of_ask_le h, makerSupply_of_ask_le (by linarith), sub_zero]

/-- The fee is a horizontal shift of the supply curve (lines 525-526): at or below the bid, the
supply with fee `f ≥ 0` at the price `p` is the fee-free supply at `p + f`. -/
theorem makerSupply_eq_shift_of_le_bid (hf : 0 ≤ f) (h : p ≤ deriv C q - f) :
    makerSupply C q f p = makerSupply C q 0 (p + f) := by
  rw [makerSupply_of_le_bid hf h, makerSupply_of_le_bid le_rfl (by linarith), add_zero]

/-- **Lemma 6** (proof of (ii), line 512): the supply `s(p)` minimizes `s ↦ C̃_q(s) - p s`, the
maker's fee-bearing cost net of the revenue `p s` at the price `p`. -/
theorem makerSupply_isMin (hC : StrictConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) (hp : p ∈ supplyDomain C q f) (t : ℝ) :
    feeCost C q f (makerSupply C q f p) - p * makerSupply C q f p ≤ feeCost C q f t - p * t := by
  have hsm := strictMono_deriv_of_strictConvexOn hC hd
  have grad : ∀ x y, deriv C x * (y - x) ≤ C y - C x := fun x y => by
    have h := deriv_mul_le_charge hC.convexOn (hd x) (y - x)
    rwa [charge, add_sub_cancel] at h
  have hft : f * t ≤ f * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) hf
  have hft' : f * -t ≤ f * |t| := mul_le_mul_of_nonneg_left (neg_le_abs t) hf
  by_cases h1 : deriv C q + f ≤ p
  · have hy := deriv_invFun_deriv (hp.1 h1)
    have hqx : q ≤ Function.invFun (deriv C) (p - f) := hsm.le_iff_le.1 (by rw [hy]; linarith)
    have g := grad (Function.invFun (deriv C) (p - f)) (q + t)
    rw [hy] at g
    rw [makerSupply_of_ask_le h1]
    simp only [feeCost, charge, add_sub_cancel, abs_of_nonneg (sub_nonneg.2 hqx)]
    linarith
  · by_cases h2 : p ≤ deriv C q - f
    · have hy := deriv_invFun_deriv (hp.2 h2)
      have hxq : Function.invFun (deriv C) (p + f) ≤ q :=
        hsm.le_iff_le.1 (by rw [hy]; linarith)
      have g := grad (Function.invFun (deriv C) (p + f)) (q + t)
      rw [hy] at g
      rw [makerSupply_of_le_bid hf h2]
      simp only [feeCost, charge, add_sub_cancel, abs_of_nonpos (sub_nonpos.2 hxq)]
      linarith
    · have hpm : |p - deriv C q| ≤ f := abs_le.2 ⟨by linarith [not_le.1 h2], by
        linarith [not_le.1 h1]⟩
      have h3 : (p - deriv C q) * t ≤ f * |t| := by
        calc (p - deriv C q) * t ≤ |(p - deriv C q) * t| := le_abs_self _
          _ = |p - deriv C q| * |t| := abs_mul _ _
          _ ≤ f * |t| := mul_le_mul_of_nonneg_right hpm (abs_nonneg t)
      have g := grad q (q + t)
      rw [makerSupply_of_mem_band ⟨not_le.1 h2, not_le.1 h1⟩]
      simp only [feeCost, charge, add_zero, sub_self, abs_zero, mul_zero]
      linarith

/-- Monotone comparative statics: minimizers of `s ↦ g s - p s` are non-decreasing in `p`. -/
private theorem le_of_isMin_sub_mul {g : ℝ → ℝ} {p₁ p₂ s₁ s₂ : ℝ} (hp : p₁ < p₂)
    (h₁ : ∀ t, g s₁ - p₁ * s₁ ≤ g t - p₁ * t) (h₂ : ∀ t, g s₂ - p₂ * s₂ ≤ g t - p₂ * t) :
    s₁ ≤ s₂ := by
  by_contra hlt
  have a := h₁ s₂
  have b := h₂ s₁
  nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 (not_le.1 hlt))]

/-- **Lemma 6** (line 501): each maker's supply is non-decreasing in the price, on the prices at
which it is defined. -/
theorem makerSupply_monotoneOn (hC : StrictConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) : MonotoneOn (makerSupply C q f) (supplyDomain C q f) := by
  intro p₁ h₁ p₂ h₂ hle
  rcases hle.lt_or_eq with hlt | rfl
  · exact le_of_isMin_sub_mul hlt (makerSupply_isMin hC hd hf h₁) (makerSupply_isMin hC hd hf h₂)
  · exact le_rfl

/-- First-order conditions for a fill `s` that minimizes `t ↦ C̃_q(t) - p t` (proof of
Lemma 6 (ii), lines 512-516): `C'(q + s) + f sign(s) = p` when `s ≠ 0`, and `|p - C'(q)| ≤ f`
when `s = 0`. -/
theorem feeCost_isMin_conditions (hC : ConvexOn ℝ univ C) (hd : Differentiable ℝ C)
    (hf : 0 ≤ f) {s : ℝ} (hmin : ∀ t, feeCost C q f s - p * s ≤ feeCost C q f t - p * t) :
    (s ≠ 0 → deriv C (q + s) + f * Real.sign s = p) ∧ (s = 0 → |p - deriv C q| ≤ f) := by
  have hCs : HasDerivAt (fun t => C (q + t)) (deriv C (q + s)) s :=
    HasDerivAt.comp_const_add q s (hd (q + s)).hasDerivAt
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rcases hs.lt_or_gt with hneg | hpos
    · have hφ : HasDerivAt (fun t => C (q + t) - C q - f * t - p * t)
          (deriv C (q + s) - f * 1 - p * 1) s :=
        ((hCs.sub_const (C q)).sub ((hasDerivAt_id' s).const_mul f)).sub
          ((hasDerivAt_id' s).const_mul p)
      have hloc : IsLocalMin (fun t => C (q + t) - C q - f * t - p * t) s := by
        filter_upwards [Iio_mem_nhds hneg] with t ht
        have h := hmin t
        simp only [feeCost, charge, abs_of_neg hneg, abs_of_neg (show t < 0 from ht)] at h
        change C (q + s) - C q - f * s - p * s ≤ C (q + t) - C q - f * t - p * t
        linarith
      have h0 := hloc.hasDerivAt_eq_zero hφ
      rw [Real.sign_of_neg hneg]
      linarith
    · have hφ : HasDerivAt (fun t => C (q + t) - C q + f * t - p * t)
          (deriv C (q + s) + f * 1 - p * 1) s :=
        ((hCs.sub_const (C q)).add ((hasDerivAt_id' s).const_mul f)).sub
          ((hasDerivAt_id' s).const_mul p)
      have hloc : IsLocalMin (fun t => C (q + t) - C q + f * t - p * t) s := by
        filter_upwards [Ioi_mem_nhds hpos] with t ht
        have h := hmin t
        simp only [feeCost, charge, abs_of_pos hpos, abs_of_pos (show 0 < t from ht)] at h
        change C (q + s) - C q + f * s - p * s ≤ C (q + t) - C q + f * t - p * t
        linarith
      have h0 := hloc.hasDerivAt_eq_zero hφ
      rw [Real.sign_of_pos hpos]
      linarith
  · subst hs
    have hz : feeCost C q f 0 = 0 := by simp [feeCost, charge]
    have h0 : conj (feeCost C q f) p = 0 := by
      refine le_antisymm (iSup_le fun t => EReal.coe_nonpos.2 ?_) (conj_feeCost_nonneg C q f p)
      have h := hmin t
      rw [hz] at h
      linarith
    exact (conj_feeCost_eq_zero_iff hC (hd q) hf).1 h0

end Supply

/-! ### Lemma 6: combination -/

section Lemma6

variable {n : ℕ} {C : Fin n → ℝ → ℝ} {q f : Fin n → ℝ} {Δ p : ℝ}

/-- Summing per-maker minimizers of `s ↦ g_i s - p s` over a split of the same total gives a
split of least total cost (proof of Lemma 6 (ii)). -/
private theorem sum_le_sum_of_isMin {g : Fin n → ℝ → ℝ} {s t : Fin n → ℝ}
    (hmin : ∀ i y, g i (s i) - p * s i ≤ g i y - p * y) (hst : ∑ i, s i = ∑ i, t i) :
    ∑ i, g i (s i) ≤ ∑ i, g i (t i) := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hmin i (t i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hst] at h
  linarith

/-- **Lemma 6 (ii)** (lines 506-507): let `p*` be a clearing price for the demand `Δ`,
`∑ i, s_i(p*) = Δ`, at which every maker's supply is defined. Then the split `s_i = s_i(p*)`
attains the merged cost: `C̃(Δ) = ∑ i, C̃_i(s_i(p*))`. -/
theorem lemma6_split_attains (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i)
    (hp : ∀ i, p ∈ supplyDomain (C i) (q i) (f i))
    (hΔ : ∑ i, makerSupply (C i) (q i) (f i) p = Δ) :
    infConvFin (fun i => feeCost (C i) (q i) (f i)) Δ =
      ((∑ i, feeCost (C i) (q i) (f i) (makerSupply (C i) (q i) (f i) p) : ℝ) : EReal) := by
  apply le_antisymm
  · exact infConvFin_le_of_sum_eq _ (fun i => makerSupply (C i) (q i) (f i) p) hΔ
  · refine le_infConvFin_of_forall fun s hs => EReal.coe_le_coe_iff.2 ?_
    exact sum_le_sum_of_isMin (fun i y => makerSupply_isMin (hC i) (hd i) (hf i) (hp i) y)
      (hΔ.trans hs.symm)

/-- **Lemma 6 (ii)** (proof, lines 512-516): in a split `s` of `Δ` that attains the merged cost,
every coordinate minimizes `t ↦ C̃_i(t) - p* t`. -/
theorem lemma6_optimal_split_isMin (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i)
    (hp : ∀ i, p ∈ supplyDomain (C i) (q i) (f i))
    (hΔ : ∑ i, makerSupply (C i) (q i) (f i) p = Δ) {s : Fin n → ℝ} (hs : ∑ i, s i = Δ)
    (hopt : ((∑ i, feeCost (C i) (q i) (f i) (s i) : ℝ) : EReal) =
      infConvFin (fun i => feeCost (C i) (q i) (f i)) Δ) (i : Fin n) (y : ℝ) :
    feeCost (C i) (q i) (f i) (s i) - p * s i ≤ feeCost (C i) (q i) (f i) y - p * y := by
  have hmin : ∀ j y, feeCost (C j) (q j) (f j) (makerSupply (C j) (q j) (f j) p) -
      p * makerSupply (C j) (q j) (f j) p ≤ feeCost (C j) (q j) (f j) y - p * y :=
    fun j y => makerSupply_isMin (hC j) (hd j) (hf j) (hp j) y
  have heq : ∑ j, feeCost (C j) (q j) (f j) (s j) =
      ∑ j, feeCost (C j) (q j) (f j) (makerSupply (C j) (q j) (f j) p) :=
    EReal.coe_injective (hopt.trans (lemma6_split_attains hC hd hf hp hΔ))
  have hsum : ∑ j, ((feeCost (C j) (q j) (f j) (s j) - p * s j) -
      (feeCost (C j) (q j) (f j) (makerSupply (C j) (q j) (f j) p) -
        p * makerSupply (C j) (q j) (f j) p)) = 0 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, heq, hs, hΔ, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hmin j (s j))).1
    hsum i (Finset.mem_univ i)
  linarith [hmin i y]

/-- **Lemma 6 (ii)** (lines 507-509): any split `s` of `Δ` that attains the merged cost satisfies
`C_i'(q_i + s_i) + f_i sign(s_i) = p*` when `s_i ≠ 0`, and `|p* - m_i| ≤ f_i` when `s_i = 0`. -/
theorem lemma6_optimal_split (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i)
    (hp : ∀ i, p ∈ supplyDomain (C i) (q i) (f i))
    (hΔ : ∑ i, makerSupply (C i) (q i) (f i) p = Δ) {s : Fin n → ℝ} (hs : ∑ i, s i = Δ)
    (hopt : ((∑ i, feeCost (C i) (q i) (f i) (s i) : ℝ) : EReal) =
      infConvFin (fun i => feeCost (C i) (q i) (f i)) Δ) (i : Fin n) :
    (s i ≠ 0 → deriv (C i) (q i + s i) + f i * Real.sign (s i) = p) ∧
      (s i = 0 → |p - deriv (C i) (q i)| ≤ f i) :=
  feeCost_isMin_conditions (hC i).convexOn (hd i) (hf i)
    (lemma6_optimal_split_isMin hC hd hf hp hΔ hs hopt i)

/-- **Lemma 6 (iii)** (sparsity, lines 509-510): every maker whose quote band strictly contains
the clearing price `p*` trades exactly zero, both in the split `s_i(p*)` and in every split of
`Δ` that attains the merged cost. -/
theorem lemma6_sparse (hC : ∀ i, StrictConvexOn ℝ univ (C i))
    (hd : ∀ i, Differentiable ℝ (C i)) (hf : ∀ i, 0 ≤ f i)
    (hp : ∀ i, p ∈ supplyDomain (C i) (q i) (f i))
    (hΔ : ∑ i, makerSupply (C i) (q i) (f i) p = Δ) (i : Fin n)
    (hband : deriv (C i) (q i) - f i < p ∧ p < deriv (C i) (q i) + f i) :
    makerSupply (C i) (q i) (f i) p = 0 ∧
      ∀ s : Fin n → ℝ, ∑ j, s j = Δ →
        ((∑ j, feeCost (C j) (q j) (f j) (s j) : ℝ) : EReal) =
          infConvFin (fun j => feeCost (C j) (q j) (f j)) Δ → s i = 0 := by
  refine ⟨makerSupply_of_mem_band hband, fun s hs hopt => ?_⟩
  by_contra hsi
  have hmin := lemma6_optimal_split_isMin hC hd hf hp hΔ hs hopt i 0
  have habs : |p - deriv (C i) (q i)| < f i :=
    abs_sub_lt_iff.2 ⟨by linarith [hband.2], by linarith [hband.1]⟩
  have hneg := feeCost_profit_neg_of_abs_lt (hC i).convexOn (hd i (q i)) habs hsi
  have hz : feeCost (C i) (q i) (f i) 0 = 0 := by simp [feeCost, charge]
  rw [hz] at hmin
  linarith

end Lemma6

/-- The cost `C(x) = x^2` has marginal price `2 x` (used in the examples). -/
theorem deriv_sq_cost : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
  funext x
  rw [deriv_pow_field]
  norm_num

/-- The supply of a maker with cost `x^2` is defined at every price (used in the examples). -/
theorem supplyDomain_sq_cost (q f : ℝ) : supplyDomain (fun x : ℝ => x ^ 2) q f = univ :=
  supplyDomain_eq_univ_of_surjective fun y => ⟨y / 2, by simp only [deriv_sq_cost]; ring⟩

/-- Non-vacuity of Lemma 6 (ii) and (iii): two makers with cost `x^2`, inventory `0` and fee `1`
have the band `(-1, 1)`. The price `1/2` clears the demand `0`, whose merged cost is `0`, and
every split of `0` that attains it is zero. -/
example : infConvFin (fun _ : Fin 2 => feeCost (fun x : ℝ => x ^ 2) 0 1) 0 = 0 ∧
    ∀ s : Fin 2 → ℝ, ∑ j, s j = 0 →
      ((∑ j, feeCost (fun x : ℝ => x ^ 2) 0 1 (s j) : ℝ) : EReal) =
        infConvFin (fun _ : Fin 2 => feeCost (fun x : ℝ => x ^ 2) 0 1) 0 → s 0 = 0 := by
  have hband : deriv (fun x : ℝ => x ^ 2) 0 - 1 < 1 / 2 ∧
      (1 / 2 : ℝ) < deriv (fun x : ℝ => x ^ 2) 0 + 1 := by
    simp only [deriv_sq_cost]
    norm_num
  have hs0 : makerSupply (fun x : ℝ => x ^ 2) 0 1 (1 / 2) = 0 := makerSupply_of_mem_band hband
  have hC : ∀ _ : Fin 2, StrictConvexOn ℝ univ (fun x : ℝ => x ^ 2) :=
    fun _ => Even.strictConvexOn_pow even_two two_ne_zero
  have hd : ∀ _ : Fin 2, Differentiable ℝ (fun x : ℝ => x ^ 2) := fun _ => differentiable_pow 2
  have hp : ∀ _ : Fin 2, (1 / 2 : ℝ) ∈ supplyDomain (fun x : ℝ => x ^ 2) 0 1 := fun _ => by
    rw [supplyDomain_sq_cost]
    exact mem_univ _
  have hΔ : ∑ _i : Fin 2, makerSupply (fun x : ℝ => x ^ 2) 0 1 (1 / 2) = 0 := by
    rw [hs0]
    simp
  refine ⟨?_, fun s hs hopt => (lemma6_sparse (C := fun _ => fun x : ℝ => x ^ 2)
    (q := fun _ => 0) (f := fun _ => 1) hC hd (fun _ => zero_le_one) hp hΔ 0 hband).2 s hs hopt⟩
  rw [lemma6_split_attains (C := fun _ => fun x : ℝ => x ^ 2) (q := fun _ => 0)
    (f := fun _ => 1) hC hd (fun _ => zero_le_one) hp hΔ, hs0]
  simp [feeCost, charge]

/-- Non-vacuity of `lemma6_optimal_split`: one maker with cost `x^2`, inventory `0` and fee `1`
(ask `1`) sells `s(3) = 1` at the clearing price `3`; that split attains the merged cost, and it
satisfies `C'(q + s) + f sign(s) = 2 + 1 = 3`. -/
example : makerSupply (fun x : ℝ => x ^ 2) 0 1 3 = 1 ∧
    deriv (fun x : ℝ => x ^ 2) (0 + makerSupply (fun x : ℝ => x ^ 2) 0 1 3) +
      1 * Real.sign (makerSupply (fun x : ℝ => x ^ 2) 0 1 3) = 3 := by
  have hsm : StrictMono (deriv fun x : ℝ => x ^ 2) := by
    rw [deriv_sq_cost]
    exact strictMono_id.const_mul two_pos
  have h1 : makerSupply (fun x : ℝ => x ^ 2) 0 1 3 = 1 := by
    have h3 : (3 : ℝ) - 1 = deriv (fun x : ℝ => x ^ 2) 1 := by
      simp only [deriv_sq_cost]
      norm_num
    rw [makerSupply_of_ask_le (by simp only [deriv_sq_cost]; norm_num), h3,
      invFun_deriv_apply hsm, sub_zero]
  have hC : ∀ _ : Fin 1, StrictConvexOn ℝ univ (fun x : ℝ => x ^ 2) :=
    fun _ => Even.strictConvexOn_pow even_two two_ne_zero
  have hd : ∀ _ : Fin 1, Differentiable ℝ (fun x : ℝ => x ^ 2) := fun _ => differentiable_pow 2
  have hp : ∀ _ : Fin 1, (3 : ℝ) ∈ supplyDomain (fun x : ℝ => x ^ 2) 0 1 := fun _ => by
    rw [supplyDomain_sq_cost]
    exact mem_univ _
  have hatt := lemma6_split_attains (C := fun _ : Fin 1 => fun x : ℝ => x ^ 2)
    (q := fun _ => 0) (f := fun _ => 1) hC hd (fun _ => zero_le_one) hp rfl
  exact ⟨h1, (lemma6_optimal_split (C := fun _ : Fin 1 => fun x : ℝ => x ^ 2) (q := fun _ => 0)
    (f := fun _ => 1) (s := fun _ => makerSupply (fun x : ℝ => x ^ 2) 0 1 3) hC hd
    (fun _ => zero_le_one) hp rfl rfl hatt.symm 0).1 (by rw [h1]; exact one_ne_zero)⟩

/-- Non-vacuity of the fee-shift lemmas: for `C(x) = x^2` at `q = 0` with fee `1` (band
`[-1, 1]`), the supply at `3` is the fee-free supply at `2`, and the supply at `-3` is the fee-free
supply at `-2`. -/
example : makerSupply (fun x : ℝ => x ^ 2) 0 1 3 = makerSupply (fun x : ℝ => x ^ 2) 0 0 2 ∧
    makerSupply (fun x : ℝ => x ^ 2) 0 1 (-3) = makerSupply (fun x : ℝ => x ^ 2) 0 0 (-2) := by
  constructor
  · rw [makerSupply_eq_shift_of_ask_le (by simp only [deriv_sq_cost]; norm_num)]
    norm_num
  · rw [makerSupply_eq_shift_of_le_bid zero_le_one (by simp only [deriv_sq_cost]; norm_num)]
    norm_num

end Papers.arxiv_2611_00502
