/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvradip Chakraborty, James Hulett,
   Dakshita Khurana, and Kabir Tomer, "Non-Trivial Zero-Knowledge Implies One-Way Functions",
   arXiv:2602.17651v1, 2026. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17651.Prelims
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Functions from Non-Trivial Public-Coin ZK (Section 4)

Formalizes Section 4 of Chakraborty, Hulett, Khurana, and Tomer (`arXiv:2602.17651v1`):
- `clm_zk_hyb_main`: Claim 2 — single-round hybrid rejection-probability bound
  combining `clm_zk_hyb_1` (Claim 3) and `clm_zk_hyb_2` (Claim 4)
- `zk_inductive_telescoping`: Equation (1) & telescoping `∑ i, P[¬R_{i-1} ∧ R_i] = P[D = 1]`
- `thm_zk_to_owf_wc`: Theorem 8 — constant-round public-coin `(ε_c, ε_s, ε_zk)`-ZK for
  `L ∉ ioP/poly` with `ε_c + ε_s + ε_zk <_n 1` implies `aiOWF`
- `cor_zk_to_owf`: Corollary 4 — constant-round public-coin ZK for all `NP` implies `OWF`
  (provided `NP ⊈ ioP/poly`).
-/

public section

namespace Papers.arxiv_2602_17651

open scoped BigOperators

/-! ### Claims 2, 3, 4 and Hybrid Telescoping (Section 4.3) -/

/-- Abstract accounting of the `k`-round hybrid argument in Section 4.3 (`Hyb_i^1`, `Hyb_i^2`). -/
structure ZKHybridAccount (k : ℕ) where
  /-- Completeness error `ε_c(n)`. -/
  εc : ℝ
  /-- Soundness error `ε_s(n)`. -/
  εs : ℝ
  /-- Zero-knowledge error `ε_zk(n)`. -/
  εzk : ℝ
  /-- Inverse-gap parameter `p > 0`. -/
  p : ℝ
  /-- Positivity of `p`. -/
  hp : 0 < p
  /-- Number of rounds `k ≥ 1`. -/
  hk : 1 ≤ k
  /-- `P_{Hyb_i^1}[Ver(x, τ) = 0 ∧ ¬R_i]` for `0 ≤ i ≤ k`. -/
  hyb1Rej : Fin (k + 1) → ℝ
  /-- `P_{Hyb_i^2}[Ver(x, τ') = 0 ∧ ¬R_i]` for `1 ≤ i ≤ k`. -/
  hyb2Rej : Fin k → ℝ
  /-- `P_{Hyb_i^2}[¬R_{i-1} ∧ R_i]` for `1 ≤ i ≤ k`. -/
  catchProb : Fin k → ℝ
  /-- Real transcript distinguisher acceptance `P_real[D(x, τ) = 1]`. -/
  realDist : ℝ
  /-- Simulated transcript distinguisher acceptance `P_sim[D(x, τ) = 1]`. -/
  simDist : ℝ
  /-- **Claim 3** (`clm:zk-hyb-1`):
  `P_{Hyb_{i-1}^1}[Ver(τ)=0 ∧ ¬R_{i-1}] ≤ P_{Hyb_i^2}[Ver(τ')=0 ∧ ¬R_i] + P[¬R_{i-1} ∧ R_i]`. -/
  hyb_1 : ∀ i : Fin k, hyb1Rej ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ≤ hyb2Rej i + catchProb i
  /-- **Claim 4** (`clm:zk-hyb-2`):
  `P_{Hyb_i^2}[Ver(τ')=0 ∧ ¬R_i] ≤ P_{Hyb_i^1}[Ver(τ)=0 ∧ ¬R_i] + 1 / (4 * k * p)`. -/
  hyb_2 : ∀ i : Fin k, hyb2Rej i ≤ hyb1Rej i.succ + 1 / (4 * (k : ℝ) * p)
  /-- Completeness at the final hybrid: `P_{Hyb_k^1}[Ver(τ) = 0 ∧ ¬R_k] ≤ ε_c`. -/
  hcomp : hyb1Rej ⟨k, Nat.lt_succ_self k⟩ ≤ εc
  /-- Telescoping of disjoint catch events (`R_{i-1} ⊆ R_i`):
  `∑ i, P_{Hyb_i^2}[¬R_{i-1} ∧ R_i] = P_real[D(x, τ) = 1]`. -/
  htelescope : ∑ i : Fin k, catchProb i = realDist
  /-- Zero-knowledge bound on `D`: `|realDist - simDist| ≤ ε_zk`. -/
  hzk : |realDist - simDist| ≤ εzk
  /-- Lemma 6 (`lem:zk-dist-sim-prob`): `P_sim[D(x, τ) = 1] ≤ 1 / (4 * p)`. -/
  hsim : simDist ≤ 1 / (4 * p)

/-- **Claim 2** (`clm:zk-hyb-main`): Single-step inequality from Claim 3 and Claim 4. -/
theorem clm_zk_hyb_main {k : ℕ} (H : ZKHybridAccount k) (i : Fin k) :
    H.hyb1Rej ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ≤
      H.hyb1Rej i.succ + 1 / (4 * (k : ℝ) * H.p) + H.catchProb i := by
  linarith [H.hyb_1 i, H.hyb_2 i]

/-- Telescoping across all `k` rounds (Equation 1 of Section 4.3):
`P[Alg(x) = 0] = hyb1Rej 0 ≤ ε_c + ε_zk + 1 / (2 * p)`. -/
theorem zk_inductive_telescoping {k : ℕ} (H : ZKHybridAccount k) :
    H.hyb1Rej ⟨0, Nat.zero_lt_succ k⟩ ≤ H.εc + H.εzk + 1 / (2 * H.p) := by
  have hstep : ∀ m : ℕ, ∀ hm : m ≤ k,
      H.hyb1Rej ⟨0, Nat.zero_lt_succ k⟩ ≤
        H.hyb1Rej ⟨m, Nat.lt_succ_of_le hm⟩ +
          (m : ℝ) / (4 * (k : ℝ) * H.p) +
          ∑ i : Fin k, if i.1 < m then H.catchProb i else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm_lt : m < k := hm
      let idx : Fin k := ⟨m, hm_lt⟩
      have hprev := ih (Nat.le_of_lt hm_lt)
      have hclm := clm_zk_hyb_main H idx
      have hsum_step :
          ∑ i : Fin k, (if i.1 < m + 1 then H.catchProb i else 0) =
            (∑ i : Fin k, (if i.1 < m then H.catchProb i else 0)) + H.catchProb idx := by
        have hsplit : ∀ i : Fin k,
            (if i.1 < m + 1 then H.catchProb i else 0) =
              (if i.1 < m then H.catchProb i else 0) +
                (if i = idx then H.catchProb i else 0) := by
          intro i
          by_cases h1 : i.1 < m
          · have hne : i ≠ idx := fun h ↦ by subst h; simp [idx] at h1
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), add_zero]
          · by_cases h2 : i = idx
            · subst h2
              simp [idx]
            · have hnot : ¬ i.1 < m + 1 := by
                intro hlt
                have : i.1 = m := by omega
                exact h2 (Fin.ext this)
              simp [h1, h2, hnot]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.hk; omega)
      have hp0 : H.p ≠ 0 := H.hp.ne'
      have hcast : ((m + 1 : ℕ) : ℝ) / (4 * (k : ℝ) * H.p) =
          (m : ℝ) / (4 * (k : ℝ) * H.p) + 1 / (4 * (k : ℝ) * H.p) := by
        push_cast; field_simp [hk0, hp0]
      have hidx_eq : (⟨idx.1, Nat.lt_succ_of_lt idx.isLt⟩ : Fin (k + 1)) =
          ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm_lt)⟩ := rfl
      have hsucc_eq : idx.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      rw [hidx_eq, hsucc_eq] at hclm
      linarith
  have hk_all := hstep k le_rfl
  have hsum_all : (∑ i : Fin k, if i.1 < k then H.catchProb i else 0) = H.realDist := by
    have hcongr : ∑ i : Fin k, (if i.1 < k then H.catchProb i else 0) =
        ∑ i : Fin k, H.catchProb i :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h i.isLt))
    exact hcongr.trans H.htelescope
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.hk; omega)
  have hp0 : H.p ≠ 0 := H.hp.ne'
  have hk_div : (k : ℝ) / (4 * (k : ℝ) * H.p) = 1 / (4 * H.p) := by
    field_simp [hk0, hp0]
  have hzk_le : H.realDist - H.simDist ≤ H.εzk := (abs_le.mp H.hzk).2
  have hfrac : 1 / (4 * H.p) + 1 / (4 * H.p) = 1 / (2 * H.p) := by
    field_simp [hp0]; ring
  linarith [H.hcomp, H.hsim]

/-! ### Theorem 8 (`thm:zk-to-owf-wc`) & Corollary 4 (`cor:zk-to-owf`) -/

/-- Hypothesis bundle for a language `L` having a constant-round public-coin
`(ε_c, ε_s, ε_zk)`-ZK argument with `ε_c + ε_s + ε_zk <_n 1`. -/
structure ZKToAiOWFHyp (W : CryptoWorld) (L : W.Lang) where
  /-- Completeness error. -/
  εc : ℕ → ℝ
  /-- Soundness error. -/
  εs : ℕ → ℝ
  /-- Zero-knowledge error. -/
  εzk : ℕ → ℝ
  /-- Non-triviality: `ε_c + ε_s + ε_zk <_n 1`. -/
  nontrivial : NoticeablyLt (fun n ↦ εc n + εs n + εzk n) (fun _ ↦ 1)
  /-- If `aiOWF` does not exist, `io-UE` yields `Est`/`P̃` and the hybrid decider gap placing
  `L ∈ ioBPP/poly`. -/
  ioue_decider : W.AiOWFExists ≠ true →
    ∀ p : ℕ → ℝ, PolyBounded p → (∀ n, 0 < p n) →
      (∃ n₀, ∀ n ≥ n₀, εc n + εs n + εzk n < 1 - 1 / p n) →
      L ∈ W.InIoBPPpoly

/-- **Theorem 8** (`thm:zk-to-owf-wc`): If `L ∉ ioP/poly` has a constant-round, public-coin
`(ε_c, ε_s, ε_zk)`-ZK argument with `ε_c + ε_s + ε_zk <_n 1`, then auxiliary-input one-way
functions exist. -/
theorem thm_zk_to_owf_wc (W : CryptoWorld) (L : W.Lang)
    (hnot : L ∉ W.InIoPpoly) (H : ZKToAiOWFHyp W L) :
    W.AiOWFExists = true := by
  by_contra hno
  obtain ⟨p, hp_poly, hp_pos, n₀, hn₀⟩ := H.nontrivial
  have h1 : ∃ n₀, ∀ n ≥ n₀, H.εc n + H.εs n + H.εzk n < 1 - 1 / p n :=
    ⟨n₀, fun n hn ↦ by linarith [hn₀ n hn]⟩
  have hbpp : L ∈ W.InIoBPPpoly := H.ioue_decider hno p hp_poly hp_pos h1
  exact hnot (W.ioBPPpoly_subset_ioPpoly L hbpp)

/-- **Corollary 4** (`cor:zk-to-owf`): Suppose `NP ⊈ ioP/poly` and every `L ∈ NP` has a
constant-round, public-coin `(ε_c, ε_s, ε_zk)`-ZK argument with `ε_c + ε_s + ε_zk <_n 1`
(yielding both `AiOWFExists` and decision-to-inversion reductions). Then standard one-way
functions exist. -/
theorem cor_zk_to_owf (W : CryptoWorld)
    (hNP_hard : ∃ L : W.Lang, L ∈ W.InNP ∧ L ∉ W.InIoPpoly)
    (hZK : ∀ L : W.Lang, L ∈ W.InNP → ZKToAiOWFHyp W L)
    (hDTI : ∀ L : W.Lang, L ∈ W.InNP → L ∈ W.HasDTIReduction) :
    W.OWFExists = true := by
  obtain ⟨L, hL_NP, hL_not⟩ := hNP_hard
  have hai : W.AiOWFExists = true := thm_zk_to_owf_wc W L hL_not (hZK L hL_NP)
  have havg : W.ExistsAvgHardNP = true := W.lmp_aiowf_to_avghard hai
  exact W.lmp_reduction_to_owf havg hDTI

end Papers.arxiv_2602_17651

end
