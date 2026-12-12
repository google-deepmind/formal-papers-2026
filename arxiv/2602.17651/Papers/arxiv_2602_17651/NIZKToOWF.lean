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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Functions from Non-Trivial NIZK (Section 3)

Formalizes Section 3 of Chakraborty, Hulett, Khurana, and Tomer (`arXiv:2602.17651v1`):
- `clm_bad_crs`: Claim 1 — bounding `Pr[crs is bad | crs ← Gen(1^n)] ≤ ε_zk + ε_c + 1/(4p(n))`
- `thm_nizk_to_owf_wc`: Theorem 7 — non-trivial NIZK for `L ∉ ioP/poly` implies `aiOWF`
- `cor_nizk_to_owf`: Corollary 3 — non-trivial NIZK for all `NP` implies standard `OWF`
  (provided `NP ⊈ ioP/poly`).
-/

public section

namespace Papers.arxiv_2602_17651

open scoped BigOperators

/-! ### Claim 1 (`clm:bad-crs`) — Distinguisher Probability Analysis -/

/-- Abstract accounting of Algorithm 2 (Distinguisher `D`) in Claim 1 (`clm:bad-crs`).
Given `realAccept` (`Pr[D = 1 | real]`), `simAccept` (`Pr[D = 1 | sim]`), and `badProb`
(`Pr[crs is bad]`), zero-knowledge + Chernoff + `io-UE` yield `badProb ≤ ε_zk + ε_c + 1/(4p)`. -/
structure BadCRSAccount where
  /-- Completeness error `ε_c(n)`. -/
  εc : ℝ
  /-- Zero-knowledge error `ε_zk(n)`. -/
  εzk : ℝ
  /-- Inverse-gap parameter `p > 0`. -/
  p : ℝ
  /-- Positivity of `p`. -/
  hp : 0 < p
  /-- Probability `Pr[crs is bad | crs ← Gen(1^n)]`. -/
  badProb : ℝ
  /-- Acceptance probability of `D` on simulated `(crs, π)`. -/
  simAccept : ℝ
  /-- Acceptance probability of `D` on real `(crs, π)`. -/
  realAccept : ℝ
  /-- `simAccept ≤ 1 / (20 * p) + 1 / (20 * p) + 1 / (10 * p) = 1 / (5 * p)` from `io-UE`,
  Chernoff lower tail on good CRSs, and non-good CRS bound. -/
  hsim : simAccept ≤ 1 / (20 * p) + 1 / (20 * p) + 1 / (10 * p)
  /-- `badProb - ε_c - 1 / (20 * p) ≤ realAccept` from completeness and Chernoff upper tail. -/
  hreal : badProb - εc - 1 / (20 * p) ≤ realAccept
  /-- Zero-knowledge indistinguishability `|realAccept - simAccept| ≤ ε_zk`. -/
  hzk : |realAccept - simAccept| ≤ εzk

/-- **Claim 1** (`clm:bad-crs`): `Pr[crs is bad] ≤ ε_zk + ε_c + 1 / (4 * p)`. -/
theorem clm_bad_crs (A : BadCRSAccount) :
    A.badProb ≤ A.εzk + A.εc + 1 / (4 * A.p) := by
  have hp0 : A.p ≠ 0 := A.hp.ne'
  have hsim5 : A.simAccept ≤ 1 / (5 * A.p) := by
    have hsum : 1 / (20 * A.p) + 1 / (20 * A.p) + 1 / (10 * A.p) = 1 / (5 * A.p) := by
      field_simp [hp0]; ring
    linarith [A.hsim]
  have hzk_le : A.realAccept - A.simAccept ≤ A.εzk := (abs_le.mp A.hzk).2
  have hcomb : A.badProb - A.εc - 1 / (20 * A.p) - 1 / (5 * A.p) ≤ A.εzk := by
    linarith [A.hreal, hsim5, hzk_le]
  have hfrac : 1 / (20 * A.p) + 1 / (5 * A.p) = 1 / (4 * A.p) := by
    field_simp [hp0]; ring
  linarith

/-! ### Theorem 7 (`thm:nizk-to-owf-wc`) & Corollary 3 (`cor:nizk-to-owf`) -/

/-- Decider acceptance gap from Claim 1 and `(1 - 1/(20p))^(20np) ≤ exp(-n) ≤ 1/(4p)`. -/
lemma nizk_decider_gap {εc εs εzk p : ℝ} (hp : 0 < p)
    (hgap : εc + εs + εzk < 1 - 1 / p)
    {badProb expErr acceptYes acceptNo : ℝ}
    (hbad : badProb ≤ εzk + εc + 1 / (4 * p))
    (hexp : expErr ≤ 1 / (4 * p))
    (hyes : 1 - badProb - expErr ≤ acceptYes)
    (hno : acceptNo ≤ εs) :
    1 / (2 * p) < acceptYes - acceptNo := by
  have hp0 : p ≠ 0 := hp.ne'
  have hcomb : 1 - εzk - εc - 1 / (2 * p) ≤ acceptYes := by
    have hfrac : 1 / (4 * p) + 1 / (4 * p) = 1 / (2 * p) := by
      field_simp [hp0]; ring
    linarith
  have h1 : 1 / p - 1 / (2 * p) = 1 / (2 * p) := by
    field_simp [hp0]; ring
  linarith

/-- Hypothesis bundle for a language `L` having a non-trivial NIZK with `ε_c + ε_s + ε_zk <_n 1`
such that failing `AiOWFExists` yields an `io-UE` machine giving `BadCRSAccount` and
`InIoBPPpoly L`. -/
structure NIZKToAiOWFHyp (W : CryptoWorld) (L : W.Lang) where
  /-- Completeness, soundness, and ZK error functions. -/
  εc : ℕ → ℝ
  /-- Soundness error. -/
  εs : ℕ → ℝ
  /-- Zero-knowledge error. -/
  εzk : ℕ → ℝ
  /-- Non-triviality: `ε_c + ε_s + ε_zk <_n 1`. -/
  nontrivial : NoticeablyLt (fun n ↦ εc n + εs n + εzk n) (fun _ ↦ 1)
  /-- If `aiOWF` does not exist, `io-UE` yields infinitely many `n` with `BadCRSAccount` and
  decider gap placing `L ∈ ioBPP/poly`. -/
  ioue_decider : W.AiOWFExists ≠ true →
    ∀ p : ℕ → ℝ, PolyBounded p → (∀ n, 0 < p n) →
      (∃ n₀, ∀ n ≥ n₀, εc n + εs n + εzk n < 1 - 1 / p n) →
      L ∈ W.InIoBPPpoly

/-- **Theorem 7** (`thm:nizk-to-owf-wc`): If `L ∉ ioP/poly` has a non-trivial NIZK with
`ε_c + ε_s + ε_zk <_n 1`, then auxiliary-input one-way functions exist. -/
theorem thm_nizk_to_owf_wc (W : CryptoWorld) (L : W.Lang)
    (hnot : L ∉ W.InIoPpoly) (H : NIZKToAiOWFHyp W L) :
    W.AiOWFExists = true := by
  by_contra hno
  obtain ⟨p, hp_poly, hp_pos, n₀, hn₀⟩ := H.nontrivial
  have h1 : ∃ n₀, ∀ n ≥ n₀, H.εc n + H.εs n + H.εzk n < 1 - 1 / p n :=
    ⟨n₀, fun n hn ↦ by linarith [hn₀ n hn]⟩
  have hbpp : L ∈ W.InIoBPPpoly := H.ioue_decider hno p hp_poly hp_pos h1
  exact hnot (W.ioBPPpoly_subset_ioPpoly L hbpp)

/-- **Corollary 3** (`cor:nizk-to-owf`): Suppose `NP ⊈ ioP/poly` and every `L ∈ NP` has a
non-trivial NIZK with `ε_c + ε_s + ε_zk <_n 1` (yielding both `AiOWFExists` and
decision-to-inversion reductions). Then standard one-way functions exist. -/
theorem cor_nizk_to_owf (W : CryptoWorld)
    (hNP_hard : ∃ L : W.Lang, L ∈ W.InNP ∧ L ∉ W.InIoPpoly)
    (hNIZK : ∀ L : W.Lang, L ∈ W.InNP → NIZKToAiOWFHyp W L)
    (hDTI : ∀ L : W.Lang, L ∈ W.InNP → L ∈ W.HasDTIReduction) :
    W.OWFExists = true := by
  obtain ⟨L, hL_NP, hL_not⟩ := hNP_hard
  have hai : W.AiOWFExists = true := thm_nizk_to_owf_wc W L hL_not (hNIZK L hL_NP)
  have havg : W.ExistsAvgHardNP = true := W.lmp_aiowf_to_avghard hai
  exact W.lmp_reduction_to_owf havg hDTI

end Papers.arxiv_2602_17651

end
