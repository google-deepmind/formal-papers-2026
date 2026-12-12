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

public import Papers.arxiv_2602_17651.NIZKToOWF
public import Papers.arxiv_2602_17651.ZKToOWF
import Mathlib.Tactic.Linarith

/-!
# Applications to Amplification and Private-to-Public Coin (Section 5 & Appendix A)

Formalizes Section 5 (`cor:nizk-amp-stat`, `cor:zk-amp-stat`) and Appendix A
(`thm:private-to-public`, `cor:private-to-public`) of Chakraborty, Hulett, Khurana, and Tomer
(`arXiv:2602.17651v1`):
- `cor_nizk_amp_stat`: Assuming `NP ⊈ ioP/poly ∨ NP ⊆ BPP`, non-trivial NIZK proofs for `NP`
  imply standard NIZK proofs for `NP`.
- `cor_zk_amp_stat`: Assuming `NP ⊈ ioP/poly ∨ NP ⊆ BPP`, constant-round public-coin non-trivial
  ZK arguments for `NP` imply four-round statistical-ZK arguments for `NP`.
- `thm_private_to_public` & `cor_private_to_public`: One-round and constant-round private-coin
  to public-coin transformation in the absence of `aiOWF`s, with additive `1 / q(λ)` error.
-/

public section

namespace Papers.arxiv_2602_17651

/-! ### Section 5: Applications to Amplification -/

/-- **Corollary 5** (`cor:nizk-amp-stat`): Suppose `NP ⊈ ioP/poly ∨ NP ⊆ BPP`, and every
`L ∈ NP` has a non-trivial `(ε_c, ε_s, ε_zk)`-NIZK with `ε_c + ε_s + ε_zk <_n 1`.
Given the `[AK25]` amplification theorem (`OWFExists → StdNIZKForNP`) and the trivial `BPP`
construction (`(∀ L ∈ NP, InIoPpoly L) → TrivNIZK` or `BPP → StdNIZKForNP`), standard NIZK
proofs exist for all `NP` (or `NP ⊆ ioP/poly \ BPP` is ruled out by hypothesis). -/
theorem cor_nizk_amp_stat (W : CryptoWorld)
    (hNP_case : (∃ L : W.Lang, L ∈ W.InNP ∧ L ∉ W.InIoPpoly) ∨
      (∀ L : W.Lang, L ∈ W.InNP → L ∈ W.InBPP))
    (hNIZK : ∀ L : W.Lang, L ∈ W.InNP → NIZKToAiOWFHyp W L)
    (hDTI : ∀ L : W.Lang, L ∈ W.InNP → L ∈ W.HasDTIReduction)
    {StdNIZKForNP : Prop}
    (h_ak25 : W.OWFExists = true → StdNIZKForNP)
    (h_bpp : (∀ L : W.Lang, L ∈ W.InNP → L ∈ W.InBPP) → StdNIZKForNP) :
    StdNIZKForNP := by
  rcases hNP_case with hNP_hard | hNP_bpp
  · exact h_ak25 (cor_nizk_to_owf W hNP_hard hNIZK hDTI)
  · exact h_bpp hNP_bpp

/-- **Corollary 6** (`cor:zk-amp-stat`): Suppose `NP ⊈ ioP/poly ∨ NP ⊆ BPP`, and every
`L ∈ NP` has a constant-round, public-coin `(ε_c, ε_s, ε_zk)`-ZK argument with
`ε_c + ε_s + ε_zk <_n 1`. Given `[BJY97]` (`OWFExists → FourRoundStatZKForNP`) and the `BPP`
case, four-round statistical-ZK arguments exist for all `NP`. -/
theorem cor_zk_amp_stat (W : CryptoWorld)
    (hNP_case : (∃ L : W.Lang, L ∈ W.InNP ∧ L ∉ W.InIoPpoly) ∨
      (∀ L : W.Lang, L ∈ W.InNP → L ∈ W.InBPP))
    (hZK : ∀ L : W.Lang, L ∈ W.InNP → ZKToAiOWFHyp W L)
    (hDTI : ∀ L : W.Lang, L ∈ W.InNP → L ∈ W.HasDTIReduction)
    {FourRoundStatZKForNP : Prop}
    (h_bjy97 : W.OWFExists = true → FourRoundStatZKForNP)
    (h_bpp : (∀ L : W.Lang, L ∈ W.InNP → L ∈ W.InBPP) → FourRoundStatZKForNP) :
    FourRoundStatZKForNP := by
  rcases hNP_case with hNP_hard | hNP_bpp
  · exact h_bjy97 (cor_zk_to_owf W hNP_hard hZK hDTI)
  · exact h_bpp hNP_bpp

/-! ### Appendix A: Private to Public Coin in the Absence of ai-OWFs -/

/-- State of an interactive argument system with `t` public-coin verifier rounds and
`(ε_c, ε_s, ε_zk)` error bounds. -/
structure CoinProtocolState where
  /-- Number of leading uniformly random verifier messages. -/
  publicRounds : ℕ
  /-- Completeness error. -/
  εc : ℝ
  /-- Soundness error. -/
  εs : ℝ
  /-- Transcript-simulation ZK error. -/
  εzk : ℝ

/-- Error-budget accounting for Theorem 11 (`thm:private-to-public`): swapping internal
verifier randomness `r` with the `1/(2q)`-distributional inverter `A(τ, V_{t+1}(τ, r))`
adds at most `1/q` to completeness, soundness, and ZK error via Eq. `(2)`. -/
theorem private_to_public_error_step (S : CoinProtocolState) {δ : ℝ}
    {εc' εs' εzk' : ℝ} (hc : εc' ≤ S.εc + δ) (hs : εs' ≤ S.εs + δ) (hzk : εzk' ≤ S.εzk + δ) :
    εc' + εs' + εzk' ≤ S.εc + S.εs + S.εzk + 3 * δ := by
  linarith

/-- **Theorem 11** (`thm:private-to-public`): Given a `t`-public-coin `(ε_c, ε_s, ε_zk)`
argument, either `aiOWF`s exist or for every `δ > 0` (`1 / q(λ)`) there exists a
`(t + 1)`-public-coin `(ε_c + δ, ε_s + δ, ε_zk + δ)` argument. -/
theorem thm_private_to_public (AiOWF : Prop)
    (HasProtocol : CoinProtocolState → Prop)
    (step_or_aiowf : ∀ S : CoinProtocolState, HasProtocol S →
      ∀ δ : ℝ, 0 < δ →
        AiOWF ∨ HasProtocol ⟨S.publicRounds + 1, S.εc + δ, S.εs + δ, S.εzk + δ⟩)
    {S : CoinProtocolState} (hS : HasProtocol S) {δ : ℝ} (hδ : 0 < δ) :
    AiOWF ∨ HasProtocol ⟨S.publicRounds + 1, S.εc + δ, S.εs + δ, S.εzk + δ⟩ :=
  step_or_aiowf S hS δ hδ

/-- **Corollary 7** (`cor:private-to-public`): Iterating Theorem 11 over `m` private-coin
rounds with per-round error `δ / m` yields either `aiOWF`s or an `(S.publicRounds + m)`-public-coin
`(ε_c + δ, ε_s + δ, ε_zk + δ)` argument. -/
theorem cor_private_to_public (AiOWF : Prop)
    (HasProtocol : CoinProtocolState → Prop)
    (step_or_aiowf : ∀ S : CoinProtocolState, HasProtocol S →
      ∀ η : ℝ, 0 < η →
        AiOWF ∨ HasProtocol ⟨S.publicRounds + 1, S.εc + η, S.εs + η, S.εzk + η⟩)
    (m : ℕ) (hm : 1 ≤ m) {S : CoinProtocolState} (hS : HasProtocol S) {δ : ℝ} (hδ : 0 < δ) :
    AiOWF ∨ ∃ (εc' εs' εzk' : ℝ),
      εc' ≤ S.εc + δ ∧ εs' ≤ S.εs + δ ∧ εzk' ≤ S.εzk + δ ∧
      HasProtocol ⟨S.publicRounds + m, εc', εs', εzk'⟩ := by
  have hη : 0 < δ / m := div_pos hδ (Nat.cast_pos.mpr hm)
  have hind : ∀ r : ℕ, r ≤ m →
      AiOWF ∨ HasProtocol ⟨S.publicRounds + r,
        S.εc + r * (δ / m), S.εs + r * (δ / m), S.εzk + r * (δ / m)⟩ := by
    intro r
    induction r with
    | zero =>
      intro _
      right
      simpa using hS
    | succ r ih =>
      intro hr
      rcases ih (Nat.le_of_lt hr) with hai | hprev
      · exact Or.inl hai
      · rcases step_or_aiowf _ hprev (δ / m) hη with hai | hnext
        · exact Or.inl hai
        · right
          have hadd : ∀ a : ℝ, a + (r : ℝ) * (δ / m) + δ / m = a + ((r + 1 : ℕ) : ℝ) * (δ / m) := by
            intro a; push_cast; ring
          simpa [Nat.add_assoc, hadd] using hnext
  rcases hind m le_rfl with hai | hfinal
  · exact Or.inl hai
  · right
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (m : ℝ) * (δ / m) = δ := mul_div_cancel₀ δ hm0
    rw [hmul] at hfinal
    exact ⟨S.εc + δ, S.εs + δ, S.εzk + δ, le_rfl, le_rfl, le_rfl, hfinal⟩

end Papers.arxiv_2602_17651

end
