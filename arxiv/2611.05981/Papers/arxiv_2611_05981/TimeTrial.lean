module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.TimeRank

/-!
# From seeds to two verified attempts
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

variable {Γ : World} {n k m : Γ → ℕ}
  {d a : ∀ i, FormulaDraw (n i) (k i) (m i)} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, RandomClause (n i) (k i)} {S : ∀ i, Multiset (RandomClause (n i) (k i))}
variable {limit b t r : Γ → ℕ} {q : ∀ i, Seed (n i) (k i) (m i) (t i) (r i)}

theorem Fast.decode (hq : Fast Γ q) (hn : ∀ i, 0 < n i) (hk : ∀ i, k i ≤ n i) :
    Fast Γ (fun i ↦ FairBits.decode (hn i) (hk i) (q i)) := by
  unfold FairBits.decode
  refine Fast.pair (hq.fst.dim.array _ ?_) (hq.snd.dim.array _ ?_)
  · intro Δ ρ j hj
    have h := (hq.fst.along ρ).lookup hj
    exact (h.fst.pick h.snd.dim (fun i ↦ hk (ρ i))).signEquiv h.snd h.fst.dim
  · intro Δ ρ j hj
    have h := (hq.snd.along ρ).lookup hj
    exact (h.fst.chooseOne (fun i ↦ hn (ρ i))).pair h.snd

theorem Fast.trial (hd : Fast Γ d) (hx : Fast Γ x) (hz : Fast Γ z)
    (hq : Fast Γ q) (hb : Fast Γ b) (hc : Fast Γ limit)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ limit i))
    (hn : ∀ i, 0 < n i) (hl : ∀ i, k i ≤ n i) :
    Fast Γ (fun i ↦ FairBits.trial (limit i) (b i) (d i) (x i) (z i)
      (FairBits.decode (hn i) (hl i) (q i))) := by
  have ht := hq.decode hn hl
  exact hd.execute ht.fst hx hz ht.snd hb hc hk

theorem Fast.run {w : ∀ i, Input (n i) (k i) (m i) (t i)}
    (hd : Fast Γ d) (hx : Fast Γ x) (hz : Fast Γ z)
    (hw : Fast Γ w) (hb : Fast Γ b) (hc : Fast Γ limit)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ limit i))
    (hn : ∀ i, 0 < n i) (hl : ∀ i, k i ≤ n i) :
    Fast Γ (fun i ↦ FairBits.run (hn i) (hl i) (limit i) (b i) (d i) (x i) (z i) (w i)) := by
  have h₁ := hd.trial hx hz hw.fst hb hc hk hn hl
  have h₂ := hd.trial hx hz hw.snd hb hc hk hn hl
  refine h₁.casesOption ?_ ?_
  · intro Δ ρ he
    exact (h₂.along ρ).congr fun i ↦ by simp only [FairBits.run, he]
  · intro Δ ρ u hu he
    exact hu.some.congr fun i ↦ by simp only [FairBits.run, he]

end

end

end Papers.arxiv_2611_05981.Time
