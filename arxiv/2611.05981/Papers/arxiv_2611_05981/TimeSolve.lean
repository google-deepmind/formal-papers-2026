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

public import Papers.arxiv_2611_05981.TimeTrial
public import Papers.arxiv_2611_05981.TimeSplit

/-!
# Uniform execution from a single binary tape
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

variable {Γ : World} {n k m : Γ → ℕ}
  {d a : ∀ i, FormulaDraw (n i) (k i) (m i)} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, RandomClause (n i) (k i)} {S : ∀ i, Multiset (RandomClause (n i) (k i))}
variable {limit b T t : Γ → ℕ}

theorem Fast.width (hn : Fast Γ n) (hk : Fast Γ k) (hm : Fast Γ m) (ht : Fast Γ t) :
    Fast Γ (fun i ↦ FairBits.width (n i) (k i) (m i) (t i)) :=
  ((Fast.nat _ 1).add (((hn.add hk).mul hm).add (hn.succ.mul ht))).add
    ((hm.add ht).add ((Fast.nat _ 2).mul hn))

theorem Fast.parse (hn : Fast Γ n) (hk : Fast Γ k) (hm : Fast Γ m) (ht : Fast Γ t) :
    Decoder Γ (fun i ↦ FairBits.parse (n i) (k i) (m i) (t i)) := by
  have he := (Decoder.block (hn.width hk hm ht)).rows hn
  exact ((he.split (Decoder.block hk)).rows hm).split ((he.split (Decoder.bit Γ)).rows ht)

theorem Fast.unpack {u : ∀ i, Block (bits (n i) (k i) (m i) (t i))}
    (hn : Fast Γ n) (hk : Fast Γ k) (hm : Fast Γ m) (ht : Fast Γ t) (hu : Fast Γ u) :
    Fast Γ (fun i ↦ FairBits.unpack (n i) (k i) (m i) (t i) (u i)) := by
  have he := hn.parse hk hm ht
  exact (he.split he).apply (Δ := Γ) ⟨id, fun _ ↦ rfl, Builds.input Γ⟩ u hu

theorem Fast.solve {u : ∀ i, Block (bits (n i) (k i) (m i) (T i * n i))}
    (hd : Fast Γ d) (hx : Fast Γ x) (hz : Fast Γ z) (hu : Fast Γ u)
    (hb : Fast Γ b) (hc : Fast Γ limit) (ht : Fast Γ T) (ha : Fast Γ k)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ limit i))
    (hn : ∀ i, 0 < n i) (hl : ∀ i, k i ≤ n i) :
    Fast Γ (fun i ↦ FairBits.solve (hn i) (hl i) (limit i) (b i) (T i)
      (d i) (x i) (z i) (u i)) :=
  hd.run hx hz (hx.dim.unpack ha hd.dim (ht.mul hx.dim) hu) hb hc hk hn hl

end

end

end Papers.arxiv_2611_05981.Time
