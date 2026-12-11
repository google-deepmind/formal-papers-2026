module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2612_09406.Endpoints
public import Papers.arxiv_2612_09406.Setting
public import Papers.arxiv_2612_09406.LocalAux

/-!
# Shared setup for Lemma 6.1(b)

The setup theorem is split from the endpoint-counting argument so that each module remains
within the workspace's long-file limit.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

/-- A two-path configuration: the pinned path system and the free path system. -/
abbrev LocalBC (V : Type*) := Sys V × Sys V

/-- The data produced by the setup of Lemma 6.1(b): the family of two-path configurations, its
successor assignments and the endpoint sets R, Q, B, I, Z with their properties. -/
structure LocalBSetup {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (d a : ℕ) (U Y : Finset V)
    (α β v : V) (c₀ : LocalBC V) (pin free : LocalBC V → V)
    (cat : LocalBC V → Sys V) (asg : LocalBC V → V → Option V)
    (Fam : Set (LocalBC V)) (R Q B I Z : Finset V) where
  hc₀ : c₀ ∈ Fam
  hgood_parts {c : LocalBC V} (hc : c ∈ Fam) :
      c.1.Valid G ∧ c.2.Valid G ∧ c.1.cyc = c.2.cyc ∧
        LongCycles a c.1.cyc ∧
        (c.1.path ++ c.2.path).Nodup ∧
        ((c.1.path.head? = some α ∧ c.2.path.head? = some β) ∨
          (c.1.path.head? = some β ∧ c.2.path.head? = some α)) ∧
        (∃ z, c.1.path.getLast? = some z ∧ G.Adj z α ∧ G.Adj z β) ∧
        (a < c.1.path.length ∨
          (c.1.path.head? = some α ∧
            ∃ x γ, [x, γ] <:+: c.1.path ∧ γ ∈ Y ∧ G.Adj x β)) ∧
        (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support = U
  hcat_valid {c : LocalBC V} (hc : c ∈ Fam) : (cat c).Valid G
  hcat_supp {c : LocalBC V} (hc : c ∈ Fam) : (cat c).supp = U
  hpin_spec {c : LocalBC V} (hc : c ∈ Fam) :
      c.1.path.getLast? = some (pin c)
  hfree_spec {c : LocalBC V} (hc : c ∈ Fam) :
      c.2.path.getLast? = some (free c)
  hcat_head {c : LocalBC V} (hc : c ∈ Fam) :
      (cat c).path.head? = c.1.path.head?
  hcat_last {c : LocalBC V} (hc : c ∈ Fam) :
      (cat c).path.getLast? = some (free c)
  hpin_mem {c : LocalBC V} (hc : c ∈ Fam) : pin c ∈ U
  hfree_mem {c : LocalBC V} (hc : c ∈ Fam) : free c ∈ U
  hpin_ne_free {c : LocalBC V} (hc : c ∈ Fam) : pin c ≠ free c
  hcat_pin_asg {c : LocalBC V} (hc : c ∈ Fam) :
      (cat c).asg (pin c) = some (c.2.path.head (hgood_parts hc).2.1.isPath.ne_nil)
  hasg_some_cat {c : LocalBC V} (hc : c ∈ Fam) {x y : V}
      (hxy : asg c x = some y) : (cat c).asg x = some y
  hasg_source_ne_pin {c : LocalBC V} (hc : c ∈ Fam) {x y : V}
      (hxy : asg c x = some y) : x ≠ pin c
  hroot_image_iff {c : LocalBC V} (hc : c ∈ Fam) {y : V} :
      (∃ x, asg c x = some y) ↔ y ∈ U ∧ y ≠ α ∧ y ≠ β
  hinj : ∀ c ∈ Fam, ∀ x x' y, asg c x = some y → asg c x' = some y → x = x'
  himg : ∀ c ∈ Fam, ∀ y, (∃ x, asg c x = some y) ↔
      (∃ x, asg c₀ x = some y)
  hRqual : Qualifies (fun c : LocalBC V => asg c) free Fam U c₀ R
  hRsub : R ⊆ U
  hRmem : free c₀ ∈ R
  hQsub : Q ⊆ U
  hws : IsWitness asg free Fam U c₀ c₀ (free c₀)
  hfree_asg_none {c : LocalBC V} (hc : c ∈ Fam) :
      asg c (free c) = none
  hBsub : B ⊆ {pin c₀, free c₀}
  hBcard_bounds : 1 ≤ B.card ∧ B.card ≤ 2
  hcardR : R.card = B.card + Q.card
  hcardU : U.card + I.card = 2 * Q.card + B.card + Z.card
  hpin_adj {c : LocalBC V} (hc : c ∈ Fam) :
      G.Adj (pin c) α ∧ G.Adj (pin c) β
  hpin_heads {c : LocalBC V} (hc : c ∈ Fam) :
      ∀ r, c.1.path.head? = some r → G.Adj (pin c) r
  hαβ : α ≠ β
  hdegR : ∀ w ∈ R, d ≤ #((U).filter (G.Adj w))
  hno_cycle :
      ∀ {c : LocalBC V} {w y : V}, c ∈ Fam → c.2.path.getLast? = some w →
        IsWitness asg free Fam U c₀ c w → w ∈ R →
        y ∈ U → y ∉ Q → G.Adj w y → c.1.cyc y ≠ y → False
  hno_H :
      ∀ {c : LocalBC V} {w y : V}, c ∈ Fam → c.2.path.getLast? = some w →
        IsWitness asg free Fam U c₀ c w → w ∈ R →
        y ∈ U → y ∉ Q → G.Adj w y → y ∈ c.2.path →
        ∀ r, c.2.path.head? = some r → y ≠ r →
        ¬ a < c.2.path.length - c.2.path.idxOf y
  hno_K :
      ∀ {c : LocalBC V} {w y : V}, c ∈ Fam → c.2.path.getLast? = some w →
        IsWitness asg free Fam U c₀ c w → w ∈ R →
        y ∈ U → y ∉ Q → G.Adj w y → y ∈ c.1.path →
        ∀ r, c.1.path.head? = some r → y ≠ r →
        ¬ a - c.2.path.length < c.1.path.length - c.1.path.idxOf y

end Papers.arxiv_2612_09406
