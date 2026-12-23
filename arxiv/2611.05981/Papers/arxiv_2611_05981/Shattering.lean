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

public import Papers.arxiv_2611_05981.Localization
public import PaperLib.InformationTheory.Coding.HammingBallVolume
import Mathlib.Tactic.Linarith

/-!
# Localized components give small regions

The prefix of the formula controls energy and forced disagreements. The denominator
in the final mass comparison counts solutions of the full formula.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Relation AuxiliaryCore

variable {n m l k D h : ℕ} {F : Formula n m} {G : Formula n l} {x y : Assignment n}
  {ε κ N r b : ℝ}

/-- An indexed subformula, allowing repeated occurrences. The prefix of length
`l` uses the canonical embedding `Fin l ↪ Fin m`. -/
@[expose] def Included (G : Formula n l) (F : Formula n m) : Prop :=
  ∃ e : Fin l ↪ Fin m, ∀ j, G j = F (e j)

theorem Included.energy_le (hgf : Included G F) (y : Assignment n) : energy G y ≤ energy F y := by
  obtain ⟨e, he⟩ := hgf
  apply card_le_card_of_injOn e
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, by rw [← he]; exact (mem_filter.mp hj).2⟩
  · exact e.injective.injOn

theorem Included.walk (hgf : Included G F) (p : ReflTransGen (SublevelEdge F D h) x y) :
    ReflTransGen (SublevelEdge G D h) x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    exact ih.tail ⟨(hgf.energy_le _).trans e.1, (hgf.energy_le _).trans e.2.1, e.2.2⟩

/-- Expansion property in Lemma 8.14. A variable is counted once even when
many occurrences witness its forcing. The threshold `r` is an absolute size. -/
@[expose] def ForcingExpansion (G : Formula n l) (x : Assignment n) (r N : ℝ) : Prop :=
  ∀ A : Finset (Fin n), r ≤ A.card →
    N ≤ ((A.filter fun v => ∃ j, Forces (G j) x v ∧ 3 ≤ ((G j).vars ∩ A).card).card : ℝ)

/-- Large disagreements force a large auxiliary core. -/
theorem ForcingExpansion.core_le_of_large (he : ForcingExpansion G x r N)
    (hy : r ≤ hammingDist x y) : N ≤ (core G x (changes G x y)).card := by
  rw [← card_delta] at hy
  refine (he _ hy).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro v hv
  obtain ⟨hd, j, hf, hs⟩ := mem_filter.mp hv
  have hforced : v ∉ unforced G x := fun hu => mem_unforced.mp hu j hf
  have hc : v ∈ changes G x y := mem_sdiff.mpr ⟨hd, hforced⟩
  have ht : v ∈ sat (G j) x := hf.symm ▸ mem_singleton_self v
  apply exceptionalSet_subset_core
  refine mem_exceptionalSet.mpr ⟨hc, j, ⟨?_, hs.trans (card_le_card ?_)⟩, (mem_sat.mp ht).1⟩
  · rw [show sat (G j) x = {v} from hf]
    exact singleton_subset_iff.mpr (mem_union_right _ hc)
  · intro u hu
    obtain ⟨huC, hdu⟩ := mem_inter.mp hu
    refine mem_inter.mpr ⟨huC, ?_⟩
    by_cases h' : u ∈ unforced G x
    · exact mem_union_left _ h'
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hdu, h'⟩)

/-- Deterministic localization in the last proof of §8. A path may visit
nonsolutions as long as it stays below the energy cutoff. -/
theorem component_in_ball (hgf : Included G F) (hx : Satisfies F univ x)
    (hw : ∀ j, (G j).vars.card = k) (he : 0 < ε) (he' : ε < 6 / 7) (hk : 0 < κ)
    (hn : 2 / ε ≤ N) (hd : (D : ℝ) ≤ ε * N / 2) (hi : SparseIncidence G k D ε κ N)
    (hnw : NoWitness G x h ε κ N) (hex : ForcingExpansion G x r N)
    (p : ReflTransGen (SublevelEdge F D h) x y) : (hammingDist x y : ℝ) < r := by
  have hx' := energy_eq_zero.mp (Nat.eq_zero_of_le_zero
    ((hgf.energy_le x).trans (energy_eq_zero.mpr hx).le))
  have hsmall := component_localization hx' hw he he' hk hn hd hi hnw (hgf.walk p)
  have hn' : 0 < N := (by positivity : 0 < 2 / ε).trans_le hn
  by_contra! hy
  have hbig := hex.core_le_of_large hy
  linarith [mul_pos he hn']

/-- A component has small mass if it is entirely exceptional or if any
nonexceptional center confines it to a small ball. -/
theorem region_bound_of_exceptions {bad : Finset (Assignment n)} {R : ℕ}
    (hbad : (bad.card : ℝ) ≤ b * (solutions F univ).card)
    (hvol : (TauCeti.hammingBallVolume 2 n R : ℝ) ≤ b * (solutions F univ).card)
    (hball : ∀ x, Satisfies F univ x → x ∉ bad →
      ∀ y ∈ region F D h x, hammingDist x y ≤ R) (z : Assignment n) :
    ((region F D h z).card : ℝ) ≤ b * (solutions F univ).card := by
  by_cases hall : region F D h z ⊆ bad
  · exact (Nat.cast_le.mpr (card_le_card hall)).trans hbad
  obtain ⟨x, hx, hgood⟩ := not_subset.mp hall
  obtain ⟨hs, p⟩ := mem_region.mp hx
  rw [region_eq_of_reachable p]
  have hsub : region F D h x ⊆ TauCeti.hammingBall x R :=
    fun y hy => TauCeti.mem_hammingBall.mpr (hball x hs hgood y hy)
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  simpa only [TauCeti.card_hammingBall, Fintype.card_bool, Fintype.card_fin] using hvol

/-- Binary entropy bound used at the end of §8. The volume includes the outer
sphere, so a real radius can be rounded down. -/
theorem volume_bound {R : ℕ} (hn : 1 ≤ n) (hr : (R : ℝ) / n ≤ 1 / 2) :
    (TauCeti.hammingBallVolume 2 n R : ℝ) ≤
      (2 : ℝ) ^ (n * InformationTheory.realBinaryEntropyBits ((R : ℝ) / n)) := by
  have hb := PaperLib.InformationTheory.Coding.hammingBallVolume_le_rpow_binaryEntropyBits
    (q := 2) (r := R) (by decide) hn (by norm_num; linarith)
  norm_num at hb
  exact hb

/-- Combine the deterministic parts of Theorems 8.2 and 1.4. The exceptional
set can include solutions with a witness, or with failed forcing expansion.
The two mass bounds are compared to the full solution count. -/
theorem shattered_of_expansion (hgf : Included G F) (hs : (solutions F univ).Nonempty)
    (hw : ∀ j, (G j).vars.card = k) (he : 0 < ε) (he' : ε < 6 / 7) (hk : 0 < κ)
    (hn : 2 / ε ≤ N) (hd : (D : ℝ) ≤ ε * N / 2) (hd' : 1 ≤ D)
    (hi : SparseIncidence G k D ε κ N) {bad : Finset (Assignment n)}
    (hbad : (bad.card : ℝ) ≤ b * (solutions F univ).card)
    (hvol : (TauCeti.hammingBallVolume 2 n ⌊r⌋₊ : ℝ) ≤ b * (solutions F univ).card)
    (hgood : ∀ x, Satisfies F univ x → x ∉ bad →
      NoWitness G x h ε κ N ∧ ForcingExpansion G x r N) : Shattered F D h b := by
  apply shattered_of_region_bound hd' hs
  intro z _
  refine region_bound_of_exceptions hbad hvol ?_ z
  intro x hx hxb y hy
  obtain ⟨hnw, hex⟩ := hgood x hx hxb
  exact Nat.le_floor (component_in_ball hgf hx hw he he' hk hn hd hi hnw hex
    (mem_region.mp hy).2).le

end

end Papers.arxiv_2611_05981
