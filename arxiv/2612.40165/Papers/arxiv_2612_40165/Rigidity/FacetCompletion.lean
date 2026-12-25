/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Completing the bipartite graph on a cubical facet

Choose a black centre and join it to every white non-neighbour. For each
other black vertex add exactly one new incident edge. The final set consists
of genuine non-edges, with the two endpoints recorded in a fixed order.
-/

noncomputable section

namespace Cubical.Bipartite

theorem dimension_le_facet_class_card {d : ℕ} (hd : 4 ≤ d) : d ≤ 2 ^ (d - 2) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 - 2 = k - 2 + 1 by omega, pow_succ]
    omega

variable {B W : Type*}

attribute [local instance low] Classical.propDecidable

/-- After completion the centre sees every white vertex of the facet.
Every other black vertex has at least `d` distinct white neighbours there. -/
def CompletesFacet (R : B → W → Prop) (bF : Finset B) (wF : Finset W)
    (d : ℕ) (A : Finset (B × W)) : Prop :=
  ∃ b₀ ∈ bF, (∀ w ∈ wF, R b₀ w ∨ (b₀, w) ∈ A) ∧
    ∀ b ∈ bF, b ≠ b₀ → ∃ t : Finset W, t ⊆ wF ∧ t.card = d ∧
      ∀ w ∈ t, R b w ∨ (b, w) ∈ A

/-- The construction depends only on the two facet colour counts and
the degree of a black vertex within the facet. -/
theorem exists_facet_completion (R : B → W → Prop) (bF : Finset B) (wF : Finset W)
    {d : ℕ} (hd : 4 ≤ d) (hb : bF.card = 2 ^ (d - 2)) (hw : wF.card = 2 ^ (d - 2))
    (hdeg : ∀ b ∈ bF, (wF.filter (R b)).card = d - 1) :
    ∃ A : Finset (B × W), A.card = 2 ^ (d - 1) - d ∧
      (∀ e ∈ A, e.1 ∈ bF ∧ e.2 ∈ wF ∧ ¬ R e.1 e.2) ∧ CompletesFacet R bF wF d A := by
  have hm := dimension_le_facet_class_card hd
  obtain ⟨b₀, h₀⟩ := Finset.card_pos.mp (show 0 < bF.card by omega)
  let missing (b : B) := wF.filter fun w => ¬ R b w
  have card_missing (b : B) (h : b ∈ bF) : (missing b).card = 2 ^ (d - 2) - d + 1 := by
    have e : (wF.filter (R b)).card + (missing b).card = wF.card :=
      Finset.card_filter_add_card_filter_not _
    rw [hdeg b h, hw] at e
    omega
  have nonempty (b : B) (h : b ∈ bF) : (missing b).Nonempty :=
    Finset.card_pos.mp (by rw [card_missing b h]; omega)
  let extra (b : B) : Finset W :=
    if b = b₀ then missing b
    else if h : b ∈ bF then {(nonempty b h).choose} else ∅
  have extra_other (b : B) (h : b ∈ bF) (hn : b ≠ b₀) :
      extra b = {(nonempty b h).choose} := by simp only [extra, ite_eq_right hn, dite_eq_left h]
  let row (b : B) := (extra b).image (Prod.mk b)
  let A := bF.biUnion row
  have mem_A (b : B) (w : W) : (b, w) ∈ A ↔ b ∈ bF ∧ w ∈ extra b := by
    simp [A, row]
  have hrows : (bF : Set B).PairwiseDisjoint row := by
    intro b hb' c hc' hbc
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u, _, eq⟩ := Finset.mem_image.mp hf
    exact hbc (congrArg Prod.fst eq.symm)
  have size_row (b : B) : (row b).card = (extra b).card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  refine ⟨A, ?_, ?_, b₀, h₀, ?_, ?_⟩
  · have size₀ : (row b₀).card = 2 ^ (d - 2) - d + 1 := by
      rw [size_row, show extra b₀ = missing b₀ from ite_eq_left rfl, card_missing _ h₀]
    have size_rest (b : B) (h : b ∈ bF.erase b₀) : (row b).card = 1 := by
      obtain ⟨hn, hb'⟩ := Finset.mem_erase.mp h
      rw [size_row, extra_other b hb' hn, Finset.card_singleton]
    have hp : 2 ^ (d - 1) = 2 ^ (d - 2) * 2 := by
      rw [show d - 1 = d - 2 + 1 by omega, pow_succ]
    unfold A
    rw [Finset.card_biUnion hrows, ← Finset.sum_erase_add _ _ h₀,
      Finset.sum_congr rfl size_rest, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one,
      Finset.card_erase_of_mem h₀, hb, size₀, hp]
    omega
  · rintro ⟨b, w⟩ he
    obtain ⟨hb', hw'⟩ := (mem_A b w).mp he
    have hmiss : w ∈ missing b := by
      by_cases e : b = b₀
      · simpa only [extra, ite_eq_left e] using hw'
      · rw [extra_other b hb' e, Finset.mem_singleton] at hw'
        exact hw'.symm ▸ (nonempty b hb').choose_spec
    exact ⟨hb', Finset.mem_filter.mp hmiss⟩
  · intro w hw'
    by_cases h : R b₀ w
    · exact Or.inl h
    · refine Or.inr ((mem_A b₀ w).mpr ⟨h₀, ?_⟩)
      rw [show extra b₀ = missing b₀ from ite_eq_left rfl]
      exact Finset.mem_filter.mpr ⟨hw', h⟩
  · intro b hb' hn
    let x := (nonempty b hb').choose
    have hx : x ∈ wF ∧ ¬ R b x := Finset.mem_filter.mp (nonempty b hb').choose_spec
    refine ⟨insert x (wF.filter (R b)), Finset.insert_subset_iff.mpr
      ⟨hx.1, Finset.filter_subset _ _⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => hx.2 (Finset.mem_filter.mp h).2), hdeg b hb']
      omega
    · intro w hw'
      rcases Finset.mem_insert.mp hw' with rfl | h
      · exact Or.inr ((mem_A b x).mpr
          ⟨hb', by rw [extra_other b hb' hn]; exact Finset.mem_singleton_self _⟩)
      · exact Or.inl (Finset.mem_filter.mp h).2

end Cubical.Bipartite

end

end Papers.arxiv_2612_40165
