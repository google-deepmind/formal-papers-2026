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

public import Papers.arxiv_2611_05981.RepairAlgorithm
public import Papers.arxiv_2611_05981.RepairEnumerate
public import Papers.arxiv_2611_05981.RepairView
public import Papers.arxiv_2611_05981.RepairForcingBag
public import Papers.arxiv_2611_05981.RepairLinkScore

/-!
# Algorithm 3 on the original occurrences and the retagged endpoint draw
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open Augmentation ConnectEvents Spread Escape

variable {D t : ℕ} {ρ η : ℝ} {S : Multiset (RandomClause n k)} {z y : Assignment n}

/-- The retained indices for any enumeration of the occurrences. -/
@[expose] def maskAt (d : FormulaDraw n k m) (z : Assignment n) :=
  univ.filter fun i ↦ (sat (drawClause (d i)) z).Nonempty

/-- Executable rule with a supplied integer tree budget. -/
@[expose] def ruleWith (b : ℕ) : RepairRule n k := fun S z x W ↦
  let d := (canonicalList S).get
  repair b (drawFormula d) (maskAt d z) x W

/-- Use the paper's integer budget for the fixed width. -/
@[expose] noncomputable def rule (k : ℕ) : RepairRule n k := ruleWith (cutoff k)

/-- Transport the guarantee from the enumeration used for probability calculations
to any enumeration of the same multiset, matching occurrences bijectively. -/
theorem good_of_bag (hb : SizeBounds n k ρ)
    (hx : Satisfies (drawFormula (indexed S)) (kept S z) y)
    (hg : S ∈ regularSet n k D ρ η)
    (he : ((exceptionalClauses S z y).card : ℝ) ≤ ρ ^ 4 * n)
    (hs : SmallSets (drawFormula (indexed S)) (kept S z) y k ρ)
    (d : FormulaDraw n k m) (hd : bag d = S) (hw : 2 * (W.card : ℝ) ≤ ρ ^ 2 * n) :
    ∃ U a, repair (cutoff k) (drawFormula d) (maskAt d z) y W = some (U, a) ∧
      IsGoodRepair (drawFormula (indexed S)) (kept S z) y W U a ρ := by
  have h : bag d = bag (indexed S) := hd.trans (bag_indexed S).symm
  have hl : m = S.toList.length := by
    obtain ⟨i, _⟩ := embedding_of_bag_le h.le
    obtain ⟨j, _⟩ := embedding_of_bag_le h.ge
    simpa using le_antisymm (Fintype.card_le_of_embedding i) (Fintype.card_le_of_embedding j)
  subst m
  obtain ⟨i, hi⟩ := embedding_of_bag_le h.le
  let e := Equiv.ofBijective i (Finite.injective_iff_bijective.mp i.injective)
  have hd' : drawFormula d = drawFormula (indexed S) ∘ e := by
    funext j
    exact congrArg drawClause (hi j)
  have hm : maskAt d z = (kept S z).preimage e e.injective.injOn := by
    ext j
    simp [maskAt, kept, hi, e]
  rw [hd', hm]
  have hg' : FormulaRegular (drawFormula (indexed S)) k D ρ η := hg
  obtain ⟨U, a, hr, hu⟩ := repair_good hb ((satisfies_reindex e).mpr hx)
    (fun j ↦ (mem_powersetCard.mp (indexed S (e j)).1.property).2)
    (formulaRegular_reindex e hg') (hs.reindex e) (by rw [exceptional_reindex]; exact he) hw
  exact ⟨U, a, hr, isGoodRepair_of_size (isRepair_reindex e hu.isRepair) hb.hp hb.hr hu.size⟩

theorem repairs_of_small (hb : SizeBounds n k ρ)
    (hx : Satisfies (drawFormula (indexed S)) (kept S z) y)
    (hg : S ∈ regularSet n k D ρ η)
    (he : ((exceptionalClauses S z y).card : ℝ) ≤ ρ ^ 4 * n)
    (hs : SmallSets (drawFormula (indexed S)) (kept S z) y k ρ) :
    Repairs (rule k) ρ S z y := by
  exact fun _ hw ↦ good_of_bag hb hx hg he hs (canonicalList S).get (bag_canonical S) hw

/-- Count marks on the retagged multiset using the original occurrence indices. -/
theorem view_count (a z y : Assignment n) (S : Multiset (RandomClause n k))
    (P : RandomClause n k → Prop) [DecidablePred P] :
    (view a z y S).countP P =
      (univ.filter fun i ↦ P (retag a z y (indexed S i))).card := by
  rw [← countP_bag P (fun i ↦ retag a z y (indexed S i)), ← view_bag, bag_indexed]

/-- Lemma 7.11(ii) uses exactly the forced variables of the retained formula. -/
theorem view_forced (a z y : Assignment n) (S : Multiset (RandomClause n k))
    (B : Finset (Fin n)) :
    (forcedIn (drawFormula (indexed S)) (kept S z) y B).card =
      (forcedIn (drawFormula (indexed (view a z y S))) (kept (view a z y S) a) a B).card := by
  rw [card_forcedIn a, view_count]
  congr 1
  ext i
  unfold forcedIn forcing kept
  rw [mem_filter, mem_filter, mem_filter, mem_filter]
  simp only [mem_univ, true_and, drawFormula, forcesIn, Forces, sat_retag]
  split
  · rename_i h
    simp only [h, true_and]
    constructor
    · rintro ⟨h1, hs⟩
      obtain ⟨v, hv⟩ := card_eq_one.mp h1
      exact ⟨v, singleton_subset_iff.mp (hv ▸ hs), hv⟩
    · rintro ⟨v, hv, he⟩
      rw [he]
      exact ⟨card_singleton _, singleton_subset_iff.mpr hv⟩
  · rename_i h
    simp [h]

/-- The sum of the link scores counts all occurrences, including repeats. -/
theorem link_sum_bag (z : Assignment n) (B : Finset (Fin n)) (d : FormulaDraw n k m) :
    ((bag d).map (linkScore z B)).sum = ∑ i, linkScore z B (d i) := by
  let f : Multiset (RandomClause n k) →+ ℝ :=
    { toFun := fun S ↦ (S.map (linkScore z B)).sum
      map_zero' := by simp
      map_add' := by simp }
  change f (∑ j, {d j}) = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ ↦ Multiset.sum_singleton _

private theorem link_hits {B : Finset (Fin n)} {A : Finset (Fin m)} {j : Fin m}
    (h : j ∈ links F x A B) : (sat (F j) x).card + 1 ≤ (B ∩ (F j).vars).card := by
  obtain ⟨_, hs, v, hv, hv', hvf⟩ := mem_filter.mp h
  have hn : v ∉ sat (F j) x := fun ht ↦ hvf (mem_sat.mp ht).2
  rw [← card_insert_of_notMem hn]
  exact card_le_card (insert_subset (mem_inter.mpr ⟨hv, hv'⟩)
    (fun _ hi ↦ mem_inter.mpr ⟨hs hi, (mem_sat.mp hi).1⟩))

private theorem score_at (a z y : Assignment n) (S : Multiset (RandomClause n k))
    (B : Finset (Fin n)) (i : Fin S.toList.length) :
    let G := drawFormula (indexed S)
    (if i ∈ links G y (forcing G (kept S z) y) B then (1 : ℝ) else 0) +
      2 * (if i ∈ links G y (multi G y) B then (1 : ℝ) else 0) ≤
        linkScore a B (retag a z y (indexed S i)) := by
  let G := drawFormula (indexed S)
  dsimp only
  split
  · rename_i hf
    obtain ⟨h0, hs, _⟩ := mem_filter.mp hf
    obtain ⟨hi, h1⟩ := mem_filter.mp h0
    have hh := link_hits hf
    rw [h1] at hh
    have hn : i ∉ links G y (multi G y) B := by
      intro hm
      have h2 := (mem_filter.mp (mem_filter.mp hm).1).2
      exact (by decide : ¬ 2 ≤ 1) (h1 ▸ h2)
    simp only [drawFormula] at hs h1 hh
    rw [ite_eq_right hn, linkScore, vars_retag, sat_retag, ite_eq_left (mem_filter.mp hi).2,
      ite_eq_left hs, ite_eq_left h1, ite_eq_left hh]
    norm_num
  · split
    · rename_i hm
      obtain ⟨h0, hs, _⟩ := mem_filter.mp hm
      have h2 := (mem_filter.mp h0).2
      have hh : 3 ≤ (B ∩ (G i).vars).card :=
        le_trans (Nat.succ_le_succ h2) (link_hits hm)
      simp only [G, drawFormula] at hs h2 hh
      rw [linkScore, vars_retag, sat_retag]
      split
      · have hne : (sat (drawClause (indexed S i)) y).card ≠ 1 := by omega
        norm_num [hs, hne, hh]
      · norm_num [hh]
    · rw [mul_zero, add_zero]
      exact linkScore_nonneg _ _ _

/-- Counting omitted clauses solely by their scopes permits arbitrary endpoint signs. -/
theorem view_links (a z y : Assignment n) (S : Multiset (RandomClause n k))
    (B : Finset (Fin n)) :
    let G := drawFormula (indexed S)
    ((links G y (forcing G (kept S z) y) B).card : ℝ) +
      2 * (links G y (multi G y) B).card ≤
        ((view a z y S).map (linkScore a B)).sum := by
  have h := sum_le_sum (s := univ) fun i _ ↦ score_at a z y S B i
  have he := link_sum_bag a B (fun i ↦ retag a z y (indexed S i))
  rw [← view_bag, bag_indexed] at he
  rw [he]
  simp only [sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter] at h
  exact h

end

end

end Papers.arxiv_2611_05981.LocalRepair
