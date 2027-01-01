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

public import Papers.arxiv_2611_05981.WitnessRead

/-!
# Exceptional incidences and the two pools of violations
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}
  {a : Fin j}

theorem unmarked_of_heavy (hs : S ⊆ W) (hc : Heavy x W c) (L : Finset (Fin n)) :
    ¬((∃ i, externally x W c i) ∨ ∃ i, link x W S L c i) := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · apply mem_compl.mp i.property
    apply hc.1
    rw [show sat (drawClause c) x = {i.val} from hi]
    exact mem_singleton_self _
  · have hcard := card_erase_add_one (mem_inter.mpr ⟨force_in hi.1, hs i.1.property⟩)
    rw [hi.2, card_singleton] at hcard
    have := hc.2
    omega

theorem heavy_le_factor (hs : S ⊆ W) (hc : Heavy x W c) (L : Finset (Fin n))
    (T : ℝ) (ht : 0 ≤ τ) :
    exp (2 * T * ((drawClause c).vars ∩ W).card) ≤ factor x W S L T τ c := by
  rw [factor, ite_eq_right (unmarked_of_heavy hs hc L), idle, extra, ite_eq_left hc]
  exact le_add_of_nonneg_left (add_nonneg (ite_nonneg le_rfl (ite_nonneg ht zero_le_one))
    (ite_nonneg ht le_rfl))

theorem forced_inside (hu : unforced (drawFormula d) x = U)
    (ho : ¬∃ i, externally x (U ∪ S) (d a) i) (hf : Forces (drawClause (d a)) x v) :
    v ∈ S := by
  have hu' : v ∉ U := by
    rw [← hu]
    exact fun hv ↦ mem_unforced.mp hv a hf
  by_contra hn
  exact ho ⟨⟨v, mem_compl.mpr (fun hv ↦ (mem_union.mp hv).elim hu' hn)⟩, hf⟩

theorem forced_pool (hu : unforced (drawFormula d) x = U)
    (he : ¬∃ i, link x (U ∪ S) S (S ∪ R) (d a) i)
    (hc : ¬ Heavy x (U ∪ S) (d a)) (hf : Forces (drawClause (d a)) x v) (hv : v ∈ S) :
    a ∈ forcingPool (drawFormula d) x S R := by
  have hv' : v ∈ U ∪ S := mem_union_right _ hv
  have hcard := card_erase_add_one (mem_inter.mpr ⟨force_in hf, hv'⟩)
  have hl : ((drawClause (d a)).vars ∩ (U ∪ S)).card < 3 := by
    by_contra! hn
    apply hc
    exact ⟨by rw [hf]; exact singleton_subset_iff.mpr hv', hn⟩
  refine mem_filter.mpr ⟨mem_univ _, v, hv, hf, ?_⟩
  simp only [partners, hu, drawFormula]
  rcases (show (((drawClause (d a)).vars ∩ (U ∪ S)).erase v).card ≤ 1 by omega).eq_or_lt
      with h | h
  · obtain ⟨w, hw⟩ := card_eq_one.mp h
    have hn : w ∉ S ∪ R := fun hm ↦ he ⟨(⟨v, hv⟩, ⟨w, hm⟩), hf, hw⟩
    have hm := (mem_inter.mp (mem_erase.mp (eq_singleton_iff_unique_mem.mp hw).1).2).2
    exact Or.inr ⟨w, mem_sdiff.mpr
      ⟨(mem_union.mp hm).resolve_right (fun h ↦ hn (mem_union_left _ h)),
        fun h ↦ hn (mem_union_right _ h)⟩, hw⟩
  · exact Or.inl (card_eq_zero.mp (by omega))

/-- Multiplying by τ once per clause of either pool charges at most the energy. -/
@[expose] def billed (F : Formula n j) (x : Assignment n) (S R : Finset (Fin n)) :=
  forcingPool F x S R ∪ pairPool F x S R

theorem ordinary_factor (hu : unforced (drawFormula d) x = U)
    (hc : ¬Heavy x (U ∪ S) (d a)) (T : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    (if a ∈ billed (drawFormula d) x S R then τ else 1) ≤
      factor x (U ∪ S) S (S ∪ R) T τ (d a) := by
  have hb : (if a ∈ billed (drawFormula d) x S R then τ else 1) ≤ 1 := by
    split <;> first | exact ht' | exact le_rfl
  generalize hcost : (if a ∈ billed (drawFormula d) x S R then τ else 1) = t at hb ⊢
  rw [factor]
  split
  · exact hb
  next hn =>
    have he := extra_nonneg x (U ∪ S) T (d a)
    rw [idle]
    apply le_add_of_le_of_nonneg _ he
    split
    · next hp =>
        obtain ⟨v, _, hf⟩ := hp
        have hv := forced_inside hu (not_or.mp hn).1 hf
        have ha : a ∈ billed (drawFormula d) x S R :=
          mem_union_left _ (forced_pool hu (not_or.mp hn).2 hc hf hv)
        rw [← hcost, ite_eq_left ha, ite_eq_left (show points x S (d a) from ⟨v, hv, hf⟩), zero_add]
    · apply le_add_of_le_of_nonneg _ (ite_nonneg ht le_rfl)
      split
      · next hp =>
          have ha : a ∈ billed (drawFormula d) x S R := by
            refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
            rw [hu]
            exact hp
          rw [← hcost, ite_eq_left ha]
      · exact hb

open scoped Classical in
theorem contribution_le_factor (hu : unforced (drawFormula d) x = U)
    (S R : Finset (Fin n)) (T : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (a : Fin j) :
    (if a ∈ billed (drawFormula d) x S R then τ else 1) *
      (if Exceptional (drawFormula d) x S a then
        exp (2 * T * ((drawClause (d a)).vars ∩ (U ∪ S)).card) else 1) ≤
          factor x (U ∪ S) S (S ∪ R) T τ (d a) := by
  have hx : Exceptional (drawFormula d) x S a ↔ Heavy x (U ∪ S) (d a) := by
    rw [Exceptional, hu]
    rfl
  split_ifs with hm he he
  · exact (mul_le_of_le_one_left (exp_pos _).le ht').trans
      (heavy_le_factor subset_union_right (hx.mp he) _ _ ht)
  · simpa only [ite_eq_left hm, mul_one] using
      ordinary_factor (R := R) hu (mt hx.mpr he) T ht ht'
  · rw [one_mul]
    exact heavy_le_factor subset_union_right (hx.mp he) _ _ ht
  · simpa only [ite_eq_right hm, one_mul] using
      ordinary_factor (R := R) hu (mt hx.mpr he) T ht ht'

end

end

end Papers.arxiv_2611_05981.Witness
