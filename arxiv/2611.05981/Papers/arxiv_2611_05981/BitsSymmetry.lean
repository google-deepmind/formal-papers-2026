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

public import Papers.arxiv_2611_05981.BitsRank

/-!
# Uniform scopes and update coordinates on tie-free keys
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

noncomputable section

open Finset

variable {n k m t r : ℕ}

/-- Keys for which no index tie-break is consulted. -/
@[expose] def distinct (n r : ℕ) : Finset (Keys n r) := by
  classical
  exact univ.filter Function.Injective

theorem mem_distinct {q : Keys n r} : q ∈ distinct n r ↔ Function.Injective q := by
  classical
  simp [distinct]

theorem priority_compare {q : Keys n r} (hq : Function.Injective q) (i j : Fin n) :
    priority q i < priority q j ↔ List.ofFn (q i) < List.ofFn (q j) := by
  rw [priority, priority, Prod.Lex.toLex_lt_toLex]
  by_cases he : i = j <;> simp [hq.eq_iff, he]

theorem rank_perm {q : Keys n r} (hq : Function.Injective q) (e : Equiv.Perm (Fin n)) (i) :
    rank (q ∘ e) i = rank q (e i) := by
  have h (a : Fin n) : priority (q ∘ e) a < priority (q ∘ e) i ↔
      priority q (e a) < priority q (e i) := by
    rw [priority_compare (hq.comp e.injective), priority_compare hq]
    rfl
  apply Fin.ext
  change #{a | priority (q ∘ e) a < priority (q ∘ e) i} =
    #{b | priority q b < priority q (e i)}
  refine card_bij (fun a _ ↦ e a)
    (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, (h a).mp (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ he ↦ e.injective he) ?_
  intro b hb
  obtain ⟨a, rfl⟩ := e.surjective b
  exact ⟨a, mem_filter.mpr ⟨mem_univ _, (h a).mpr (mem_filter.mp hb).2⟩, rfl⟩

theorem pick_perm (hk : k ≤ n) {q : Keys n r} (hq : Function.Injective q)
    (e : Equiv.Perm (Fin n)) (i) :
    i ∈ (pick hk (q ∘ e)).val ↔ e i ∈ (pick hk q).val := by
  rw [pick_mem, rank_perm hq, pick_mem]

theorem swap_scopes (s t : Scope n k) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, e i ∈ s.val ↔ i ∈ t.val := by
  have hs : Fintype.card ↥t.val = Fintype.card ↥s.val := by
    rw [Fintype.card_coe, Fintype.card_coe, (mem_powersetCard.mp s.property).2,
      (mem_powersetCard.mp t.property).2]
  let f := Fintype.equivOfCardEq hs
  have ht : Fintype.card {i // i ∉ t.val} = Fintype.card {i // i ∉ s.val} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hs]
  let g := Fintype.equivOfCardEq ht
  refine ⟨Equiv.subtypeCongr f g, fun i ↦ ?_⟩
  by_cases hi : i ∈ t.val
  · exact iff_of_true (by
      simpa only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl] using (f ⟨i, hi⟩).property) hi
  · exact iff_of_false (by
      simpa only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr] using (g ⟨i, hi⟩).property) hi

theorem balanced_scope (hk : k ≤ n) (r : ℕ) : Balanced (distinct n r) (pick hk) := by
  intro s t
  obtain ⟨e, he⟩ := swap_scopes s t
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl _), fun q hq hh ↦ ?_⟩
  have hi := mem_distinct.mp hq
  refine ⟨mem_distinct.mpr (hi.comp e.injective), Subtype.ext ?_⟩
  change (pick hk (q ∘ e)).val = t.val
  ext i
  rw [pick_perm hk hi, hh, he]

theorem balanced_coordinate (hn : 0 < n) (r : ℕ) :
    Balanced (distinct n r) (chooseOne hn) := by
  intro i j
  let e := Equiv.swap i j
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl _), fun q hq hh ↦ ?_⟩
  have hi := mem_distinct.mp hq
  refine ⟨mem_distinct.mpr (hi.comp e.injective), ?_⟩
  have ht := (pick_perm (k := 1) hn hi e j).mpr (by rw [pick_one, hh]; simp [e])
  rw [pick_one, mem_singleton] at ht
  exact ht.symm

end

end

end Papers.arxiv_2611_05981.FairBits
