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

public import Papers.arxiv_2611_05981.TreeCountSigns

/-!
# Blocking and neutral clauses after the reveal test
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {l : Labels (F j) v d} {m₀ : Fin d → Message} {i : Fin d}

theorem effect_closed {s : Shape d} (h : ¬∃ i, Transmits s m₀ i) :
    effect s m₀ = if s = (true, ∅) then none else some 0 := by
  by_cases he : ∃ i, live m₀ = {i}
  · obtain ⟨i, hi⟩ := he
    have hn : ¬s.2 ⊆ {i} := fun hs ↦ h ⟨i, hi, hs⟩
    have h₀ : s ≠ (true, ∅) := by rintro rfl; exact hn (empty_subset _)
    have h₁ (b) : s ≠ (b, {i}) := by rintro rfl; exact hn Subset.rfl
    rw [effect_single hi, special, ite_eq_right h₀, ite_eq_right (h₁ true),
      ite_eq_right (h₁ false), ite_eq_right h₀]
  exact effect_other he s

theorem ChildRecords.closed (h : ChildRecords F I o t r v x R j l m₀)
    (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hj : j ∈ branches F I o r v)
    (hn : ¬∃ i, Transmits (shape (F j) x v l) m₀ i) :
    children F I o t r v j ⊆ run x (tests F I o t r v) R := by
  intro w hw
  rw [tests_at_clause ha ht hv hj w hw, clause_rule_eq]
  split
  · exact mem_union_right _ hw
  · rename_i hc
    rw [h.possible_card hx] at hc
    obtain ⟨u, hu, hw⟩ := mem_biUnion.mp hw
    obtain ⟨i, rfl⟩ := labels_cover l hu
    exact mem_union_left _ (h.pin (i := i) (fun he ↦ hn ⟨i, transmits_of_small he
      (lt_of_not_ge hc)⟩) hw)

theorem ChildRecords.no_jump (h : ChildRecords F I o t r v x R j l m₀)
    (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hj : j ∈ branches F I o r v)
    (hn : ¬∃ i, Transmits (shape (F j) x v l) m₀ i) :
    EffectAt F I o t r v x (run x (tests F I o t r v) R) j (effect (shape (F j) x v l) m₀) := by
  have hc := h.closed ha ht hv hx hj hn
  rw [effect_closed hn]
  split
  · rename_i he
    have hs : (shape (F j) x v l).2 = ∅ := congrArg Prod.snd he
    refine .block (shape_empty hx hj hs) ?_
    intro u hu
    obtain ⟨i, rfl⟩ := labels_cover l hu
    refine ⟨hc (mem_biUnion.mpr ⟨_, hu, self_below _ _ _ _ _ _⟩), fun hh ↦ ?_⟩
    have hi : i ∈ (shape (F j) x v l).2 := shape_mem.mpr hh
    rw [hs] at hi
    exact notMem_empty _ hi
  · rename_i he
    have hs : (shape (F j) x v l).2 ≠ ∅ := by
      intro hh
      have hp := shape_empty hx hj hh
      exact he (Prod.ext (by simp [shape, hp]) hh)
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hs
    exact .neutral hc ⟨_, (l i).property, shape_mem.mp hi⟩

end

end

end Papers.arxiv_2611_05981.Reveal
