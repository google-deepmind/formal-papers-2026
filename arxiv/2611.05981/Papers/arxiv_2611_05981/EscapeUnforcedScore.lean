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

public import Papers.arxiv_2611_05981.EscapeWitnessScore

/-!
# A radius-one test for a legal single flip

At a satisfying assignment a variable can be flipped precisely when no
clause forces it. All such clauses are active, so reading the active
incident occurrences suffices, including at roots of high degree.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset

variable {n k m : ℕ}

/-- Indicator that no occurrence forces the given variable. -/
@[expose] noncomputable def unforcedScore : Scores n k := fun S z i ↦
  if ∃ c ∈ S, Forces (drawClause c) z i then 0 else 1

private theorem forced_incident (d : FormulaDraw n k m) (I : Finset (Fin m))
    (z : Assignment n) (i : Fin n) :
    (∃ c ∈ alive (∑ j ∈ I, {d j}) z, Forces (drawClause c) z i) ↔
      ∃ j ∈ incidentClauses (drawFormula d) (I.filter fun j ↦ active z (d j)) i,
        Forces (drawClause (d j)) z i := by
  constructor
  · rintro ⟨c, hc, hf⟩
    obtain ⟨j, hj, he⟩ := Multiset.mem_sum.mp (Multiset.mem_filter.mp hc).1
    obtain rfl := Multiset.mem_singleton.mp he
    have hs : sat (drawClause (d j)) z = {i} := hf
    have hi : i ∈ sat (drawClause (d j)) z := hs.symm ▸ mem_singleton_self _
    exact ⟨j, mem_filter.mpr ⟨mem_filter.mpr ⟨hj, by simp [active, hs]⟩, (mem_sat.mp hi).1⟩, hf⟩
  · rintro ⟨j, hj, hf⟩
    obtain ⟨hj, ha⟩ := mem_filter.mp (mem_filter.mp hj).1
    exact ⟨d j, Multiset.mem_filter.mpr ⟨Multiset.mem_sum.mpr
      ⟨j, hj, Multiset.mem_singleton_self _⟩, card_pos.mp ha.1⟩, hf⟩

theorem unforced_marked : MarkedScore 1 (unforcedScore (n := n) (k := k)) := by
  constructor
  · intro S z i
    unfold unforcedScore
    split <;> simp
  · intro m d z
    right
    refine ⟨rfl, ?_⟩
    intro I J i h
    exact if_congr ((forced_incident d I z i).trans (by rw [h, ← forced_incident])) rfl rfl

theorem isolated_le_unforced (S : Multiset (RandomClause n k)) (z : Assignment n) (i : Fin n) :
    isolated S z i ≤ unforcedScore S z i := by
  unfold unforcedScore
  split
  · next h =>
    obtain ⟨c, hc, hf⟩ := h
    have hs : sat (drawClause c) z = {i} := hf
    have hi : i ∈ sat (drawClause c) z := hs.symm ▸ mem_singleton_self _
    exact (ite_eq_left ⟨c, hc, by simp [active, hs], (mem_sat.mp hi).1⟩).le
  · exact (isolated_marked.unit S z i).2

end

end Papers.arxiv_2611_05981.Escape
