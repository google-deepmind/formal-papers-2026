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

public import Papers.arxiv_2611_05981.EscapeTail

/-!
# The isolated-root score

A variable receives score one precisely when it occurs in no clause with
one or two true literals. A radius-one truncated ball distinguishes this
case from both a nontrivial neighborhood and a discarded ball.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset

variable {n k m : ℕ}

/-- The indicator that no active clause uses the root variable. -/
@[expose] noncomputable def isolated : Scores n k := fun S z i ↦
  if ∃ c ∈ S, active z c ∧ i ∈ (drawClause c).vars then 0 else 1

theorem isolated_empty (z : Assignment n) (i : Fin n) : isolated (k := k) 0 z i = 1 := by
  simp [isolated]

private theorem isolated_ball (F : Formula n m) (J : Finset (Fin m)) (D : ℕ) (i : Fin n)
    (h : incidentClauses F J i = ∅) :
    truncatedBall F J 1 D i = ({i}, ∅) := by
  have hb : factorBall F J 1 i = ({i}, ∅) := by
    simp [factorBall, variableBall, coVariables, h]
  have ht : LocallyTreeStructured F J 1 D i := by
    unfold LocallyTreeStructured
    rw [hb]
    constructor
    · have he : (restrictedFactorGraph F ∅ {i}).leviGraph = ⊥ := by
        apply SimpleGraph.eq_bot_iff_forall_not_adj.mpr
        intro a b
        cases a <;> cases b
        · simp
        · exact fun ha ↦ notMem_empty _ (restrictedFactorGraph_adj.mp ha).1
        · exact fun ha ↦ notMem_empty _ (restrictedFactorGraph_adj.mp ha.symm).1
        · simp
      exact he.symm ▸ SimpleGraph.isAcyclic_bot
    · simp [h]
  rw [truncatedBall, ite_eq_left ht, hb]

private theorem isolated_read (F : Formula n m) (J : Finset (Fin m)) (D : ℕ) (i : Fin n) :
    (i ∈ (truncatedBall F J 1 D i).1 ∧ (truncatedBall F J 1 D i).2 = ∅) ↔
      incidentClauses F J i = ∅ := by
  constructor
  · unfold truncatedBall
    split
    · simp [factorBall, variableBall]
    · simp
  · intro h
    simp [isolated_ball F J D i h]

private theorem active_incident (d : FormulaDraw n k m) (I : Finset (Fin m))
    (z : Assignment n) (i : Fin n) :
    (∃ c ∈ alive (∑ j ∈ I, {d j}) z, active z c ∧ i ∈ (drawClause c).vars) ↔
      (incidentClauses (drawFormula d) (I.filter fun j ↦ active z (d j)) i).Nonempty := by
  constructor
  · rintro ⟨c, hc, ha, hi⟩
    obtain ⟨j, hj, he⟩ := Multiset.mem_sum.mp (Multiset.mem_filter.mp hc).1
    obtain rfl := Multiset.mem_singleton.mp he
    exact ⟨j, mem_filter.mpr ⟨mem_filter.mpr ⟨hj, ha⟩, hi⟩⟩
  · rintro ⟨j, hj⟩
    obtain ⟨hj, hi⟩ := mem_filter.mp hj
    obtain ⟨hj, ha⟩ := mem_filter.mp hj
    exact ⟨d j, Multiset.mem_filter.mpr ⟨Multiset.mem_sum.mpr
      ⟨j, hj, Multiset.mem_singleton_self _⟩, card_pos.mp ha.1⟩, ha, hi⟩

/-- Isolation can be read from the truncated marked ball at radius one,
including when the formula contains repeated occurrences. -/
theorem isolated_marked : MarkedScore 1 (isolated (n := n) (k := k)) := by
  constructor
  · intro S z i
    unfold isolated
    split <;> simp
  intro m d z
  left
  refine ⟨fun i B ↦ if i ∈ B.1 ∧ B.2 = ∅ then 1 else 0, ?_, ?_⟩
  · intro i B
    dsimp only
    split <;> simp
  · intro I i
    simp only [isolated, active_incident, isolated_read, nonempty_iff_ne_empty, ne_eq, ite_not]

end

end Papers.arxiv_2611_05981.Escape
