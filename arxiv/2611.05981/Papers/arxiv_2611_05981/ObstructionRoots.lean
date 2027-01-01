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

public import Papers.arxiv_2611_05981.ObstructionResample
public import Papers.arxiv_2611_05981.SupportIndexed

/-!
# Obstructed trees and a common supply of roots under replacement
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

/-- A variable with a small complete forcing tree in the whole formula. -/
@[expose] def small (k : ℕ) (F : Formula n m) (x : Assignment n) (u : Fin n) : Prop :=
  ∃ T : ForcingTree F univ x, T.root = u ∧ T.Complete ∧ (T.vars.card : ℝ) ≤ log k ^ 6

open scoped Classical in
/-- The eligible false children of a clause. -/
@[expose] def candidates (k : ℕ) (F : Formula n m) (x : Assignment n) (c : Clause n) :=
  c.vars.filter fun u ↦ x u ≠ c.sign u ∧ small k F x u

/-- An obstructed clause has fewer than the required number of eligible children. -/
@[expose] def obstructed (k : ℕ) (F : Formula n m) (x : Assignment n) (c : Clause n) : Prop :=
  ((candidates k F x c).card : ℝ) < 1024 * log k ^ 6

open scoped Classical in
/-- Indexed occurrences forcing some variable in the given set. -/
@[expose] def forcing (F : Formula n m) (x : Assignment n) (U : Finset (Fin n)) :=
  univ.filter fun i ↦ supported U x (F i)

/-- The event defining the solution set ℬ in Lemma 3.5. -/
@[expose] def bad (k t : ℕ) (v : Fin n) (F : Formula n m) (x : Assignment n) : Prop :=
  ∃ T : ForcingTree F univ x, T.root = v ∧
    (∀ j ∈ T.clauses, obstructed k F x (F j)) ∧ t ≤ (forcing F x T.vars).card

theorem restore {a b : FormulaDraw n k m}
    (T : ForcingTree (drawFormula (replace K d b)) Kᶜ x)
    (hc : T.Complete) (hs : (T.vars.card : ℝ) ≤ log k ^ 6) (hd : Disjoint T.vars U)
    (hp : ∀ j ∈ K, supported U x (drawClause (a j))) :
    small k (drawFormula (replace K d a)) x T.root := by
  have he (j) (hj : j ∈ Kᶜ) :
      drawFormula (replace K d a) j = drawFormula (replace K d b) j := by
    simp only [drawFormula, replace_out (mem_compl.mp hj)]
  let W : ForcingTree (drawFormula (replace K d a)) univ x :=
    { vars := T.vars
      clauses := T.clauses
      root := T.root
      parent := T.parent
      child := T.child
      level := T.level
      root_mem := T.root_mem
      level_root := T.level_root
      clauses_sub := subset_univ _
      parent_mem := T.parent_mem
      child_mem := T.child_mem
      forces := fun j hj ↦ by rw [he j (T.clauses_sub hj)]; exact T.forces j hj
      incident := fun j hj ↦ by rw [he j (T.clauses_sub hj)]; exact T.incident j hj
      level_child := T.level_child
      incoming := T.incoming }
  refine ⟨W, rfl, ?_, hs⟩
  intro u hu j _ hf
  by_cases hj : j ∈ K
  · obtain ⟨w, hw, hfw⟩ := hp j hj
    rw [drawFormula, replace_in hj] at hf
    have heq : u = w := singleton_injective (hf.symm.trans hfw)
    exact (disjoint_left.mp hd hu (heq.symm ▸ hw)).elim
  · rw [he j (mem_compl.mpr hj)] at hf
    exact hc u hu j (mem_compl.mpr hj) hf

theorem common_roots {b : FormulaDraw n k m}
    (h : PoissonSupport.Avoids k (drawFormula (replace K d b)) x)
    (hs : (U.card : ℝ) ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊))) :
    ∃ A : Finset (Fin n), (n : ℝ) / 2 ≤ A.card ∧ Disjoint A U ∧
      ∀ a : FormulaDraw n k m, (∀ j ∈ K, supported U x (drawClause (a j))) →
        ∀ u ∈ A, small k (drawFormula (replace K d a)) x u := by
  obtain ⟨A, ha, hr⟩ := h Kᶜ U hs
  refine ⟨A, ha, disjoint_left.mpr ?_, ?_⟩
  · intro u hu
    obtain ⟨T, rfl, _, _, hd⟩ := hr u hu
    exact disjoint_left.mp hd T.root_mem
  · intro a hp u hu
    obtain ⟨T, rfl, hc, hsize, hd⟩ := hr u hu
    exact restore T hc hsize hd hp

theorem hits_lt {A : Finset (Fin n)} {F : Formula n m} {c : Clause n}
    (hd : Disjoint A U) (ha : ∀ u ∈ A, small k F x u)
    (hs : supported U x c) (ho : obstructed k F x c) :
    ((c.vars ∩ A).card : ℝ) < 1024 * log k ^ 6 := by
  classical
  obtain ⟨u, hu, hf⟩ := hs
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) ho
  intro w hw
  obtain ⟨hwc, hwa⟩ := mem_inter.mp hw
  refine mem_filter.mpr ⟨hwc, ?_, ha w hwa⟩
  intro he
  have ht := mem_sat.mpr (show w ∈ c.vars ∧ x w = c.sign w from ⟨hwc, he⟩)
  rw [show sat c x = {u} from hf] at ht
  exact disjoint_left.mp hd hwa ((mem_singleton.mp ht).symm ▸ hu)

end

end

end Papers.arxiv_2611_05981.Obstruction
