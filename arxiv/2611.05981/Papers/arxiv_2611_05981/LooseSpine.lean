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

public import Papers.arxiv_2611_05981.LoosePath

/-!
# The subtree of variables attached without complete branches
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {w a b : List (Fin n)}

theorem add_leaf (T : ForcingTree F univ x) (hp : p ∈ T.vars) (hc : c ∉ T.clauses)
    (hf : Forces (F c) x p) (hu : u ∈ (F c).vars) (hn : u ∉ T.vars) :
    ∃ R : ForcingTree F univ x, R.root = T.root ∧ R.vars = insert u T.vars ∧
      R.clauses = insert c T.clauses := by
  let pa (i : Fin m) := if i = c then p else T.parent i
  let ch (i : Fin m) := if i = c then u else T.child i
  let level (v : Fin n) := if v = u then T.level p + 1 else T.level v
  have hpa (i) (hi : i ∈ T.clauses) : pa i = T.parent i :=
    ite_eq_right fun he : i = c ↦ hc (he ▸ hi)
  have hch (i) (hi : i ∈ T.clauses) : ch i = T.child i :=
    ite_eq_right fun he : i = c ↦ hc (he ▸ hi)
  have hl (v) (hv : v ∈ T.vars) : level v = T.level v :=
    ite_eq_right fun he : v = u ↦ hn (he ▸ hv)
  have hin (v) (hv : v ∈ insert u T.vars) (hne : v ≠ T.root) :
      ∃! i, i ∈ insert c T.clauses ∧ ch i = v := by
    rcases mem_insert.mp hv with rfl | hv
    · refine ⟨c, ⟨mem_insert_self _ _, ite_eq_left rfl⟩, fun i hi ↦ ?_⟩
      rcases mem_insert.mp hi.1 with h | h
      · exact h
      · exact (hn (((hch i h).symm.trans hi.2) ▸ T.child_mem i h)).elim
    · obtain ⟨i, ⟨hi, he⟩, hu'⟩ := T.incoming v hv hne
      refine ⟨i, ⟨mem_insert_of_mem hi, (hch i hi).trans he⟩, fun j hj ↦ ?_⟩
      rcases mem_insert.mp hj.1 with rfl | h
      · have he' : u = v := (show ch j = u from ite_eq_left rfl).symm.trans hj.2
        exact (hn (he'.symm ▸ hv)).elim
      · exact hu' j ⟨h, (hch j h).symm.trans hj.2⟩
  let R : ForcingTree F univ x :=
    { vars := insert u T.vars
      clauses := insert c T.clauses
      root := T.root
      parent := pa
      child := ch
      level := level
      root_mem := mem_insert_of_mem T.root_mem
      level_root := (hl _ T.root_mem).trans T.level_root
      clauses_sub := subset_univ _
      parent_mem := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_insert_of_mem (by simpa [pa] using hp)
        · rw [hpa i hi]
          exact mem_insert_of_mem (T.parent_mem i hi)
      child_mem := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp [ch]
        · rw [hch i hi]
          exact mem_insert_of_mem (T.child_mem i hi)
      forces := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simpa [pa] using hf
        · rw [hpa i hi]
          exact T.forces i hi
      incident := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simpa [ch] using hu
        · rw [hch i hi]
          exact T.incident i hi
      level_child := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp only [ch, pa, ite_true, hl p hp]
          simp [level]
        · rw [hch i hi, hpa i hi, hl _ (T.parent_mem i hi), hl _ (T.child_mem i hi)]
          exact T.level_child i hi
      incoming := hin }
  exact ⟨R, rfl, rfl, rfl⟩

end

end

end Papers.arxiv_2611_05981.Looseness
