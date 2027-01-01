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

public import Papers.arxiv_2611_05981.RepairState

/-!
# The terminal assignment of Algorithm 3

At a matched variable the unique matching clause determines the literal
value. At an unmatched variable we flip exactly when its tree was retained.
The resulting representatives give the path property of Definition 7.3.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)}
    {x : Assignment n} {W : Finset (Fin n)} {s : State F I x}

/-- At termination flip the retained trees and satisfy the matched pairs. -/
@[expose] def target (s : State F I x) : Assignment n := fun v ↦
  if v ∈ s.M.variables then
    decide (∃ j ∈ s.J, v ∈ s.M.pairs j ∧ (F j).sign v = true)
  else if v ∈ s.trees then !x v else x v

/-- Every matched variable takes the sign prescribed by its unique clause. -/
theorem target_pair {j : Fin m} (hj : j ∈ s.J) : s.M.pairs j ⊆ sat (F j) (target s) := by
  intro v hv
  have hm : v ∈ s.M.variables := mem_biUnion.mpr ⟨j, hj, hv⟩
  refine mem_sat.mpr ⟨s.M.within j hj hv, ?_⟩
  rw [target, ite_eq_left hm]
  cases he : (F j).sign v with
  | true => exact decide_eq_true ⟨j, hj, hv, he⟩
  | false =>
    apply decide_eq_false
    rintro ⟨i, hi, hvi, htrue⟩
    have hji := s.M.unique j hj i hi v hv hvi
    subst i
    simp [he] at htrue

private noncomputable def terminalReps (s : State F I x) (j : Fin m) : Finset (Fin n) :=
  if j ∈ s.J then s.M.pairs j
  else if hj : j ∈ s.assigned then {(mem_biUnion.mp hj).choose.rep j} else ∅

private theorem mem_terminalReps {j : Fin m} {v : Fin n} (hv : v ∈ terminalReps s j) :
    (j ∈ s.J ∧ v ∈ s.M.pairs j) ∨ ∃ p ∈ s.forest, j ∈ p.jobs ∧ v = p.rep j := by
  unfold terminalReps at hv
  split at hv
  next hj => exact Or.inl ⟨hj, hv⟩
  next =>
    split at hv
    next hj =>
      have hp := (mem_biUnion.mp hj).choose_spec
      exact Or.inr ⟨_, hp.1, hp.2, mem_singleton.mp hv⟩
    next => simp at hv

private theorem terminalReps_covered (j : Fin m) (hj : j ∈ s.assigned ∨ j ∈ s.J) :
    (terminalReps s j).Nonempty := by
  unfold terminalReps
  split
  next hp =>
    rw [← card_pos, s.M.size j hp]
    decide
  next hp =>
    rw [dite_eq_left (hj.resolve_right hp)]
    exact singleton_nonempty _

private theorem terminalReps_singleton {j : Fin m} {v : Fin n} (hv : terminalReps s j = {v}) :
    ∃ p ∈ s.forest, j ∈ p.jobs ∧ v = p.rep j := by
  have hv' : v ∈ terminalReps s j := hv.symm ▸ mem_singleton_self _
  rcases mem_terminalReps hv' with ⟨hj, _⟩ | h
  · rw [terminalReps, ite_eq_left hj] at hv
    have he := s.M.size j hj
    rw [hv, card_singleton] at he
    contradiction
  · exact h

private theorem rep_in_trees {p : Piece F I x} {j : Fin m}
    (hp : p ∈ s.forest) (hj : j ∈ p.jobs) : p.rep j ∈ s.trees :=
  mem_biUnion.mpr ⟨p, hp, p.rep_mem hj⟩

/-- No surviving tree variable is changed by the matching operation. -/
theorem Valid.target_tree (h : Valid s W k) {v : Fin n} (hv : v ∈ s.trees) :
    target s v = !x v := by
  have hn : v ∉ s.M.variables := disjoint_left.mp h.separate hv
  rw [target, ite_eq_right hn, ite_eq_left hv]

/-- Both operations constructing the target leave every outside variable unchanged. -/
theorem Valid.target_agrees (h : Valid s W k) : AgreesOutside s.U (target s) x := by
  refine agreesOutside_iff.mpr fun v hv ↦ ?_
  have hm : v ∉ s.M.variables := fun hm ↦ hv (h.matched hm)
  have ht : v ∉ s.trees := fun ht ↦ hv (h.trees ht)
  rw [target, ite_eq_right hm, ite_eq_right ht]

private theorem terminalReps_true (h : Valid s W k) (j : Fin m) :
    terminalReps s j ⊆ sat (F j) (target s) := by
  intro v hv
  rcases mem_terminalReps hv with ⟨hj, hm⟩ | ⟨p, hp, hj, rfl⟩
  · exact target_pair hj hm
  · refine mem_sat.mpr ⟨p.rep_incident hj, ?_⟩
    rw [h.target_tree (rep_in_trees hp hj)]
    have flip : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
    exact flip _ _ (p.rep_false hj)

private theorem terminalReps_unique (h : Valid s W k) (i j : Fin m) (v : Fin n)
    (hi : v ∈ terminalReps s i) (hj : v ∈ terminalReps s j) : i = j := by
  rcases mem_terminalReps hi with ⟨hmi, hvi⟩ | ⟨p, hp, hi', hei⟩ <;>
    rcases mem_terminalReps hj with ⟨hmj, hvj⟩ | ⟨q, hq, hj', hej⟩
  · exact s.M.unique i hmi j hmj v hvi hvj
  · subst v
    exact (disjoint_left.mp h.separate (rep_in_trees hq hj')
      (mem_biUnion.mpr ⟨i, hmi, hvi⟩)).elim
  · subst v
    exact (disjoint_left.mp h.separate (rep_in_trees hp hi')
      (mem_biUnion.mpr ⟨j, hmj, hvj⟩)).elim
  · have he := hei.symm.trans hej
    have hpq : p = q := by
      by_contra hne
      exact disjoint_left.mp (h.disjoint_vars p hp q hq hne) (p.rep_mem hi')
        (he.symm ▸ q.rep_mem hj')
    subst q
    exact p.rep_unique hi' hj' he

/-- Every terminal state satisfying the invariants of Algorithm 3 supplies
an allocation and hence shortest paths from the solutions of all subformulas. -/
theorem Valid.repair (h : Valid s W k) (hx : Satisfies F I x)
    (hd : ∀ j, sat (F j) x ⊆ s.U → j ∈ s.assigned ∨ j ∈ s.J) :
    IsRepair F I x W s.U (target s) := by
  obtain ⟨rank, hr⟩ := h.order
  refine RepairAllocation.isRepair
    ⟨s.trees, rank, terminalReps s, h.target_agrees, ?_,
      (fun j hj ↦ terminalReps_covered j (hd j hj)), terminalReps_true h,
      terminalReps_unique h, ?_⟩ hx h.start
  · intro v hv
    rw [h.target_tree hv]
    simp
  · intro j w hj
    obtain ⟨p, hp, hj', rfl⟩ := terminalReps_singleton hj
    exact ⟨rep_in_trees hp hj', hr p hp j hj'⟩

end

end Papers.arxiv_2611_05981.LocalRepair
