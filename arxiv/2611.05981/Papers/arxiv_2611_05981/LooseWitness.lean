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

public import Papers.arxiv_2611_05981.LooseExplore
public import Papers.arxiv_2611_05981.ObstructionPrefix

/-!
# Every small complete forcing tree occurs in the exploration
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {d e f : Plan n m} {R : Index n m} {b q : ℕ}

/-- A partial traversal of a prescribed forcing tree. -/
structure Trace (T : ForcingTree F univ x) (d : Plan n m) : Prop where
  jobs : d.jobs ⊆ T.clauses
  vars : d.vars = insert T.root (d.jobs.image T.child)

theorem Trace.sub (h : Trace T d) : d.vars ⊆ T.vars := by
  rw [h.vars]
  refine insert_subset T.root_mem ?_
  intro u hu
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hu
  exact T.child_mem c (h.jobs hc)

theorem Trace.done (h : Trace T d) (he : pending F x (build F) d = none) :
    d.vars = T.vars := by
  apply eq_of_subset_of_card_le h.sub
  by_contra! hs
  obtain ⟨i, hi, hp, hn⟩ := Obstruction.boundary T (h.vars.symm ▸ mem_insert_self _ _) hs
  have hj := pending_none he (mem_forcing.mpr ⟨_, hp, T.forces i hi⟩)
  rw [h.vars] at hn
  exact hn (mem_insert_of_mem (mem_image_of_mem _ hj))

theorem Trace.step (h : Trace T d) (ht : T.Complete)
    (he : pending F x (build F) d = some (p, c)) :
    T.child c ∈ (F c).vars \ d.vars ∧ Trace T (d.push (T.child c) c) ∧
      (d.push (T.child c) c).vars.card = d.vars.card + 1 := by
  obtain ⟨hp, hn, hf⟩ := pending_some he
  have hc := ht p (h.sub hp) c (mem_univ _) hf
  have hu : T.child c ∉ d.vars := by
    rw [h.vars]
    intro ha
    rcases mem_insert.mp ha with ha | ha
    · exact no_root hc ha
    obtain ⟨i, hi, heq⟩ := mem_image.mp ha
    exact hn (child_inj T (h.jobs hi) hc heq ▸ hi)
  refine ⟨mem_sdiff.mpr ⟨T.incident c hc, hu⟩, ⟨insert_subset hc h.jobs, ?_⟩, ?_⟩
  · rw [vars_push, h.vars]
    simp only [Plan.push, image_insert, insert_comm (T.child c) T.root]
  · rw [vars_push, card_insert_of_notMem hu]

theorem Trace.find (h : Trace T d) (ht : T.Complete)
    (hs : T.vars.card ≤ d.vars.card + b) :
    ∃ e ∈ grow F x (build F) b d, e.vars = T.vars := by
  induction b generalizing d with
  | zero =>
    cases he : pending F x (build F) d with
    | none => exact ⟨d, by simp [grow_done he], h.done he⟩
    | some z =>
      obtain ⟨p, c⟩ := z
      obtain ⟨_, hd, ha⟩ := h.step ht he
      have hh := card_le_card hd.sub
      omega
  | succ b ih =>
    cases he : pending F x (build F) d with
    | none => exact ⟨d, by simp [grow_done he], h.done he⟩
    | some z =>
      obtain ⟨p, c⟩ := z
      obtain ⟨hu, hd, ha⟩ := h.step ht he
      obtain ⟨e, hm, hv⟩ := ih hd (by omega)
      refine ⟨e, ?_, hv⟩
      simp only [grow, he, List.mem_flatMap, mem_sort]
      exact ⟨_, hu, hm⟩

theorem grow_complete (ht : T.Complete) (hs : T.vars.card ≤ b) :
    ∃ e ∈ grow F x (build F) (b - 1) (base m T.root), e.vars = T.vars := by
  have h : Trace T (base m T.root) :=
    ⟨empty_subset _, by simp [base, Plan.vars]⟩
  apply h.find ht
  rw [vars_base, card_singleton]
  omega

end

end

end Papers.arxiv_2611_05981.Looseness
