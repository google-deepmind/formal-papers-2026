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

public import Papers.arxiv_2611_05981.LoosePlan

/-!
# Bounded exploration in child-first order
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {d e f : Plan n m} {R : Index n m} {b q : ℕ}

theorem vars_base (m : ℕ) (v : Fin n) : (base m v).vars = {v} := by
  simp [base, Plan.vars]

theorem vars_push (d : Plan n m) (u : Fin n) (c : Fin m) :
    (d.push u c).vars = insert u d.vars := by
  simp [Plan.vars, Plan.push]

theorem vars_graft (d : Plan n m) (c : Fin m) (e : Plan n m) :
    (d.graft c e).vars = e.vars ∪ d.vars := by
  simp [Plan.vars, Plan.graft]

theorem script_push (s : Script F x d.flips d.jobs)
    (h : pending F x (build F) d = some (p, c)) (hu : u ∈ (F c).vars \ d.vars) :
    Script F x (d.push u c).flips (d.push u c).jobs := by
  obtain ⟨hp, hc, hf⟩ := pending_some h
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hu
  have hs : Disjoint [u].toFinset d.flips.toFinset := by simpa [Plan.vars] using hn
  simpa [Plan.push] using (Script.start F x u).join s hs hc (List.mem_singleton.mpr rfl)
    (List.mem_toFinset.mp hp) hf hi

/-- Always branch on the children of the least outstanding occurrence.
A plan is returned only after every forcing occurrence is covered. -/
@[expose] def grow (F : Formula n m) (x : Assignment n) (R : Index n m) :
    ℕ → Plan n m → List (Plan n m)
  | 0, d => if (pending F x R d).isNone then [d] else []
  | b + 1, d =>
    match pending F x R d with
    | none => [d]
    | some (_, c) =>
      ((F c).vars \ d.vars).sort.flatMap fun u ↦ grow F x R b (d.push u c)

theorem grow_done (h : pending F x R d = none) (b : ℕ) :
    grow F x R b d = [d] := by
  cases b <;> simp [grow, h]

theorem grow_sound (s : Script F x d.flips d.jobs) (he : e ∈ grow F x (build F) b d) :
    Script F x e.flips e.jobs ∧ d.vars ⊆ e.vars ∧ forcing F x e.vars ⊆ e.jobs ∧
      e.vars.card ≤ d.vars.card + b := by
  induction b generalizing d with
  | zero =>
    cases h : pending F x (build F) d with
    | none =>
      rw [grow_done h, List.mem_singleton] at he
      subst e
      exact ⟨s, Subset.refl _, pending_none h, le_rfl⟩
    | some z => simp [grow, h] at he
  | succ b ih =>
    cases h : pending F x (build F) d with
    | none =>
      rw [grow_done h, List.mem_singleton] at he
      subst e
      exact ⟨s, Subset.refl _, pending_none h, Nat.le_add_right _ _⟩
    | some z =>
      obtain ⟨p, c⟩ := z
      simp only [grow, h, List.mem_flatMap, mem_sort] at he
      obtain ⟨u, hu, he⟩ := he
      obtain ⟨hs, ht, hf, hl⟩ := ih (script_push s h hu) he
      rw [vars_push] at ht hl
      rw [card_insert_of_notMem (mem_sdiff.mp hu).2] at hl
      exact ⟨hs, (subset_insert _ _).trans ht, hf, by omega⟩

end

end

end Papers.arxiv_2611_05981.Looseness
