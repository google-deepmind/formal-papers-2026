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

public import Papers.arxiv_2611_05981.LooseSelection

/-!
# The flip list at each successful extension
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {d e f : Plan n m} {R : Index n m} {b q : ℕ}

/-- The inductive facts needed to use a completed list as a path. -/
structure Ready (F : Formula n m) (x : Assignment n) (v : Fin n) (b t : ℕ)
    (d : Plan n m) : Prop where
  script : Script F x d.flips d.jobs
  root : v ∈ d.vars
  clean : total F d.vars < d.vars.card
  size : d.vars.card ≤ 1 + t * max 1 b

theorem total_single (F : Formula n m) (v : Fin n) : total F {v} = 0 := by
  unfold total tally surplus
  apply sum_eq_zero
  intro i _
  apply Nat.sub_eq_zero_of_le
  exact (card_le_card inter_subset_right).trans_eq (card_singleton v)

theorem Ready.start (F : Formula n m) (x : Assignment n) (v : Fin n) (b : ℕ) :
    Ready F x v b 0 (base m v) := by
  exact ⟨Script.start F x v, by simp [vars_base], by simp [vars_base, total_single],
    by simp [vars_base]⟩

theorem Ready.advance (h : Ready F x v b t d) (he : pending F x (build F) d = some (p, c))
    (ha : extend F x (build F) b d c = some f) : Ready F x v b (t + 1) f := by
  obtain ⟨hp, hc, hf⟩ := pending_some he
  unfold extend at ha
  cases ho : full F x (build F) b d.vars c with
  | some e =>
    rw [ho] at ha
    obtain rfl := (Option.some.inj ha).symm
    obtain ⟨hs, ⟨hd, hl⟩, _, hw, u, hu, hi⟩ := full_spec ho
    refine ⟨hs.join h.script hd hc hu (List.mem_toFinset.mp hp) hf hi, ?_, ?_, ?_⟩
    · rw [vars_graft]
      exact mem_union_right _ h.root
    · rw [vars_graft, union_comm]
      exact hl
    · rw [vars_graft, card_union_of_disjoint hd, Nat.succ_mul]
      have := h.size
      omega
  | none =>
    simp only [ho, Option.map_eq_some_iff] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨hi, hd, hl⟩ := leaf_spec hu
    have hn := disjoint_singleton_left.mp hd
    refine ⟨script_push h.script he (mem_sdiff.mpr ⟨hi, hn⟩), ?_, ?_, ?_⟩
    · rw [vars_push]
      exact mem_insert_of_mem h.root
    · rw [vars_push, ← singleton_union, union_comm]
      exact hl
    · rw [vars_push, card_insert_of_notMem hn, Nat.succ_mul]
      have := h.size
      omega

theorem Border.advance (h : Border k v t d.flips d.jobs T)
    (he : pending F x (build F) d = some (p, c))
    (s : Ready F x v (LocalRepair.cutoff k) t d) (r : Room k F x d.vars c) :
    ∃ e, extend F x (build F) (LocalRepair.cutoff k) d c = some e ∧
      ∃ T : ForcingTree F univ x, Border k v (t + 1) e.flips e.jobs T := by
  obtain ⟨hp, hc, hf⟩ := pending_some he
  have ha := s.script.openAt s.clean hp hc hf
  unfold extend
  cases ho : Looseness.full F x (build F) (LocalRepair.cutoff k) d.vars c with
  | some e =>
    exact ⟨_, rfl, T, h.full hc hp hf (full_spec ho).2.2.1⟩
  | none =>
    obtain ⟨u, hu⟩ := leaf_exists r ha
    simp only [hu, Option.map_some]
    obtain ⟨hi, hd, _⟩ := leaf_spec hu
    exact ⟨_, rfl, h.leaf hc hp hf hi (disjoint_singleton_left.mp hd) (full_none r ha ho)⟩

end

end

end Papers.arxiv_2611_05981.Looseness
