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

public import Papers.arxiv_2611_05981.LooseAdvance

/-!
# Deterministic exploration with a bound on the number of attachments
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {d e f : Plan n m} {R : Index n m} {b q : ℕ}

/-- At each step process one occurrence or finish with the current list.
The last comparison permits success exactly at the cutoff. -/
@[expose] def explore (F : Formula n m) (x : Assignment n) (R : Index n m) (b : ℕ) :
    ℕ → Plan n m → Option (Plan n m)
  | 0, d => if (pending F x R d).isNone then some d else none
  | q + 1, d =>
    match pending F x R d with
    | none => some d
    | some (_, c) => (extend F x R b d c).bind (explore F x R b q)

theorem explore_done (h : pending F x R d = none) (b q : ℕ) :
    explore F x R b q d = some d := by
  cases q <;> simp [explore, h]

theorem Ready.finished (h : Ready F x v b t d) (he : pending F x (build F) d = none)
    (hx : Satisfies F univ x) (q : ℕ) :
    d.flips.length ≤ 1 + (t + q) * max 1 b ∧
      ∃ y, SatisfyingPath F univ x y d.flips ∧ y v ≠ x v := by
  have hs := h.script
  refine ⟨?_, hs.path h.clean (pending_none he) hx (List.mem_toFinset.mp h.root)⟩
  rw [← List.toFinset_card_of_nodup hs.nodup]
  exact h.size.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right t q)) 1)

theorem Ready.correct (h : Ready F x v b t d) (hx : Satisfies F univ x)
    (he : explore F x (build F) b q d = some e) :
    e.flips.length ≤ 1 + (t + q) * max 1 b ∧
      ∃ y, SatisfyingPath F univ x y e.flips ∧ y v ≠ x v := by
  induction q generalizing t d with
  | zero =>
    cases hp : pending F x (build F) d with
    | none =>
      rw [explore_done hp, Option.some.injEq] at he
      exact he ▸ h.finished hp hx 0
    | some z => simp [explore, hp] at he
  | succ q ih =>
    cases hp : pending F x (build F) d with
    | none =>
      rw [explore_done hp, Option.some.injEq] at he
      exact he ▸ h.finished hp hx (q + 1)
    | some z =>
      obtain ⟨p, c⟩ := z
      simp only [explore, hp, Option.bind_eq_some_iff] at he
      obtain ⟨f, ha, hf⟩ := he
      rw [show t + (q + 1) = t + 1 + q by omega]
      exact ih (h.advance hp ha) hf

/-- Deterministic hypotheses for finding a path within a given budget.
The occurrence width and the size bound hold uniformly in the input solution. -/
structure Good (k : ℕ) (F : Formula n m) (x : Assignment n) (v : Fin n) (q : ℕ) : Prop where
  scale : Scale k
  width : ∀ c, (F c).vars.card = k
  size : 1 + (q : ℝ) * log k ^ 6 + k * log k ^ 6 ≤ sizeLimit n k
  safe : ¬unsafeSet k F x
  unblocked : ¬bad k (q + 1) v F x

theorem Good.room (h : Good k F x v q) (s : Ready F x v (LocalRepair.cutoff k) t d)
    (ht : t ≤ q) (c : Fin m) : Room k F x d.vars c := by
  refine ⟨h.scale, h.width c, ?_, h.safe⟩
  have hb : (max 1 (LocalRepair.cutoff k) : ℕ) ≤ LocalRepair.cutoff k := by
    refine max_le ((LocalRepair.cutoff_spec k 1).mpr ?_) le_rfl
    simpa only [Nat.cast_one] using min_size h.scale
  have hs : (d.vars.card : ℝ) ≤ 1 + (q : ℝ) * log k ^ 6 := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr s.size
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hh
    exact hh.trans (by gcongr; exact (LocalRepair.cutoff_spec k _).mp hb)
  exact (add_le_add_left hs _).trans h.size

theorem Good.finish (h : Good k F x v (t + q))
    (s : Ready F x v (LocalRepair.cutoff k) t d)
    (ht : Border k v t d.flips d.jobs T) :
    ∃ e, explore F x (build F) (LocalRepair.cutoff k) q d = some e := by
  induction q generalizing t d T with
  | zero =>
    cases hp : pending F x (build F) d with
    | none => exact ⟨_, explore_done hp _ _⟩
    | some z =>
      obtain ⟨p, c⟩ := z
      obtain ⟨hp, hc, hf⟩ := pending_some hp
      exact (h.unblocked (ht.bad hc hp hf)).elim
  | succ q ih =>
    cases hp : pending F x (build F) d with
    | none => exact ⟨_, explore_done hp _ _⟩
    | some z =>
      obtain ⟨p, c⟩ := z
      obtain ⟨f, ha, T', ht'⟩ := ht.advance hp s (h.room s (Nat.le_add_right _ _) _)
      rw [show t + (q + 1) = t + 1 + q by omega] at h
      obtain ⟨e, he⟩ := ih h (s.advance hp ha) ht'
      exact ⟨e, by simpa only [explore, hp, ha, Option.bind_some] using he⟩

end

end

end Papers.arxiv_2611_05981.Looseness
