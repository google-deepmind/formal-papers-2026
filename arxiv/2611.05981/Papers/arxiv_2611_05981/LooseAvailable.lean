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

public import Papers.arxiv_2611_05981.LooseCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence of a permissible attachment at every outstanding clause
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}

/-- A tree consisting of a single root, without any claim of completeness. -/
@[expose] def seed (F : Formula n m) (x : Assignment n) (v : Fin n) : ForcingTree F univ x :=
  { vars := {v}
    clauses := ∅
    root := v
    level := fun _ ↦ 0
    parent := fun _ ↦ v
    child := fun _ ↦ v
    root_mem := mem_singleton_self _
    level_root := rfl
    clauses_sub := empty_subset _
    parent_mem := by simp
    child_mem := by simp
    forces := by simp
    incident := by simp
    level_child := by simp
    incoming := by simp }

theorem min_size (h : Scale k) : 1 ≤ log k ^ 6 :=
  one_le_pow₀ (by linarith only [h.hl])

/-- A successful full branch including the designated false child. -/
structure Available (k : ℕ) (U : Finset (Fin n)) (c : Fin m)
    (T : ForcingTree F univ x) : Prop where
  complete : T.Complete
  size : (T.vars.card : ℝ) ≤ log k ^ 6
  incident : T.root ∈ (F c).vars
  false_root : x T.root ≠ (F c).sign T.root
  fits : Looseness.fits F U T.vars

/-- Size and typicality hypotheses used at one step. -/
structure Room (k : ℕ) (F : Formula n m) (x : Assignment n) (U : Finset (Fin n))
    (c : Fin m) : Prop where
  scale : Scale k
  width : (F c).vars.card = k
  size : (U.card : ℝ) + k * log k ^ 6 ≤ sizeLimit n k
  safe : ¬unsafeSet k F x

theorem Room.few (r : Room k F x U c) (h : OpenAt F x U c p)
    (ha : A ⊆ (F c).vars) (hr : ∀ u ∈ A, rejected k F x U u) :
    (A.card : ℝ) < 1024 * log k ^ 6 := by
  obtain ⟨S, hs⟩ := h.charge ha hr
  have hh : (A.card : ℝ) ≤ k := Nat.cast_le.mpr ((card_le_card ha).trans_eq r.width)
  have hl : (S.card : ℝ) ≤ sizeLimit n k :=
    hs.size.trans ((add_le_add_right (mul_le_mul_of_nonneg_right hh (by positivity))
      _).trans r.size)
  have he : A.card ≤ ((F c).vars ∩ S).card := card_le_card (subset_inter ha hs.seen)
  have hp := card_pos.mpr (show S.Nonempty from ⟨_, hs.old h.parent⟩)
  have hc : S.card - 1 + threshold k > total F S :=
    lt_of_not_ge fun hd ↦ r.safe ⟨S, hl, hp, by have := hs.span; omega, hd⟩
  have ha' : A.card ≤ 2 * threshold k + 1 := by have := hs.charge; omega
  have ht : (threshold k : ℝ) < 256 * log k ^ 6 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have ha'' := (Nat.cast_le (α := ℝ)).mpr ha'
  push_cast at ha''
  linarith only [ha'', ht, min_size r.scale]

theorem Room.full (r : Room k F x U c) (h : OpenAt F x U c p)
    (ho : ¬obstructed k F x (F c)) :
    ∃ T : ForcingTree F univ x, Available k U c T := by
  classical
  by_contra he
  refine ho (r.few h (A := Obstruction.candidates k F x (F c)) (filter_subset _ _) ?_)
  intro u hu
  obtain ⟨hi, hf, T, rfl, hc, hs⟩ := mem_filter.mp hu
  exact ⟨T, rfl, hs, fun ha ↦ he ⟨T, hc, hs, hi, hf, ha⟩⟩

theorem Room.leaf (r : Room k F x U c) (h : OpenAt F x U c p) :
    ∃ u ∈ (F c).vars, x u ≠ (F c).sign u ∧ fits F U {u} := by
  by_contra he
  have hp : p ∈ (F c).vars := (mem_sat.mp (show p ∈ sat (F c) x from
    h.forces.symm ▸ mem_singleton_self _)).1
  have hr (u) (hu : u ∈ (F c).vars.erase p) : rejected k F x U u := by
    obtain ⟨hn, hi⟩ := mem_erase.mp hu
    have hf : x u ≠ (F c).sign u := by
      intro ha
      have ht := mem_sat.mpr (show u ∈ (F c).vars ∧ x u = (F c).sign u from ⟨hi, ha⟩)
      rw [show sat (F c) x = {p} from h.forces] at ht
      exact hn (mem_singleton.mp ht)
    exact ⟨seed F x u, rfl, by simpa [seed] using min_size r.scale,
      fun ha ↦ he ⟨u, hi, hf, ha⟩⟩
  have ht := r.few h (erase_subset _ _) hr
  have hd := congrArg (Nat.cast (R := ℝ)) (show ((F c).vars.erase p).card + 1 = k from
    (card_erase_add_one hp).trans r.width)
  rw [Nat.cast_add, Nat.cast_one] at hd
  linarith only [ht, hd, r.scale.roots, min_size r.scale]

end

end

end Papers.arxiv_2611_05981.Looseness
