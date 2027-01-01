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

public import Papers.arxiv_2611_05981.RepairInvariant
public import Papers.arxiv_2611_05981.RepairRemoval
public import Papers.arxiv_2611_05981.RepairAugment
public import Papers.arxiv_2611_05981.RepairTarget

/-!
# The repair loop and its transition rules

Correctness is independent of which available tree the search selects.
The pair branch performs two shortest path augmentations.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

variable {s t : State F I x}

/-- Tree search at the selected clause. -/
abbrev Search (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :=
  State F I x → Fin m → Option (Piece F I x)

/-- Soundness and completeness of the tree search. -/
structure Searches (k : ℕ) (f : Search F I x) : Prop where
  sound : ∀ s j p, f s j = some p → Fits s k j p
  complete : ∀ s j, (∃ p, Fits s k j p) → ∃ p, f s j = some p

/-- The first eligible occurrence in the supplied order. -/
@[expose] def first (s : State F I x) : Option (Fin m) :=
  let A := univ.filter fun j ↦ sat (F j) x ⊆ s.U ∧ j ∉ s.assigned ∧ j ∉ s.J
  if h : A.Nonempty then some (A.min' h) else none

/-- No more assignments are needed. -/
@[expose] def Done (s : State F I x) : Prop :=
  ∀ j, sat (F j) x ⊆ s.U → j ∈ s.assigned ∨ j ∈ s.J

theorem first_none (h : first s = none) : Done s := by
  intro j hj
  by_contra ha
  push Not at ha
  unfold first at h
  dsimp only at h
  split at h
  · contradiction
  next he => exact he ⟨j, mem_filter.mpr ⟨mem_univ _, hj, ha⟩⟩

theorem first_some {j : Fin m} (h : first s = some j) : s.pending j := by
  unfold first at h
  dsimp only at h
  split at h
  next he =>
    obtain rfl := Option.some.inj h
    exact (mem_filter.mp (min'_mem _ he)).2
  · contradiction

/-- Insert without an equality test on trees. The fallback branch is
unreachable for a valid tree selection. -/
@[expose] def put (s : State F I x) (p : Piece F I x) : State F I x :=
  if hp : p.tree.root ∉ s.trees then
    ⟨s.U ∪ p.tree.vars, s.forest.cons p (fun h ↦ hp (mem_biUnion.mpr
      ⟨p, h, p.tree.root_mem⟩)), s.J, s.M⟩
  else s

theorem put_eq (h : Valid s W k) {p : Piece F I x} {j : Fin m} (hf : Fits s k j p) :
    put s p = attach s p := by
  classical
  have hp : p.tree.root ∉ s.trees :=
    fun hr ↦ disjoint_left.mp hf.2.2 p.tree.root_mem (h.trees hr)
  simp [put, hp, attach, cons_eq_insert]

/-- A left value terminates the loop, with its bit indicating success.
A right value supplies the next state. -/
abbrev Action (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :=
  Bool ⊕ State F I x

/-- A step of Algorithm 3, using the tree search before attempting a matching. -/
@[expose] def step (f : Search F I x) (s : State F I x) : Action F I x :=
  match first s with
  | none => .inl true
  | some j =>
    match f s j with
    | some p => .inr (put s p)
    | none =>
      match s.M.augment j with
      | some N => .inr (rematch s j N)
      | none => .inl false

/-- The two possible successful transitions including the side conditions
needed in the deterministic size argument. -/
inductive Move (k : ℕ) (s : State F I x) : State F I x → Prop where
  | tree {j : Fin m} {p : Piece F I x} (hj : s.pending j) (hf : Fits s k j p) :
      Move k s (attach s p)
  | pair {j : Fin m} {N : PairMatching F (insert j s.J)} (hj : s.pending j)
      (hn : ¬∃ p, Fits s k j p) (he : s.M.variables ⊆ N.variables) :
      Move k s (rematch s j N)

/-- The only genuine failure is an unmatchable enlargement at a clause
where no available tree exists. -/
@[expose] def Blocked (s : State F I x) (k : ℕ) : Prop :=
  ∃ j, s.pending j ∧ (¬∃ p, Fits s k j p) ∧ ¬Nonempty (PairMatching F (insert j s.J))

variable {f : Search F I x}

theorem step_spec (hf : Searches k f) (h : Valid s W k) :
    match step f s with
    | .inl true => Done s
    | .inl false => Blocked s k
    | .inr u => Move k s u := by
  unfold step
  cases hj : first s with
  | none => exact first_none hj
  | some j =>
    have hp := first_some hj
    simp only
    cases ht : f s j with
    | some p =>
      have hfit := hf.sound s j p ht
      simp only [put_eq h hfit]
      exact Move.tree hp hfit
    | none =>
      have hn : ¬∃ p, Fits s k j p := by
        intro hex
        obtain ⟨p, hq⟩ := hf.complete s j hex
        rw [ht] at hq
        contradiction
      simp only
      cases he : s.M.augment j with
      | some N => exact Move.pair hp hn (s.M.augment_subset j he)
      | none =>
        refine ⟨j, hp, hn, ?_⟩
        intro hex
        obtain ⟨N, hN⟩ := s.M.augment_success j hp.2.2 hex
        rw [he] at hN
        contradiction

theorem Move.valid (hm : Move k s t) (h : Valid s W k) : Valid t W k := by
  cases hm with
  | tree hj hf => exact h.attach hj hf
  | pair hj _ _ => exact h.rematch hj _

/-- One tree consumes at least one new variable. A matching step adds one
clause, even though the number of retained trees may drop. -/
theorem Move.strict (hm : Move k s t) :
    s.U.card + s.J.card < t.U.card + t.J.card := by
  cases hm with
  | tree hj hf => exact Nat.add_lt_add_right (attach_strict hf) _
  | @pair j N hj _ _ =>
    have h : s.U.card ≤ (s.U ∪ N.variables).card := card_le_card subset_union_left
    simp only [rematch, card_insert_of_notMem hj.2.2]
    omega

theorem state_bound (s : State F I x) : s.U.card + s.J.card ≤ n + n / 2 := by
  have h := s.M.card_variables
  have ht := card_le_univ s.M.variables
  have hu := card_le_univ s.U
  rw [Fintype.card_fin] at ht hu
  omega

/-- A bounded implementation. The zero branch cannot be reached starting
with more inspections than the remaining potential. -/
@[expose] def loop (f : Search F I x) : ℕ → State F I x → Option (State F I x)
  | 0, _ => none
  | a + 1, s =>
    match step f s with
    | .inl true => some s
    | .inl false => none
    | .inr t => loop f a t

/-- Every execution finishes at a completed state or a real matching
obstruction. No bound on the clause count is needed. -/
theorem loop_spec (hf : Searches k f) (h : Valid s W k) {a : ℕ}
    (ha : n + n / 2 < s.U.card + s.J.card + a) :
    ∃ u, Relation.ReflTransGen (Move k) s u ∧ Valid u W k ∧
      ((loop f a s = some u ∧ Done u) ∨ (loop f a s = none ∧ Blocked u k)) := by
  induction a generalizing s with
  | zero =>
    have := state_bound s
    omega
  | succ a ih =>
    have hs := step_spec hf h
    rw [loop]
    cases he : step f s with
    | inl b =>
      rw [he] at hs
      cases b
      · exact ⟨s, .refl, h, Or.inr ⟨rfl, hs⟩⟩
      · exact ⟨s, .refl, h, Or.inl ⟨rfl, hs⟩⟩
    | inr u =>
      rw [he] at hs
      have hm : Move k s u := hs
      have := hm.strict
      obtain ⟨v, hv, hv', hout⟩ := ih (hm.valid h) (by omega)
      exact ⟨v, .head hm hv, hv', hout⟩

/-- Run the repair loop, then set the target from the surviving assignments. -/
@[expose] def run (f : Search F I x) (W : Finset (Fin n)) :
    Option (Finset (Fin n) × Assignment n) :=
  (loop f (n + n / 2 + 1) (initial F I x W)).map fun s ↦ (s.U, target s)

/-- The deterministic correctness assertion of Lemma 7.4 for any complete
tree search. A successful call produces a repair for every subformula. -/
theorem run_correct (hf : Searches k f) (hx : Satisfies F I x)
    {U : Finset (Fin n)} {y : Assignment n} (hr : run f W = some (U, y)) :
    IsRepair F I x W U y := by
  obtain ⟨u, _, hv, hu⟩ := loop_spec hf (valid_initial (W := W)) (a := n + n / 2 + 1) (by omega)
  rcases hu with ⟨he, hd⟩ | ⟨he, _⟩
  · rw [run, he, Option.map_some] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact hv.repair hx hd
  · simp [run, he] at hr

end

end

end Papers.arxiv_2611_05981.LocalRepair
