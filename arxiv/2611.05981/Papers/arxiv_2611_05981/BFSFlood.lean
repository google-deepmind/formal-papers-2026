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

public import Papers.arxiv_2611_05981.BFSSweep

/-!
# A counted traversal with a shared visited bitmap
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder A] [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}
  {z : Queue A} {g : B → List A}

/-- Reverse breadth-first search. A scan pays for each active row and each
incoming arc, including duplicate hits. Earlier queues are retained by links. -/
@[expose] def flood (g : B → List A) (I : Finset A) (f : A → B) (z : Queue A) :
    ℕ → Queue A × ℕ
  | 0 => (z, 1)
  | d + 1 =>
    let (y, t) := flood g I f z d
    let w := arcs g I f y.now
    let r := collect y.seen w
    (⟨r.1, r.2, y.history⟩, t + 8 + 6 * y.now.length + 10 * w.length)

omit [LinearOrder B] in
theorem flood_succ (d : ℕ) :
    (flood g I f z (d + 1)).1 = advance g I f (flood g I f z d).1 := rfl

theorem sweep_flood (hr : I ⊆ l.toFinset) (hi : Set.InjOn f ↑I) (E : A → Finset B)
    (U : Finset B) (d : ℕ) :
    Sweep E I f U l d (flood (table E l) I f (start E U l) d).1 := by
  induction d with
  | zero => exact Sweep.init ..
  | succ d ih => exact ih.succ hr hi

/-- Run the search from a list l containing the matched copies and the
requested extra copy. The table of incoming arcs is built just once. -/
@[expose] def shortest (E : A → Finset B) (I : Finset A) (f : A → B) (l : List A)
    (a : A) :=
  let U := I.image f
  let g := table E l
  let z := flood g I f (start E U l) I.card
  route E I f U z.1.history a

theorem shortest_eq (hr : I ⊆ l.toFinset) (hi : Set.InjOn f ↑I) (ha : a ∈ l)
    (E : A → Finset B) : shortest E I f l a = firstPath E I f a :=
  (sweep_flood hr hi E _ _).reads.correct (List.mem_toFinset.mpr ha)

/-- All queues combined list precisely the visited vertices, without
duplicates. This is used for the linear time bound. -/
structure Distinct (z : Queue A) : Prop where
  seen : ∀ a, a ∈ z.history.flatten ↔ a ∈ z.seen
  nodup : z.history.flatten.Nodup

theorem Distinct.start (hl : l.Nodup) (E : A → Finset B) (U : Finset B) :
    Distinct (RepairBFS.start E U l) := by
  constructor
  · simp [Queue.history, RepairBFS.start]
  · simpa only [Queue.history, RepairBFS.start, List.flatten_cons, List.flatten_nil,
      List.append_nil] using hl.filter fun a ↦ decide (E a \ U).Nonempty

omit [LinearOrder B] in
theorem Distinct.next (h : Distinct z) (g : B → List A) (I : Finset A) (f : A → B) :
    Distinct (advance g I f z) := by
  constructor
  · intro a
    change a ∈ (advance g I f z).now ++ z.history.flatten ↔ _
    simp only [List.mem_append, h.seen, advance, seen_collect, queued]
    tauto
  · refine List.nodup_append.mpr ⟨collect_nodup _ _, h.nodup, ?_⟩
    rintro a ha _ hb rfl
    exact (queued.mp ha).2 ((h.seen _).mp hb)

omit [LinearOrder B] in
theorem Distinct.flood (h : Distinct z) (g : B → List A) (I : Finset A) (f : A → B)
    (d : ℕ) : Distinct (RepairBFS.flood g I f z d).1 := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.next ..

end

end

end Papers.arxiv_2611_05981.RepairBFS
