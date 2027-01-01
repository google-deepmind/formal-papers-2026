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

public import Papers.arxiv_2611_05981.BFSTable

/-!
# A queue with duplicate suppression by a visited bitmap
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A : Type*} [LinearOrder A] {a : A} {S : Finset A} {l : List A}

/-- Scan a list of incoming arcs, recording each newly reached vertex once.
The first component is a bitmap and the second is the queue for the next round. -/
@[expose] def collect : Finset A → List A → Finset A × List A
  | S, [] => (S, [])
  | S, a :: l =>
    if a ∈ S then collect S l
    else
      let z := collect (insert a S) l
      (z.1, a :: z.2)

theorem seen_collect : a ∈ (collect S l).1 ↔ a ∈ S ∨ a ∈ l := by
  induction l generalizing S with
  | nil => simp [collect]
  | cons u l ih =>
    rw [collect]
    split
    next h =>
      rw [ih, List.mem_cons]
      exact ⟨fun hu ↦ hu.imp_right Or.inr, by
        rintro (ha | rfl | ha)
        · exact Or.inl ha
        · exact Or.inl h
        · exact Or.inr ha⟩
    next => simp only [ih, mem_insert, List.mem_cons]; tauto

theorem queued : a ∈ (collect S l).2 ↔ a ∈ l ∧ a ∉ S := by
  induction l generalizing S with
  | nil => simp [collect]
  | cons u l ih =>
    rw [collect]
    split
    next h =>
      rw [ih, List.mem_cons]
      have hh : a = u → a ∈ S := fun he ↦ he.symm ▸ h
      tauto
    next h =>
      simp only [List.mem_cons, ih, mem_insert]
      have hh : a = u → a ∉ S := fun he ↦ he.symm ▸ h
      tauto

theorem collect_nodup (S : Finset A) (l : List A) : (collect S l).2.Nodup := by
  induction l generalizing S with
  | nil => simp [collect]
  | cons u l ih =>
    rw [collect]
    split
    · exact ih S
    · exact List.nodup_cons.mpr
        ⟨fun h ↦ (queued.mp h).2 (mem_insert_self _ _), ih _⟩

/-- Active queue together with the previously completed layers.
Only the head of the layer list and the visited bitmap are updated. -/
structure Queue (A : Type*) where
  /-- All discovered copies. -/
  seen : Finset A
  /-- Copies to be processed in this round. -/
  now : List A
  /-- Previous queues, most recent first. -/
  earlier : List (List A)

/-- All queues retained for reconstruction. -/
@[expose] def Queue.history (s : Queue A) := s.now :: s.earlier

/-- Copies with a free variable form the distance-one layer. -/
@[expose] def start {B : Type*} [LinearOrder B] (E : A → Finset B) (U : Finset B)
    (l : List A) : Queue A :=
  let w := l.filter fun a ↦ decide (E a \ U).Nonempty
  ⟨w.toFinset, w, []⟩

/-- Concatenate the incoming rows of the current matched copies. -/
@[expose] def arcs {B : Type*} (g : B → List A) (I : Finset A) (f : A → B)
    (l : List A) :=
  l.flatMap fun a ↦ if a ∈ I then g (f a) else []

/-- Complete one breadth-first search layer. -/
@[expose] def advance {B : Type*} (g : B → List A) (I : Finset A) (f : A → B)
    (s : Queue A) : Queue A :=
  let z := collect s.seen (arcs g I f s.now)
  ⟨z.1, z.2, s.history⟩

end

end

end Papers.arxiv_2611_05981.RepairBFS
