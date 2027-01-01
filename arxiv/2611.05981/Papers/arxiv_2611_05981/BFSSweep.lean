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

public import Papers.arxiv_2611_05981.BFSQueue

/-!
# The reverse traversal computes exactly the shortest-path layers
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder A] [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}
  {z : Queue A} {g : B → List A}

/-- At the start of round d, the visited bitmap records distances through
d+1. The queue is the last such layer and all paths can be reconstructed. -/
structure Sweep (E : A → Finset B) (I : Finset A) (f : A → B)
    (U : Finset B) (l : List A) (d : ℕ) (z : Queue A) : Prop where
  seen : ∀ a, a ∈ z.seen ↔ a ∈ l ∧ Reaches E I f U (d + 1) a
  now : Lists E I f U l.toFinset d z.now
  reads : Reads E I f U l.toFinset d z.history

theorem Sweep.init (E : A → Finset B) (I : Finset A) (f : A → B)
    (U : Finset B) (l : List A) : Sweep E I f U l 0 (start E U l) := by
  have he : Lists E I f U l.toFinset 0 (start E U l).now := by
    intro a
    simp [start, layer_zero]
  refine ⟨fun a ↦ ?_, he, .first he⟩
  have hh : Reaches E I f U (0 + 1) a ↔ Layer E I f U 0 a :=
    ⟨fun h ↦ ⟨h, not_zero⟩, And.left⟩
  simp only [hh, ← List.mem_toFinset (l := l), ← he a]
  exact List.mem_toFinset

omit [LinearOrder B] in
theorem mem_arcs :
    a ∈ arcs g I f r ↔ ∃ b ∈ I, b ∈ r ∧ a ∈ g (f b) := by
  rw [arcs, List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, ha⟩
    split at ha
    next hi => exact ⟨b, hi, hb, ha⟩
    contradiction
  · rintro ⟨b, hi, hb, ha⟩
    exact ⟨b, hb, by simpa only [hi, ↓reduceIte]⟩

theorem Sweep.next (h : Sweep E I f U l d z) (hr : I ⊆ l.toFinset) :
    Lists E I f U l.toFinset (d + 1) (advance (table E l) I f z).now := by
  intro a
  rw [advance]
  simp only [queued, mem_arcs, h.now _, mem_table, h.seen, layer_succ, List.mem_toFinset]
  constructor
  · rintro ⟨⟨b, hb, ⟨_, hl⟩, ha, hv⟩, hn⟩
    exact ⟨ha, fun he ↦ hn ⟨ha, he⟩, b, hb, hl, hv⟩
  · rintro ⟨ha, hn, b, hb, hl, hv⟩
    exact ⟨⟨b, hb, ⟨List.mem_toFinset.mp (hr hb), hl⟩, ha, hv⟩, fun he ↦ hn he.2⟩

theorem Sweep.succ (h : Sweep E I f U l d z) (hr : I ⊆ l.toFinset) (hi : Set.InjOn f ↑I) :
    Sweep E I f U l (d + 1) (advance (table E l) I f z) := by
  have hl := h.next hr
  refine ⟨fun a ↦ ?_, hl, Reads.succ hi hr h.now h.reads hl⟩
  have he : a ∈ (advance (table E l) I f z).seen ↔
      a ∈ z.seen ∨ a ∈ (advance (table E l) I f z).now := by
    simp only [advance, seen_collect, queued]
    tauto
  rw [he, h.seen, hl, List.mem_toFinset]
  constructor
  · rintro (⟨ha, hh⟩ | ⟨ha, hh⟩)
    · exact ⟨ha, hh.mono (Nat.le_succ _)⟩
    · exact ⟨ha, hh.1⟩
  · rintro ⟨ha, hh⟩
    by_cases hh' : Reaches E I f U (d + 1) a
    · exact Or.inl ⟨ha, hh'⟩
    · exact Or.inr ⟨ha, hh, hh'⟩

end

end

end Papers.arxiv_2611_05981.RepairBFS
