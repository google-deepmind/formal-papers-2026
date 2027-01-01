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

public import Papers.arxiv_2611_05981.BFSRoute

/-!
# Correctness of reconstruction down the layers
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder A] [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}

/-- With d+1 completed layers, reconstruction succeeds exactly at the
copies in R with a path of length at most d+1. -/
structure Reads (E : A → Finset B) (I : Finset A) (f : A → B) (U : Finset B)
    (R : Finset A) (d : ℕ) (L : List (List A)) : Prop where
  found : ∀ a ∈ R, Reaches E I f U (d + 1) a →
    ∃ p, route E I f U L a = some p ∧ Best E I f U a p
  miss : ∀ a ∈ R, ¬Reaches E I f U (d + 1) a → route E I f U L a = none

theorem Reads.first (hl : Lists E I f U R 0 l) : Reads E I f U R 0 [l] := by
  constructor
  · intro a ha h
    have hh : Layer E I f U 0 a := ⟨h, not_zero⟩
    rw [route, ite_eq_left ((hl a).mpr ⟨ha, hh⟩)]
    exact take_last hh
  · intro a _ h
    have hn : a ∉ l := fun he ↦ h ((hl a).mp he).2.1
    simp [route, hn]

theorem Reads.succ (hi : Set.InjOn f ↑I) (hr : I ⊆ R) (hl : Lists E I f U R d l)
    (h : Reads E I f U R d (l :: L)) (hu : Lists E I f U R (d + 1) r) :
    Reads E I f U R (d + 1) (r :: l :: L) := by
  constructor
  · intro a ha hreach
    by_cases hw : Reaches E I f U (d + 1) a
    · have hn : a ∉ r := fun he ↦ ((hu a).mp he).2.2 hw
      rw [route, ite_eq_right hn]
      exact h.found a ha hw
    have hd : Layer E I f U (d + 1) a := ⟨hreach, hw⟩
    obtain ⟨b, he, hb, hd', hf, hm⟩ := hl.pick hr hd
    obtain ⟨p, hp, hs⟩ := h.found b (hr hb) hd'.1
    refine ⟨_, ?_, hs.step hi hd hb hf hd' hm⟩
    rw [route, ite_eq_left ((hu a).mpr ⟨ha, hd⟩)]
    simp only [he, Option.bind_some, hp, Option.map_some]
  · intro a ha hreach
    have hn : a ∉ r := fun he ↦ hreach ((hu a).mp he).2.1
    rw [route, ite_eq_right hn]
    exact h.miss a ha (fun hw ↦ hreach (hw.mono (Nat.le_succ _)))

theorem Reads.correct (h : Reads E I f (I.image f) R I.card L) (ha : a ∈ R) :
    route E I f (I.image f) L a = firstPath E I f a := by
  by_cases hr : Reaches E I f (I.image f) (I.card + 1) a
  · obtain ⟨p, hp, hs⟩ := h.found a ha hr
    exact hp.trans hs.first.symm
  · rw [h.miss a ha hr]
    cases he : firstPath E I f a with
    | none => rfl
    | some p =>
      have hp := (firstPath_spec he).1
      exact (hr ⟨p, hp, hp.length_le⟩).elim

end

end

end Papers.arxiv_2611_05981.RepairBFS
