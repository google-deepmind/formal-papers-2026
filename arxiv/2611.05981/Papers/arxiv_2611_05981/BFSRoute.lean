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

public import Papers.arxiv_2611_05981.BFSBest

/-!
# Read off the preferred alternating path from the distance layers
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder A] [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}

/-- Scan one layer for the least matched neighbor. -/
@[expose] def pick (E : A → Finset B) (I : Finset A) (f : A → B)
    (a : A) (l : List A) : Option A :=
  List.argmin f (l.filter fun b ↦ decide (b ∈ I ∧ f b ∈ E a))

/-- Finish an augmenting path by taking the smallest free variable. -/
@[expose] def lastStep (E : A → Finset B) (U : Finset B) (a : A) :
    Option (List (B ×ₗ A)) :=
  if h : (E a \ U).Nonempty then some [toLex ((E a \ U).min' h, a)] else none

/-- The longest distances come first. Skip layers down to the starting
copy, then use one edge for each remaining layer. -/
@[expose] def route (E : A → Finset B) (I : Finset A) (f : A → B) (U : Finset B) :
    List (List A) → A → Option (List (B ×ₗ A))
  | [], _ => none
  | l :: L, a =>
    if a ∈ l then
      match L with
      | [] => lastStep E U a
      | r :: _ => (pick E I f a r).bind fun b ↦
        (route E I f U L b).map (toLex (f b, a) :: ·)
    else route E I f U L a

/-- The exact list of vertices first reached at distance d+1, among the
copies in R. -/
@[expose] def Lists (E : A → Finset B) (I : Finset A) (f : A → B) (U : Finset B)
    (R : Finset A) (d : ℕ) (l : List A) :=
  ∀ a, a ∈ l ↔ a ∈ R ∧ Layer E I f U d a

theorem Lists.pick (hr : I ⊆ R) (hl : Lists E I f U R d l)
    (ha : Layer E I f U (d + 1) a) :
    ∃ b, RepairBFS.pick E I f a l = some b ∧ b ∈ I ∧ Layer E I f U d b ∧ f b ∈ E a ∧
      ∀ c ∈ I, Layer E I f U d c → f c ∈ E a → f b ≤ f c := by
  let B' := l.filter fun b ↦ decide (b ∈ I ∧ f b ∈ E a)
  have he (b : A) : b ∈ B' ↔ b ∈ I ∧ Layer E I f U d b ∧ f b ∈ E a := by
    simp only [B', List.mem_filter, decide_eq_true_eq, hl b]
    exact ⟨fun h ↦ ⟨h.2.1, h.1.2, h.2.2⟩, fun h ↦ ⟨⟨hr h.1, h.2.1⟩, h.1, h.2.2⟩⟩
  cases hp : List.argmin f B' with
  | none =>
    obtain ⟨b, hb⟩ := (layer_succ.mp ha).2
    exact (List.ne_nil_of_mem ((he b).mpr hb) (List.argmin_eq_none.mp hp)).elim
  | some b =>
    have hb := (he b).mp (List.argmin_mem (Option.mem_def.mpr hp))
    exact ⟨b, hp, hb.1, hb.2.1, hb.2.2, fun c hc h h' ↦ le_of_not_gt
      (List.not_lt_of_mem_argmin ((he c).mpr ⟨hc, h, h'⟩) (Option.mem_def.mpr hp))⟩

theorem take_last (h : Layer E I f U 0 a) :
    ∃ p, lastStep E U a = some p ∧ Best E I f U a p := by
  have he := layer_zero.mp h
  rw [lastStep, dite_eq_left he]
  exact ⟨_, rfl, .last (min'_mem _ he) (fun _ h ↦ min'_le _ _ h)⟩

end

end

end Papers.arxiv_2611_05981.RepairBFS
