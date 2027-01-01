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

public import Papers.arxiv_2611_05981.RepairAugmentPath

/-!
# Reverse distance layers for alternating paths
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder A] [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}

/-- An alternating path using at most d new edges. -/
@[expose] def Reaches (E : A → Finset B) (I : Finset A) (f : A → B)
    (U : Finset B) (d : ℕ) (a : A) : Prop :=
  ∃ p, Path E f U I a p ∧ p.length ≤ d

/-- A first visit at distance exactly d+1 from a free variable. -/
@[expose] def Layer (E : A → Finset B) (I : Finset A) (f : A → B)
    (U : Finset B) (d : ℕ) (a : A) : Prop :=
  Reaches E I f U (d + 1) a ∧ ¬Reaches E I f U d a

omit [LinearOrder B] in
theorem Reaches.mono (h : Reaches E I f U d a) (ht : d ≤ t) : Reaches E I f U t a := by
  obtain ⟨p, hp, hl⟩ := h
  exact ⟨p, hp, hl.trans ht⟩

omit [LinearOrder B] in
theorem not_zero : ¬Reaches E I f U 0 a := by
  rintro ⟨p, hp, hl⟩
  cases hp <;> simp at hl

omit [LinearOrder B] in
theorem Reaches.before (h : Reaches E I f U d b) (hb : b ∈ I) (he : f b ∈ E a) :
    Reaches E I f U (d + 1) a := by
  obtain ⟨p, hp, hl⟩ := h
  rcases hp.erase b with hq | ⟨q, hq, hlt⟩
  · exact ⟨_, .step hb he hq, Nat.succ_le_succ hl⟩
  · exact ⟨_, .step hb he hq, Nat.succ_le_succ (hlt.le.trans hl)⟩

omit [LinearOrder B] in
theorem Layer.lower (h : Layer E I f U d a) (hp : Path E f U I a p) :
    d + 1 ≤ p.length :=
  Nat.lt_of_not_ge fun he ↦ h.2 ⟨p, hp, he⟩

omit [LinearOrder B] in
theorem Layer.tail (h : Layer E I f U (d + 1) a) (hb : b ∈ I) (he : f b ∈ E a)
    (hp : Path E f U (I.erase b) b p) (hl : p.length ≤ d + 1) :
    Layer E I f U d b :=
  ⟨⟨p, hp.weaken (erase_subset _ _), hl⟩, fun ht ↦ h.2 (ht.before hb he)⟩

theorem layer_zero : Layer E I f U 0 a ↔ (E a \ U).Nonempty := by
  constructor
  · rintro ⟨⟨p, hp, hl⟩, _⟩
    cases hp with
    | last he hv => exact ⟨_, mem_sdiff.mpr ⟨he, hv⟩⟩
    | step _ _ hp => cases hp <;> simp at hl
  · rintro ⟨v, hv⟩
    obtain ⟨he, hu⟩ := mem_sdiff.mp hv
    exact ⟨⟨_, .last he hu, le_rfl⟩, not_zero⟩

omit [LinearOrder B] in
theorem layer_succ :
    Layer E I f U (d + 1) a ↔
      ¬Reaches E I f U (d + 1) a ∧ ∃ b ∈ I, Layer E I f U d b ∧ f b ∈ E a := by
  constructor
  · intro h
    refine ⟨h.2, ?_⟩
    obtain ⟨p, hp, hl⟩ := h.1
    cases hp with
    | last he hv => exact (h.2 ⟨_, .last he hv, Nat.succ_le_succ (Nat.zero_le _)⟩).elim
    | step hb he hp => exact ⟨_, hb, h.tail hb he hp (Nat.le_of_succ_le_succ hl), he⟩
  · rintro ⟨hn, b, hb, h, he⟩
    exact ⟨h.1.before hb he, hn⟩

end

end

end Papers.arxiv_2611_05981.RepairBFS
