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

public import Papers.arxiv_2611_05981.BFSLevels

/-!
# Breaking shortest-path ties by a single edge comparison
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder A] [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}

/-- Minimum length, then minimum edge list in lexicographic order. -/
structure Best (E : A → Finset B) (I : Finset A) (f : A → B) (U : Finset B)
    (a : A) (p : List (B ×ₗ A)) : Prop where
  path : Path E f U I a p
  least : ∀ q, Path E f U I a q → pathKey p ≤ pathKey q

theorem Best.first (h : Best E I f (I.image f) a p) : firstPath E I f a = some p := by
  obtain ⟨q, hq⟩ := h.path.firstPath_exists
  obtain ⟨hq', hl⟩ := firstPath_spec hq
  have he := le_antisymm (h.least q hq') (hl p h.path)
  have heq : p = q := congrArg (fun z ↦ (ofLex z).2) he
  exact heq.symm ▸ hq

theorem Best.length (h : Best E I f U a p) (hd : Layer E I f U d a) :
    p.length = d + 1 := by
  obtain ⟨q, hq, hl⟩ := hd.1
  have ht : p.length ≤ q.length := by
    rcases Prod.Lex.toLex_le_toLex.mp (h.least q hq) with hh | hh
    · exact hh.le
    · exact hh.1.le
  exact le_antisymm (ht.trans hl) (hd.lower h.path)

theorem Best.last {v : B} (he : v ∈ E a \ U) (hm : ∀ u ∈ E a \ U, v ≤ u) :
    Best E I f U a [toLex (v, a)] := by
  refine ⟨.last (mem_sdiff.mp he).1 (mem_sdiff.mp he).2, ?_⟩
  intro q hq
  cases hq with
  | @last _ _ u hu hn =>
    rcases (hm u (mem_sdiff.mpr ⟨hu, hn⟩)).eq_or_lt with rfl | hl
    · exact le_rfl
    · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,
        le_of_lt (List.Lex.rel (Prod.Lex.toLex_lt_toLex.mpr (.inl hl)))⟩)
  | step _ _ hp =>
    apply Prod.Lex.toLex_le_toLex.mpr
    left
    cases hp <;> simp

theorem Best.step (hi : Set.InjOn f ↑I) (hd : Layer E I f U (d + 1) a) (hb : b ∈ I)
    (he : f b ∈ E a) (hl : Layer E I f U d b) (hp : Best E I f U b p)
    (hm : ∀ c ∈ I, Layer E I f U d c → f c ∈ E a → f b ≤ f c) :
    Best E I f U a (toLex (f b, a) :: p) := by
  have hh := hp.length hl
  have hs : Path E f U (I.erase b) b p := by
    rcases hp.path.erase b with h | ⟨q, hq, ht⟩
    · exact h
    exact (hl.2 ⟨q, hq.weaken (erase_subset _ _), by omega⟩).elim
  refine ⟨.step hb he hs, fun q hq ↦ ?_⟩
  rcases (hd.lower hq).eq_or_lt with ht | ht
  · cases hq with
    | last _ _ => simp at ht
    | @step _ _ c q hc hfc hq =>
      rw [List.length_cons] at ht
      have hv := hd.tail hc hfc hq (by omega)
      rcases (hm c hc hv hfc).eq_or_lt with hf | hf
      · obtain rfl := hi hb hc hf
        exact pathKey_cons _ (hp.least _ (hq.weaken (erase_subset _ _)))
      · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨by simp [hh, ht],
          le_of_lt (List.Lex.rel (Prod.Lex.toLex_lt_toLex.mpr (.inl hf)))⟩)
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl (by simpa only [List.length_cons, hh] using ht))

end

end

end Papers.arxiv_2611_05981.RepairBFS
