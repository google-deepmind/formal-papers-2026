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

public import Papers.arxiv_2611_05981.TreeCountClosed

/-!
# A unique free child surviving a clause test
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {l : Labels (F j) v d} {m₀ : Fin d → Message} {i : Fin d}

/-- The surviving child's entire conditional support is unchanged by
the clause tests at the parent. -/
theorem ChildRecords.untouched (h : ChildRecords F I o t r v x R j l m₀)
    (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hj : j ∈ branches F I o r v)
    (hs : Transmits (shape (F j) x v l) m₀ i) :
    Pins (children F I o t r v j) (run x (tests F I o t r v) R) R := by
  have hc : ¬2 ≤ (possible F I o t r v j x R).card := by
    rw [h.possible_card hx, hs.1, union_eq_left.mpr hs.2, card_singleton]
    decide
  intro w hw
  rw [tests_at_clause ha ht hv hj w hw, clause_rule_eq, ite_eq_right hc, union_empty]

theorem ChildRecords.siblings (h : ChildRecords F I o t r v x R j l m₀)
    (hs : Transmits (shape (F j) x v l) m₀ i) (hu : u ∈ (F j).vars.erase v)
    (hne : u ≠ (l i).val) :
    below F I o t (r + 1) u ⊆ R ∧ x u ≠ (F j).sign u := by
  obtain ⟨a, rfl⟩ := labels_cover l hu
  have ha : a ≠ i := fun he ↦ hne (congrArg (fun b ↦ (l b).val) he)
  exact ⟨h.pin (by rw [hs.1]; exact mt mem_singleton.mp ha),
    fun he ↦ ha (mem_singleton.mp (hs.2 (shape_mem.mpr he)))⟩

theorem ChildRecords.survivors (h : ChildRecords F I o t r v x R j l m₀)
    (hs : Transmits (shape (F j) x v l) m₀ i) :
    children F I o t r v j \ R = below F I o t (r + 1) (l i) \ R := by
  ext w
  rw [mem_sdiff, mem_sdiff]
  constructor
  · rintro ⟨hw, hn⟩
    obtain ⟨u, hu, hh⟩ := mem_biUnion.mp hw
    have he : u = (l i).val := by
      by_contra hne
      exact hn ((h.siblings hs hu hne).1 hh)
    exact ⟨he ▸ hh, hn⟩
  · exact fun hh ↦ ⟨mem_biUnion.mpr ⟨_, (l i).property, hh.1⟩, hh.2⟩

/-- Literal signs choose the orientation of the child and the sign
of the increment to the parent. -/
theorem special_jump (hx : Satisfies F I x) (hj : j ∈ branches F I o r v)
    (hs : Transmits (shape (F j) x v l) m₀ i) (z : Mark) :
    special (shape (F j) x v l) i z =
    (signedJump F x v j (if x (l i) = (F j).sign (l i) then z.1 else -z.1), z.2) := by
  by_cases he : x (l i) = (F j).sign (l i)
  · have ht : (shape (F j) x v l).2 = {i} :=
      Subset.antisymm hs.2 (singleton_subset_iff.mpr (shape_mem.mpr he))
    have hh : shape (F j) x v l = (decide (x v = (F j).sign v), {i}) := Prod.ext rfl ht
    by_cases hp : x v = (F j).sign v <;> simp [hh, hp, he, special, signedJump, up, down]
  · have ht : (shape (F j) x v l).2 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain rfl := mem_singleton.mp (hs.2 ha)
      exact he (shape_mem.mp ha)
    have hp := shape_empty hx hj ht
    have hh : shape (F j) x v l = (true, ∅) := Prod.ext (by simp [shape, hp]) ht
    simp [hh, special, signedJump, he, hp, up, TreeFlow.flip]

/-- For every actual clause, the computed effect describes precisely
the support constraints remaining after the tests. -/
theorem ChildRecords.effectAt (h : ChildRecords F I o t r v x R j l m₀)
    (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hj : j ∈ branches F I o r v) :
    EffectAt F I o t r v x (run x (tests F I o t r v) R) j (effect (shape (F j) x v l) m₀) := by
  by_cases hs : ∃ i, Transmits (shape (F j) x v l) m₀ i
  · obtain ⟨i, hi⟩ := hs
    have he := h.untouched ha ht hv hx hj hi
    have hm := h i
    rw [effect_single hi.1]
    cases hz : m₀ i with
    | none => exact ((live_single.mp hi.1).1 hz).elim
    | some z =>
      rw [hz, Records] at hm
      rw [special_jump hx hj hi]
      refine .jump _ _ _ (l i).property ?_ ?_ ?_
      · intro w hw hw'
        obtain ⟨hp, hne⟩ := h.siblings hi hw hw'
        exact ⟨subset_run _ _ _ (hp (self_below _ _ _ _ _ _)), hne⟩
      · have hp : below F I o t (r + 1) (l i) ⊆ children F I o t r v j :=
          fun _ hy ↦ mem_biUnion.mpr ⟨_, (l i).property, hy⟩
        rw [probAt_congr (he.restrict hp), hm.2.2]
        split <;> rfl
      · rw [he.diff, h.survivors hi, hm.2.1]
        rfl
  exact h.no_jump ha ht hv hx hj hs

end

end

end Papers.arxiv_2611_05981.Reveal
