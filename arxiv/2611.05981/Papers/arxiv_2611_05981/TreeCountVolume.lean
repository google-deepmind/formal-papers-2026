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

public import Papers.arxiv_2611_05981.TreeCountWindow
import Mathlib.Tactic.Linarith

/-!
# The free volume and the outcome of the parent marginal test
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {e : Fin m → Message}

theorem EffectAt.volume {z : Mark} (h : EffectAt F I o t r v x R j (some z)) :
    (children F I o t r v j \ R).card = z.2 := by
  cases h with
  | neutral bound _ => rw [sdiff_eq_empty_iff_subset.mpr bound]; rfl
  | jump _ _ _ _ _ _ size => exact size

theorem below_volume (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hv : v ∈ layer F I o r) (hp : v ∉ R) :
    (below F I o (t + 1) r v \ R).card =
      1 + ∑ j ∈ branches F I o r v, (children F I o t r v j \ R).card := by
  let Y (j) := children F I o t r v j \ R
  let B := branches F I o r v
  have he : below F I o (t + 1) r v \ R = insert v (B.biUnion Y) := by
    ext w
    simp only [mem_sdiff, mem_below_step, mem_insert, mem_biUnion, Y, children, B]
    constructor
    · rintro ⟨h | ⟨j, hj, hh⟩, hw⟩
      · exact .inl h
      · exact .inr ⟨j, hj, hh, hw⟩
    · rintro (rfl | ⟨j, hj, hh, hw⟩)
      · exact ⟨.inl rfl, hp⟩
      · exact ⟨.inr ⟨j, hj, hh⟩, hw⟩
  have hn : v ∉ B.biUnion Y := by
    intro h
    obtain ⟨j, hj, hh⟩ := mem_biUnion.mp h
    exact children_deeper hv hj (mem_sdiff.mp hh).1 (layer_near hv)
  have hd : (B : Set (Fin m)).PairwiseDisjoint Y := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun _ h₁ h₂ ↦ hne
      (children_unique ha ht hv hi hj (mem_sdiff.mp h₁).1 (mem_sdiff.mp h₂).1)
  rw [he, card_insert_of_notMem hn, card_biUnion hd, Nat.add_comm]

/-- Combine the clause messages and apply the symmetric window. -/
@[expose] def aggregate (k : ℕ) (K : Finset (Fin m)) (e : Fin m → Message) : Message :=
  let z := ∑ j ∈ K, data (e j)
  if (∀ j ∈ K, e j ≠ none) ∧ |z.1| ≤ radius k then some (z.1, 1 + z.2) else none

theorem window_pass {p : ℝ}
    (he : probAt F I x (below F I o t r v) R v true =
      if x v = true then q p else q (-p)) :
    (window k ≤ probAt F I x (below F I o t r v) R v true ∧
      probAt F I x (below F I o t r v) R v true ≤ 1 - window k) ↔ |p| ≤ radius k := by
  rw [he]
  split
  · exact window_field k p
  · rw [window_field, abs_neg]

theorem window_reject (hx : Satisfies F I x)
    (he : probAt F I x U R v (!x v) = 0) (k : ℕ) :
    ¬(window k ≤ probAt F I x U R v true ∧ probAt F I x U R v true ≤ 1 - window k) := by
  have hh := prob_pair hx U R v (x v)
  have hp := window_pos k
  intro h
  cases hv : x v <;> simp only [hv, Bool.not_true, Bool.not_false] at he hh <;>
    linarith only [hp, hh, he, h.1, h.2]

/-- After imposing all branches, the marginal test and the volume
calculation give exactly the aggregated message. -/
theorem record_aggregate (ha : ForestAt F I o H) (ht : r + 1 + t = H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hR : Inside F I o H R)
    (hp : v ∉ R) (he : ∀ j ∈ branches F I o r v, EffectAt F I o t r v x R j (e j))
    (k : ℕ) :
    Records F I x (below F I o (t + 1) r v)
      (run x [windowRule F I o k (t + 1) r v] R) v (aggregate k (branches F I o r v) e) := by
  rw [run, run, window_rule_eq, aggregate]
  dsimp only
  by_cases hu : ∀ j ∈ branches F I o r v, e j ≠ none
  · have ho := count_odds ha ht.le hx hv e Subset.rfl he hu
    have hm := prob_of_planted hx (marginal_of_odds ha ht hv hx hR hp ho)
    have hw := window_pass (k := k) (hm true)
    simp only [Prod.fst_sum, Prod.snd_sum, and_iff_right hu, hw]
    split
    · rw [union_empty, Records]
      refine ⟨hp, ?_, hm⟩
      rw [below_volume ha ht.le hv hp]
      refine congrArg (1 + ·) (sum_congr rfl fun j hj ↦ ?_)
      have hh := he j hj
      cases hz : e j with
      | none => exact (hu j hj hz).elim
      | some z =>
        rw [hz] at hh
        exact hh.volume
    · exact subset_union_right
  · have hn := hu
    push Not at hn
    obtain ⟨j, hj, hz⟩ := hn
    have hh := he j hj
    rw [hz] at hh
    have hb : probAt F I x (below F I o (t + 1) r v) R v (!x v) = 0 := by
      rw [slices_prob ha ht hv hx hR hp, count_blocked hj hj hh, zero_div]
    rw [ite_eq_right (window_reject hx hb k), ite_eq_right (fun h ↦ hu h.1)]
    exact subset_union_right

end

end

end Papers.arxiv_2611_05981.Reveal
