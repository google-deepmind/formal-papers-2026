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

public import Papers.arxiv_2611_05981.TreeCountInsert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multiplying conditional odds along the branches of a parent
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
open Real

theorem signed_exp (a : ℝ) : exp (2 * -SoftField.a a) = q a := by
  rw [show 2 * -SoftField.a a = log (q a) by unfold SoftField.a; ring, exp_log (q_pos _)]

theorem EffectAt.count_step (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hx : Satisfies F I x) (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v)
    (hk : K ⊆ branches F I o r v) (hn : j ∉ K) {z : Mark} (D : ℝ)
    (hd : countAt F I o t r v x R K (x v) = exp (2 * D) * countAt F I o t r v x R K (!x v))
    (h : EffectAt F I o t r v x R j (some z)) :
    countAt F I o t r v x R (insert j K) (x v) =
      exp (2 * (z.1 + D)) * countAt F I o t r v x R (insert j K) (!x v) := by
  cases h with
  | neutral bound hit =>
    obtain ⟨u, hu, he⟩ := hit
    have hp : u ∈ R := bound (mem_biUnion.mpr ⟨u, hu, self_below _ _ _ _ _ _⟩)
    have hc (c : Bool) : countAt F I o t r v x R (insert j K) c = countAt F I o t r v x R K c :=
      count_unchanged hj (.inr ⟨u, hu, hp, he⟩)
    simpa only [hc, Prod.fst_zero, zero_add] using hd
  | jump u a s hu closed marg size =>
    have hs := fun c hc ↦ count_jump (c := c) ha ht hx hv hj hu hk hn hc closed marg
    simp only [mul_add, exp_add, signedJump]
    by_cases hv' : x v = (F j).sign v
    · have h' : (!x v) ≠ (F j).sign v := by simp [← hv']
      rw [ite_eq_left hv', count_unchanged hj (.inl hv'), hs _ h', hd,
        ← signed_exp a, mul_neg, exp_neg]
      field_simp
    · have h' : (!x v) = (F j).sign v := by
        cases hxv : x v <;> cases hz : (F j).sign v <;> simp_all
      rw [ite_eq_right hv', hs _ hv', count_unchanged hj (.inl h'), hd, signed_exp]
      ring

theorem count_odds (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hx : Satisfies F I x) (hv : v ∈ layer F I o r)
    (e : Fin m → Message) (hk : K ⊆ branches F I o r v)
    (he : ∀ j ∈ K, EffectAt F I o t r v x R j (e j)) (hu : ∀ j ∈ K, e j ≠ none) :
    countAt F I o t r v x R K (x v) =
      exp (2 * ∑ j ∈ K, (data (e j)).1) * countAt F I o t r v x R K (!x v) := by
  induction K using Finset.induction_on with
  | empty =>
    simp only [countAt, sum_empty, mul_zero, exp_zero, one_mul]
    exact congrArg Nat.cast (slice_empty hv _)
  | @insert j K hn ih =>
    obtain ⟨hj, hk⟩ := insert_subset_iff.mp hk
    have hi := ih hk (fun a ha' ↦ he a (mem_insert_of_mem ha'))
      (fun a ha' ↦ hu a (mem_insert_of_mem ha'))
    have hj' := he j (mem_insert_self ..)
    rw [sum_insert hn]
    cases hv' : e j with
    | none => exact (hu j (mem_insert_self ..) hv').elim
    | some z =>
      rw [hv'] at hj'
      exact hj'.count_step ha ht hx hv hj hk hn _ hi

end

end

end Papers.arxiv_2611_05981.Reveal
