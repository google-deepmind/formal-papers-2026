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

public import Papers.arxiv_2611_05981.LocalCell

/-!
# Exact posterior transport by the ratio of the two extension counts
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {n d l N : ℕ} {v : Fin (n + 1)} {I : Fin (N * d) → Fin n}
  {s : Fin N → Signs d} {S : Finset (Assignment (n + 1))} {T : Finset (Assignment n)}
  {B : Type}

/-- Ratio of posterior to prior extension counts, applied to the updated test. -/
@[expose] def pull (l : ℕ) (s : Fin N → Signs d) (f : Test (l + 1)) : Test (l + N * d) :=
  fun p q ↦ total l s q / total l s p * f (push l s p) (push l s q)

theorem cell_extension (he : Extension S T v I s) (e : Assignment n → B) (a : B) :
    Extension (cell S (e ∘ dropBit v) a) (cell T e a) v I s := by
  intro b x
  simp only [mem_cell, he b x, Function.comp_apply, drop_insert]
  exact and_right_comm

theorem cell_weight (he : Extension S T v I s) (e : Assignment n → B) (a : B)
    (J : Fin l → Fin n) (f : Test (l + 1)) :
    let U := cell S (e ∘ dropBit v) a
    let V := cell T e a
    (U.card : ℝ) * f (restrict S (prependRoot v J)) (restrict U (prependRoot v J)) =
      (V.card : ℝ) * total l s (restrict V (Fin.append J I)) *
        f (push l s (restrict T (Fin.append J I))) (push l s (restrict V (Fin.append J I))) := by
  intro U V
  have hx : Extension U V v I s := cell_extension he e a
  rw [← restricted_total hx J]
  by_cases hu : U.Nonempty
  · have hs : S.Nonempty := hu.mono fun _ hx ↦ (mem_cell.mp hx).1
    rw [restricted_push he hs J, restricted_push hx hu J]
  rw [not_nonempty_iff_eq_empty.mp hu, card_empty, Nat.cast_zero, zero_mul, zero_mul]

theorem trial_pull [Finite B] (he : Extension S T v I s) (e : Assignment n → B)
    (J : Fin l → Fin n) (f : Test (l + 1)) :
    trial S (prependRoot v J) (e ∘ dropBit v) f =
      trial T (Fin.append J I) e (pull l s f) := by
  let _ := Fintype.ofFinite B
  rw [trial_cells, trial_cells, restricted_total he J, sum_div, sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [cell_weight he e a J f, pull]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem see_drop (v : Fin (n + 1)) (U : Finset (Fin n)) (x : Assignment (n + 1)) :
    see (insert v (U.map (skip v))) x =
      insertBit v false (see U (dropBit v x)) := by
  funext i
  by_cases hi : i = v
  · subst i
    simp [see, insert_root]
  obtain ⟨j, rfl⟩ := (show ∃ j, skip v j = i from Fin.exists_succAbove_eq hi)
  rw [bit_skip]
  simp [see, dropBit, skip]

theorem trial_restore (he : Extension S T v I s) (U : Finset (Fin n))
    (J : Fin l → Fin n) (f : Test (l + 1)) :
    trial S (prependRoot v J) (see (insert v (U.map (skip v)))) f =
      trial T (Fin.append J I) (see U) (pull l s f) := by
  refine Eq.trans (trial_congr _ _ ?_ f) (trial_pull he (see U) J f)
  intro x y
  rw [see_drop, see_drop]
  constructor
  · intro hx
    simpa only [drop_insert, Function.comp_apply] using congrArg (dropBit v) hx
  exact fun hx ↦ congrArg (insertBit v false) hx

end

end

end Papers.arxiv_2611_05981.LocalLaw
