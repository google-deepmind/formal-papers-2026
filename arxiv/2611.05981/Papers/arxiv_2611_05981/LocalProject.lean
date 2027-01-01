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

public import Papers.arxiv_2611_05981.LocalStar

/-!
# Counting extensions with a prescribed tuple of bits
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {n d m a l N : ℕ} {v : Fin (n + 1)} {I : Fin (N * d) → Fin n}
  {s : Fin N → Signs d} {S : Finset (Assignment (n + 1))} {T : Finset (Assignment n)}

/-- The joint law on a tuple under uniform sampling. -/
@[expose] def restrict (T : Finset (Assignment n)) (J : Fin l → Fin n) : Law l :=
  imageLaw (uniformSet T) (project J)

/-- The new root followed by all preserved sites. -/
@[expose] def prependRoot (v : Fin (n + 1)) (J : Fin l → Fin n) :
    Fin (l + 1) → Fin (n + 1) :=
  Fin.cons v (skip v ∘ J)

theorem project_prepend (v : Fin (n + 1)) (J : Fin l → Fin n) (x : Assignment (n + 1)) :
    project (prependRoot v J) x = Fin.cons (bit v x) (project (v.succAbove ∘ J) x) := by
  funext i
  cases i using Fin.cases <;> simp [project, prependRoot, bit, skip]

theorem project_join (J : Fin l → Fin n) (I : Fin a → Fin n) (x : Assignment n) :
    project (Fin.append J I) x = Fin.append (project J x) (project I x) := by
  funext i
  cases i using Fin.addCases <;> simp [project]

theorem cons_eq (b : Bool) (x : Assignment l) (z : Assignment (l + 1)) :
    Fin.cons b x = z ↔ x = Fin.tail z ∧ b = z 0 := by
  constructor
  · rintro rfl
    simp
  rintro ⟨rfl, rfl⟩
  exact Fin.cons_self_tail _

open scoped Classical in
theorem card_pr (T : Finset (Assignment n)) (P : Assignment n → Prop) :
    (T.card : ℝ) * (uniformSet T).pr P = (T.filter P).card := by
  by_cases hT : T.Nonempty
  · rw [uniform_pr hT, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr hT).ne')]
  rw [not_nonempty_iff_eq_empty.mp hT]
  simp

theorem restricted_wt (he : Extension S T v I s) (J : Fin l → Fin n)
    (z : Assignment (l + 1)) :
    (S.card : ℝ) * (restrict S (prependRoot v J)).wt z =
      (T.card : ℝ) * entry l s (restrict T (Fin.append J I)) z := by
  classical
  change (S.card : ℝ) * (uniformSet S).pr _ = _
  rw [card_pr, entry, restrict, image_pr, card_pr]
  simp only [project_prepend, cons_eq, project_join, left_append, right_append]
  rw [he.count J (Fin.tail z) (z 0)]
  exact congrArg (fun U : Finset (Assignment n) ↦ (U.card : ℝ))
    (filter_congr fun _ _ ↦ and_comm)

theorem restricted_total (he : Extension S T v I s) (J : Fin l → Fin n) :
    (S.card : ℝ) = (T.card : ℝ) * total l s (restrict T (Fin.append J I)) := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl fun z _ ↦ restricted_wt he J z
  rwa [← mul_sum, ← mul_sum, CoreLaw.Dist.total, mul_one, entry_sum] at h

theorem restricted_push (he : Extension S T v I s) (hS : S.Nonempty) (J : Fin l → Fin n) :
    restrict S (prependRoot v J) = push l s (restrict T (Fin.append J I)) := by
  refine dist_eq fun z ↦ mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne' : (S.card : ℝ) ≠ 0) ?_
  rw [restricted_wt he J, restricted_total he J, mul_assoc, push_wt]

end

end

end Papers.arxiv_2611_05981.LocalLaw
