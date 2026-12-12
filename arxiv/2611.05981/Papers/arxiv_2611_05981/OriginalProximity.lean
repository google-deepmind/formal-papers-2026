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

public import Papers.arxiv_2611_05981.ConnectTransferEvents
public import Papers.arxiv_2611_05981.BlockInterpolation
import all Papers.arxiv_2611_05981.PoissonComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The original-model proximity bound

The two independent formula draws in Algorithm 2 can be viewed as a single draw
of twice the length. The same exploration on that draw controls all choices of
endpoints, including the endpoint-dependent selection of auxiliary clauses.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

open Finset Augmentation ConnectEvents

variable {n k m l b t : ℕ} {ρ C : ℝ}

theorem drawMass_append (hkn : k ≤ n) (d : FormulaDraw n k m) (a : FormulaDraw n k l) :
    drawMass hkn (Fin.append d a) = drawMass hkn d * drawMass hkn a := by
  unfold drawMass
  rw [Fintype.card_congr (Fin.appendEquiv (α := RandomClause n k) m l).symm,
    Fintype.card_prod, Nat.cast_mul, mul_inv]

/-- Combining two independent uniform draws yields the uniform law on the longer
indexed formula. The lengths need not be equal. -/
theorem sum_drawMass_append (hkn : k ≤ n) (f : FormulaDraw n k (m + l) → ℝ) :
    (∑ d : FormulaDraw n k m, drawMass hkn d *
      ∑ a : FormulaDraw n k l, drawMass hkn a * f (Fin.append d a)) =
      ∑ d, drawMass hkn d * f d := by
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type' (fun d a ↦ drawMass hkn d *
    (drawMass hkn a * f (Fin.append d a)))]
  refine Fintype.sum_equiv (Fin.appendEquiv m l) _ _ ?_
  rintro ⟨d, a⟩
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (drawMass_append hkn d a).symm)

/-- Appending draws adds multisets, retaining multiplicities. -/
theorem bag_append (d : FormulaDraw n k m) (a : FormulaDraw n k l) :
    bag (Fin.append d a) = bag d + bag a := by
  unfold bag
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Every possible augmentation is a submultiset of the same double draw. -/
theorem augmented_le_append (σ τ : Assignment n) (d a : FormulaDraw n k m) :
    augmented σ τ d a ≤ bag (Fin.append d a) := by
  rw [bag_append, augmented]
  apply add_le_add_right
  unfold Augmentation.retained bag
  apply sum_le_sum
  intro j _
  split
  · exact Multiset.zero_le _
  · exact le_rfl

private theorem scheduleRate_mono {P Q : Schedule n t → Prop} (h : ∀ us, P us → Q us) :
    scheduleRate P ≤ scheduleRate Q := by
  classical
  unfold scheduleRate
  refine div_le_div_of_nonneg_right (sum_le_sum fun us _ ↦ ?_) (by positivity)
  by_cases hp : P us
  · simp [hp, h us hp]
  · simp only [ite_eq_right hp]
    exact ite_nonneg zero_le_one le_rfl

/-- Dominate an original-model event by any event of the full draw and schedule. -/
theorem originalRate_le (hkn : k ≤ n) (E : ConnectEvents n k b t) (i : Option (Fin b))
    (P : FormulaDraw n k (m + m) → Schedule n t → Prop)
    (h : ∀ d a : FormulaDraw n k m, ∀ us, E.originalBad d a i us → P (Fin.append d a) us) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * E.originalRate hkn d i) ≤
      ∑ d, drawMass hkn d * scheduleRate (P d) := by
  rw [← sum_drawMass_append hkn (fun d ↦ scheduleRate (P d)) (m := m) (l := m)]
  refine sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (drawMass_pos hkn d).le
  unfold originalRate
  exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (scheduleRate_mono (h d a)) (drawMass_pos hkn a).le

/-- The proximity field in `ConnectEvents.Bounds`. The only probabilistic input
is the tail of the stopped exploration for the double draw. -/
theorem original_proximity (hkn : k ≤ n) (hC : 0 < C) (hρ : 0 < ρ) (T : ℕ)
    (hb : blockCount C ρ T ≤ b) (hn : b ≤ n) (E : ConnectEvents n k b (T * n))
    (hclose : E.close = blockClose (ρ ^ 2 * n / 8))
    (htail : ∀ B : Finset (Fin n),
      (∑ d : FormulaDraw n k (m + m), drawMass hkn d *
        scheduleRate (fun us : Schedule n (T * n) ↦ ρ ^ 2 * n / 8 ≤
          ((((List.ofFn us).map Prod.fst).foldl (step (drawFormula d) (ρ ^ 2 * n / 8))
            B).card : ℝ))) ≤ Real.exp ((B.card : ℝ) - (ρ ^ 2 * n / 8) /
              (C * Real.exp (C * (↑(T * n) : ℝ) / n)))) (i : Fin b) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * E.originalRate hkn d (some i)) ≤
      Real.exp (-4 * n / (b : ℝ)) := by
  refine le_trans ?_ ((htail (block n b i.val)).trans (block_failure_le hC hρ T hb hn i.val))
  apply originalRate_le
  intro d a us hbad
  obtain ⟨x, hx⟩ := hbad
  rw [hclose] at hx
  by_contra! hnot
  apply hx
  refine blockClose_of_not_hit hnot ?_ x
  intro c hc
  have hc' := Multiset.mem_of_le (augmented_le_append _ _ _ _) hc
  simpa [bag, eq_comm] using hc'

end

end Papers.arxiv_2611_05981.Spread
