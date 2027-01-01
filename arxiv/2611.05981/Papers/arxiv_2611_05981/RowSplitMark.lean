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

public import Papers.arxiv_2611_05981.PoissonDeletion
import Papers.arxiv_2611_05981.RepairForcingBag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marking one occurrence in a fresh forcing row

The predicate `P` defines the clauses belonging to the fresh row. The event `A`
depends only on the other rows. Distinguish one of the occurrences satisfying
`P` and delete it. All formulas are multisets so repeated clauses keep their
multiplicities.
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Row

public section

noncomputable section

open Finset ProbabilityTheory Augmentation

variable {n k : ℕ}

/-- Integrate a test of a row of size exactly `j` on the event `A`. -/
@[expose] def slice (P : RandomClause n k → Prop) [DecidablePred P]
    (A : Multiset (RandomClause n k) → Prop) [DecidablePred A] (j : ℕ)
    (f : Multiset (RandomClause n k) → ℝ) (S : Multiset (RandomClause n k)) : ℝ :=
  if (S.filter P).card = j then if A S then f (S.filter P) else 0 else 0

variable (P : RandomClause n k → Prop) [DecidablePred P]
  (A : Multiset (RandomClause n k) → Prop) [DecidablePred A]

theorem slice_mem (j : ℕ) {f : Multiset (RandomClause n k) → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1)
    (S : Multiset (RandomClause n k)) : slice P A j f S ∈ Set.Icc (0 : ℝ) 1 := by
  unfold slice
  split_ifs
  · exact hf _
  all_goals simp

/-- Convert a marked sum to a sum over the subtype. -/
theorem marked_sum (f : RandomClause n k → ℝ) :
    (∑ c, if P c then f c else 0) = ∑ c : {c // P c}, f c.val := by
  rw [← sum_filter]
  exact sum_subtype _ (fun _ ↦ by simp) _

private theorem mark_count (j : ℕ) (f : Multiset (RandomClause n k) → ℝ)
    {l : ℕ} (d : FormulaDraw n k l) :
    (∑ i, if P (d i) then slice P A j f (bag d) else 0) =
      j * slice P A j f (bag d) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← countP_bag P d, Multiset.countP_eq_card_filter]
  by_cases h : ((bag d).filter P).card = j
  · rw [h]
  · simp [slice, h]

private theorem insert_slice (hA : ∀ S c, P c → (A ({c} + S) ↔ A S))
    (j : ℕ) (f : Multiset (RandomClause n k) → ℝ)
    (S : Multiset (RandomClause n k)) (c : {c // P c}) :
    slice P A (j + 1) f ({c.val} + S) =
      slice P A j (fun B ↦ f ({c.val} + B)) S := by
  simp only [slice, hA S c.val c.property]
  simp [c.property]

theorem uniform_weight (hkn : k ≤ n) (c : RandomClause n k) :
    clauseWeight hkn c = (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
  simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)

private theorem fixed_mark (hkn : k ≤ n) (hA : ∀ S c, P c → (A ({c} + S) ↔ A S))
    (j : ℕ) (f : Multiset (RandomClause n k) → ℝ) (l : ℕ) :
    ((j + 1 : ℕ) : ℝ) * fixedMass (clauseWeight hkn) (slice P A (j + 1) f) (l + 1) =
      ((l + 1 : ℕ) : ℝ) * ((Fintype.card (RandomClause n k) : ℝ)⁻¹ *
        ∑ c : {c // P c}, fixedMass (clauseWeight hkn)
          (slice P A j (fun B ↦ f ({c.val} + B))) l) := by
  let g (S : Multiset (RandomClause n k)) (c : RandomClause n k) :=
    if P c then slice P A (j + 1) f S else 0
  have hm := mark_one (clauseWeight hkn) g l
  simp only [g, mark_count, mul_ite, mul_zero] at hm
  calc
    _ = ∑ d : FormulaDraw n k (l + 1), (∏ i, clauseWeight hkn (d i)) *
          (((j + 1 : ℕ) : ℝ) * slice P A (j + 1) f (bag d)) := by
        rw [fixedMass, mul_sum]
        exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    _ = _ := by
        rw [hm]
        congr 1
        simp only [fixedMass, marked_sum P, insert_slice P A hA, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
        rw [mul_left_comm, uniform_weight]

private theorem step_count (m j : ℕ) :
    (poissonMeasure m).real {j + 1} * ((j + 1 : ℕ) : ℝ) =
      (poissonMeasure m).real {j} * m := by
  simp only [poissonMeasure_real_singleton, NNReal.coe_natCast, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  field_simp

/-- Removing a distinguished occurrence costs the intensity of one clause.
The earlier event `A` is preserved because it ignores this row. -/
theorem slice_step (hkn : k ≤ n) (m j : ℕ) (hA : ∀ S c, P c → (A ({c} + S) ↔ A S))
    {f : Multiset (RandomClause n k) → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1) :
    ((j + 1 : ℕ) : ℝ) * poissonMass (clauseWeight hkn) (slice P A (j + 1) f) m =
      (m * (Fintype.card (RandomClause n k) : ℝ)⁻¹) *
        ∑ c : {c // P c},
          poissonMass (clauseWeight hkn) (slice P A j (fun B ↦ f ({c.val} + B))) m := by
  have hw := fun c ↦ (clauseWeight_pos hkn c).le
  have ht := sum_clauseWeight hkn
  have hs := poissonMass_summable hw ht (slice_mem P A (j + 1) hf) m
  have h0 : fixedMass (clauseWeight hkn) (slice P A (j + 1) f) 0 = 0 := by
    simp [fixedMass, slice, bag]
  have hc (c : {c // P c}) (_ : c ∈ univ) := poissonMass_summable hw ht
    (slice_mem P A j (f := fun B ↦ f ({c.val} + B)) (fun _ ↦ hf _)) m
  unfold poissonMass
  rw [hs.tsum_eq_zero_add, h0, mul_zero, zero_add, ← Summable.tsum_finsetSum hc,
    ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro l
  rw [mul_left_comm, fixed_mark P A hkn hA, ← mul_assoc, step_count, ← mul_sum]
  ring

end

end

end Papers.arxiv_2611_05981.LocalRepair.Row
