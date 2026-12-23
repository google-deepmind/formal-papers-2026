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

public import Papers.arxiv_2611_05981.PoissonComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Deleting one marked occurrence from a Poisson formula

A direct counting version of the Poisson thinning argument of Lemma 7.7(ii).
We count each possible distinguished occurrence, then put it first by exchangeability.
The Poisson recurrence cancels the number of choices. This works for marks chosen
using the entire draw if the one-clause insertion estimate holds.
-/

namespace Papers.arxiv_2611_05981.Augmentation

public section

open Finset ProbabilityTheory
open scoped NNReal

variable {C : Type*} [Fintype C] {w : C → ℝ} {m : ℕ} {μ : ℝ}

/-- Distinguishing one of the occurrences in an iid sample. -/
theorem mark_one (w : C → ℝ) (f : Multiset C → C → ℝ) (j : ℕ) :
    (∑ d : Fin (j + 1) → C, (∏ i, w (d i)) * ∑ i, f (bag d) (d i)) =
      ((j + 1 : ℕ) : ℝ) * fixedMass w (fun S ↦ ∑ c, w c * f ({c} + S) c) j := by
  have h (i : Fin (j + 1)) :
      (∑ d : Fin (j + 1) → C, (∏ l, w (d l)) * f (bag d) (d i)) =
        ∑ d : Fin (j + 1) → C, (∏ l, w (d l)) * f (bag d) (d 0) := by
    let e := Equiv.swap i (0 : Fin (j + 1))
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl C)) _ _ fun d ↦ ?_
    have h0 : e.symm 0 = i := by simp [e]
    have hb : bag ((e.arrowCongr (Equiv.refl C)) d) = bag d :=
      e.symm.sum_comp (fun a ↦ ({d a} : Multiset C))
    rw [hb, show (∏ l, w ((e.arrowCongr (Equiv.refl C) d) l)) = ∏ l, w (d l) from
      e.symm.prod_comp (fun a ↦ w (d a))]
    simp [Equiv.arrowCongr_apply, h0]
  simp only [mul_sum]
  rw [sum_comm]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  simp only [fixedMass, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun d : Fin j → C ↦
    fun c ↦ (∏ i, w (d i)) * (w c * f ({c} + bag d) c))]
  rw [← Fintype.sum_prod_type (fun p : C × (Fin j → C) ↦
    (∏ i, w (p.2 i)) * (w p.1 * f ({p.1} + bag p.2) p.1))]
  symm
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (j + 1) ↦ C)) _ _ ?_
  rintro ⟨c, d⟩
  simp only [bag, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_assoc, mul_left_comm]

private theorem poisson_step (m : ℝ≥0) (j : ℕ) :
    (poissonMeasure m).real {j + 1} * ((j + 1 : ℕ) : ℝ) =
      (poissonMeasure m).real {j} * m := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  field_simp

private theorem fixed_mark_le {m : ℝ≥0} (hw : ∀ c, 0 ≤ w c) (g g' : Multiset C → ℝ)
    (f : Multiset C → C → ℝ) (r : ℕ)
    (hmark : ∀ (l : ℕ) (d : Fin l → C), (r + 1 : ℝ) * g' (bag d) ≤ ∑ i, f (bag d) (d i))
    (hins : ∀ S, m * (∑ c, w c * f ({c} + S) c) ≤ μ * g S) (j : ℕ) :
    (r + 1 : ℝ) * ((poissonMeasure m).real {j + 1} * fixedMass w g' (j + 1)) ≤
      μ * ((poissonMeasure m).real {j} * fixedMass w g j) := by
  have h : (r + 1 : ℝ) * fixedMass w g' (j + 1) ≤
      ((j + 1 : ℕ) : ℝ) * fixedMass w (fun S ↦ ∑ c, w c * f ({c} + S) c) j := by
    rw [← mark_one, fixedMass, mul_sum]
    refine sum_le_sum fun d _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hmark _ d) (prod_nonneg fun _ _ ↦ hw _)
  rw [mul_left_comm]
  have hp : 0 ≤ (poissonMeasure m).real {j + 1} := by positivity
  refine (mul_le_mul_of_nonneg_left h hp).trans ?_
  rw [← mul_assoc, poisson_step, mul_assoc, mul_left_comm μ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [fixedMass, fixedMass, mul_sum, mul_sum]
  refine sum_le_sum fun d _ ↦ ?_
  rw [mul_left_comm, mul_left_comm μ]
  exact mul_le_mul_of_nonneg_left (hins _) (prod_nonneg fun _ _ ↦ hw _)

/-- A tail bound for a family of events admitting a deletion argument. Each
sample in event `r+1` contributes at least `r+1` marks. Summing over a newly
inserted mark costs at most `μ` times the rate of event `r`. -/
theorem poisson_deletion_tail_real (m : ℝ≥0)
    (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1) (hμ : 0 ≤ μ)
    (g : ℕ → Multiset C → ℝ) (hg : ∀ r S, g r S ∈ Set.Icc (0 : ℝ) 1)
    (f : ℕ → Multiset C → C → ℝ)
    (hmark : ∀ (r l : ℕ) (d : Fin l → C),
      (r + 1 : ℝ) * g (r + 1) (bag d) ≤ ∑ i, f r (bag d) (d i))
    (hins : ∀ r S, m * (∑ c, w c * f r ({c} + S) c) ≤ μ * g r S) (r : ℕ) :
    (∑' j, (poissonMeasure m).real {j} * fixedMass w (g r) j) ≤ μ ^ r / r.factorial := by
  have ht : HasSum (fun j : ℕ ↦ (poissonMeasure m).real {j}) 1 := by
    simp only [poissonMeasure_real_singleton]
    exact hasSum_one_poissonMeasure m
  have hs (i : ℕ) : Summable fun j ↦ (poissonMeasure m).real {j} * fixedMass w (g i) j :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (by positivity) (fixedMass_mem hw hw' (hg i) j).1)
      (fun j ↦ mul_le_of_le_one_right (by positivity) (fixedMass_mem hw hw' (hg i) j).2)
      ht.summable
  induction r with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one]
    refine (Summable.tsum_le_tsum ?_ (hs 0) ht.summable).trans_eq ht.tsum_eq
    exact fun j ↦ mul_le_of_le_one_right (by positivity) (fixedMass_mem hw hw' (hg 0) j).2
  | succ r ih =>
    have h0 : fixedMass w (g (r + 1)) 0 = 0 := by
      have h := hmark r 0 Fin.elim0
      simp [bag] at h
      have hz : g (r + 1) 0 ≤ 0 := le_of_not_gt fun hh ↦
        h.not_gt (mul_pos (by positivity) hh)
      have he := hz.antisymm (hg (r + 1) 0).1
      simp [fixedMass, bag, he]
    have step : (r + 1 : ℝ) * (∑' j, (poissonMeasure m).real {j} *
        fixedMass w (g (r + 1)) j) ≤ μ * (∑' j, (poissonMeasure m).real {j} *
          fixedMass w (g r) j) := by
      rw [(hs (r + 1)).tsum_eq_zero_add, h0, mul_zero, zero_add]
      have ht := (summable_nat_add_iff 1).mpr (hs (r + 1))
      rw [← ht.tsum_mul_left, ← (hs r).tsum_mul_left]
      exact Summable.tsum_le_tsum (fixed_mark_le hw _ _ _ r (hmark r) (hins r))
        (ht.mul_left _) ((hs r).mul_left _)
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < r + 1)
    refine (step.trans (mul_le_mul_of_nonneg_left ih hμ)).trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp

/-- Specialization of the deletion estimate to an integer Poisson mean. -/
theorem poisson_deletion_tail (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1) (hμ : 0 ≤ μ)
    (g : ℕ → Multiset C → ℝ) (hg : ∀ r S, g r S ∈ Set.Icc (0 : ℝ) 1)
    (f : ℕ → Multiset C → C → ℝ)
    (hmark : ∀ (r l : ℕ) (d : Fin l → C),
      (r + 1 : ℝ) * g (r + 1) (bag d) ≤ ∑ i, f r (bag d) (d i))
    (hins : ∀ r S, m * (∑ c, w c * f r ({c} + S) c) ≤ μ * g r S) (r : ℕ) :
    poissonMass w (g r) m ≤ μ ^ r / r.factorial := by
  refine poisson_deletion_tail_real (m : ℝ≥0) hw hw' hμ g hg f hmark ?_ r
  simpa only [NNReal.coe_natCast] using hins

end

end Papers.arxiv_2611_05981.Augmentation
