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

public import Papers.arxiv_2611_05981.RowSplitMark
public import Papers.arxiv_2611_05981.RepairFailure
public import Papers.arxiv_2611_05981.ForwardForcingPoisson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The count and conditional tuple distribution in a fresh row

First iterate the marked-occurrence recurrence. Then sum over all row
sizes to identify the mass at size zero. The latter normalization does
not require dividing by the probability of the previous exploration.
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Row

public section

noncomputable section

open Finset ProbabilityTheory Augmentation

variable {n k : ℕ}

variable (P : RandomClause n k → Prop) [DecidablePred P]
  (A : Multiset (RandomClause n k) → Prop) [DecidablePred A]

private theorem tuple_step (j : ℕ) (f : Multiset (RandomClause n k) → ℝ) :
    (∑ d : Fin (j + 1) → {c // P c}, f (bag (fun i ↦ (d i).val))) =
      ∑ c : {c // P c}, ∑ d : Fin j → {c // P c}, f ({c.val} + bag (fun i ↦ (d i).val)) := by
  symm
  rw [← Fintype.sum_prod_type (fun p : {c // P c} × (Fin j → {c // P c}) ↦
    f ({p.1.val} + bag (fun i ↦ (p.2 i).val)))]
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (j + 1) ↦ {c // P c})) _ _ ?_
  rintro ⟨c, d⟩
  simp only [bag, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem slice_zero (hkn : k ≤ n) (m : ℕ) (f : Multiset (RandomClause n k) → ℝ) :
    poissonMass (clauseWeight hkn) (slice P A 0 f) m =
      poissonMass (clauseWeight hkn) (slice P A 0 (fun _ ↦ 1)) m * f 0 := by
  have he (S : Multiset (RandomClause n k)) :
      slice P A 0 f S = slice P A 0 (fun _ ↦ 1) S * f 0 := by
    by_cases h : S.filter P = 0
    · simp [slice, h]
    · simp [slice, Multiset.card_eq_zero, h]
  simp only [poissonMass, fixedMass, he, ← mul_assoc, ← sum_mul, tsum_mul_right]

private theorem slice_iterate (hkn : k ≤ n) (m : ℕ)
    (hA : ∀ S c, P c → (A ({c} + S) ↔ A S)) (j : ℕ)
    {f : Multiset (RandomClause n k) → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1) :
    poissonMass (clauseWeight hkn) (slice P A j f) m =
      poissonMass (clauseWeight hkn) (slice P A 0 (fun _ ↦ 1)) m *
        ((m * (Fintype.card (RandomClause n k) : ℝ)⁻¹) ^ j / j.factorial) *
          ∑ d : Fin j → {c // P c}, f (bag (fun i ↦ (d i).val)) := by
  induction j generalizing f with
  | zero => simp [slice_zero P A hkn m f, bag]
  | succ j ih =>
    apply mul_left_cancel₀ (by positivity : ((j + 1 : ℕ) : ℝ) ≠ 0)
    rw [slice_step P A hkn m j hA hf, tuple_step]
    simp only [fun c : {c // P c} ↦ ih (f := fun B ↦ f ({c.val} + B))
      (fun _ ↦ hf _), ← mul_sum]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp

private theorem partition_fixed (hkn : k ≤ n) (l : ℕ) :
    HasSum (fun j ↦ fixedMass (clauseWeight hkn) (slice P A j (fun _ ↦ 1)) l)
      (fixedMass (clauseWeight hkn) (fun S ↦ if A S then 1 else 0) l) := by
  have he (S : Multiset (RandomClause n k)) :
      HasSum (fun j ↦ slice P A j (fun _ ↦ 1) S) (if A S then 1 else 0) := by
    simpa only [slice, eq_comm] using
      hasSum_ite_eq ((S.filter P).card) (if A S then (1 : ℝ) else 0)
  exact hasSum_sum (s := univ) (fun d _ ↦ (he (bag d)).mul_left (∏ i, clauseWeight hkn (d i)))

/-- Partition the event on previously exposed rows by the fresh row size. -/
theorem partition_risk (hkn : k ≤ n) (m : ℕ) :
    (∑' j, poissonMass (clauseWeight hkn) (slice P A j (fun _ ↦ 1)) m) =
      risk hkn m A := by
  let f (l j : ℕ) := (poissonMeasure m).real {l} *
    fixedMass (clauseWeight hkn) (slice P A j (fun _ ↦ 1)) l
  have hw := fun c ↦ (clauseWeight_pos hkn c).le
  have ht := sum_clauseWeight hkn
  have hs (l : ℕ) := (partition_fixed P A hkn l).mul_left ((poissonMeasure m).real {l})
  have hp : 0 ≤ Function.uncurry f := fun ⟨l, j⟩ ↦
    mul_nonneg (by positivity) (fixedMass_mem hw ht
      (slice_mem P A j (f := fun _ ↦ 1) (by simp)) l).1
  have hsum : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg hp).mpr ⟨fun l ↦ (hs l).summable, ?_⟩
    refine (poissonMass_summable hw ht (f := fun S ↦ if A S then 1 else 0)
      (by intro S; split <;> simp) m).congr fun l ↦ (hs l).tsum_eq.symm
  rw [risk_eq]
  exact hsum.tsum_comm.trans (tsum_congr fun l ↦ (hs l).tsum_eq)

private theorem row_mean (hkn : k ≤ n) (m : ℕ) :
    (m : ℝ) * (∑ c, if P c then clauseWeight hkn c else 0) =
      m * (Fintype.card (RandomClause n k) : ℝ)⁻¹ * Fintype.card {c // P c} := by
  rw [marked_sum P]
  simp only [uniform_weight hkn, sum_const, card_univ, nsmul_eq_mul]
  ring

open ForwardForcing Real

private theorem empty_row (hkn : k ≤ n) (m : ℕ)
    (hA : ∀ S c, P c → (A ({c} + S) ↔ A S)) :
    poissonMass (clauseWeight hkn) (slice P A 0 (fun _ ↦ 1)) m =
      risk hkn m A * exp (-(m * (∑ c, if P c then clauseWeight hkn c else 0))) := by
  let μ := m * (∑ c, if P c then clauseWeight hkn c else 0)
  let v := poissonMass (clauseWeight hkn) (slice P A 0 (fun _ ↦ 1)) m
  have h (j : ℕ) :
      v * countMass μ j =
        poissonMass (clauseWeight hkn) (slice P A j (fun _ ↦ 1)) m * exp (-μ) := by
    rw [slice_iterate P A hkn m hA j (f := fun _ ↦ 1) (by simp)]
    simp only [v, countMass, μ, row_mean P hkn, mul_pow, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, nsmul_eq_mul, mul_one]
    ring
  have hh := ((count_total μ).mul_left v).tsum_eq
  simp only [h, tsum_mul_right, partition_risk P A, mul_one] at hh
  exact hh.symm

/-- Conditional on the previous event and row size, the row bag is
the multiset of an ordered tuple of independent uniform marked clauses. -/
theorem slice_mass (hkn : k ≤ n) (m : ℕ)
    (hA : ∀ S c, P c → (A ({c} + S) ↔ A S)) (hp : 0 < Fintype.card {c // P c}) (j : ℕ)
    {f : Multiset (RandomClause n k) → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1) :
    poissonMass (clauseWeight hkn) (slice P A j f) m =
      risk hkn m A * countMass (m * (∑ c, if P c then clauseWeight hkn c else 0)) j *
        ((∑ d : Fin j → {c // P c}, f (bag (fun i ↦ (d i).val))) /
          (Fintype.card {c // P c} : ℝ) ^ j) := by
  rw [slice_iterate P A hkn m hA j hf, empty_row P A hkn m hA, countMass,
    row_mean P hkn m, mul_pow _ (Fintype.card {c // P c} : ℝ)]
  field_simp

end

end

end Papers.arxiv_2611_05981.LocalRepair.Row
