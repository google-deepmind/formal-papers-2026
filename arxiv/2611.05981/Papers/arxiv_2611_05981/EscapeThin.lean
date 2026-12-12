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
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Poisson padding for the planted local formula

In Lemma 4.11(ii), the observable ignores clauses outside a specified set.
Pad each experiment with a dummy draw of the other's rate. The two padded
one-step operators then agree on every observable invariant under insertion
of an ignored clause. Expanding their powers gives the Cauchy product of
the original Poisson average and the total mass of the dummy count.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Augmentation ProbabilityTheory
open scoped NNReal

variable {C : Type*} [Fintype C] {w v : C → ℝ} {r s : ℝ≥0}

private abbrev Operator (C : Type*) := Module.End ℝ (Multiset C → ℝ)

/-- Insert one clause in the observable and average over its value. -/
private noncomputable def sample (w : C → ℝ) : Operator C :=
  ∑ c, w c • LinearMap.funLeft ℝ ℝ (fun S : Multiset C ↦ {c} + S)

private theorem sample_apply (w : C → ℝ) (F : Multiset C → ℝ) (S : Multiset C) :
    sample w F S = ∑ c, w c * F ({c} + S) := by
  simp only [sample, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, LinearMap.funLeft_apply]

private theorem sample_pow (w : C → ℝ) (F : Multiset C → ℝ) (j : ℕ) :
    (sample w ^ j) F 0 = fixedMass w F j := by
  induction j generalizing F with
  | zero => simp [fixedMass, bag]
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, show sample w F =
      (fun S ↦ ∑ c, w c * F ({c} + S)) from funext (sample_apply w F)]
    apply mul_left_cancel₀ (show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity)
    rw [← mark_one w (fun S _ ↦ F S) j, fixedMass, mul_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm]

private theorem padded_expansion (r s : ℝ) (w : C → ℝ) (F : Multiset C → ℝ) (n : ℕ) :
    ((r • sample w + s • (1 : Operator C)) ^ n) F 0 =
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (r ^ j * (s ^ (n - j) * fixedMass w F j)) := by
  have hc : Commute (r • sample w) (s • (1 : Operator C)) := (Commute.one_right _).smul_right s
  rw [hc.add_pow, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, Pi.smul_apply, nsmul_eq_mul,
    mul_apply_eq_comp, smul_pow, smul_pow, one_pow, LinearMap.smul_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    sample_pow]

private theorem poisson_total (r : ℝ≥0) :
    HasSum (fun j ↦ (poissonMeasure r).real {j}) 1 := by
  simp only [poissonMeasure_real_singleton]
  exact hasSum_one_poissonMeasure r

/-- Give each Poisson draw an independent Poisson number of dummy steps. -/
private theorem padded_series (r s : ℝ≥0) (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1)
    {F : Multiset C → ℝ} (hf : ∀ S, F S ∈ Set.Icc (0 : ℝ) 1) :
    (∑' j, (poissonMeasure r).real {j} * fixedMass w F j) =
      ∑' n : ℕ, Real.exp (-r) * Real.exp (-s) / n.factorial *
        (((r : ℝ) • sample w + (s : ℝ) • (1 : Operator C)) ^ n) F 0 := by
  have hsum : Summable (fun j ↦ (poissonMeasure r).real {j} * fixedMass w F j) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (by positivity) (fixedMass_mem hw hw' hf j).1)
      (fun j ↦ mul_le_of_le_one_right (by positivity) (fixedMass_mem hw hw' hf j).2)
      (poisson_total r).summable
  rw [← mul_one (∑' j, (poissonMeasure r).real {j} * fixedMass w F j),
    ← (poisson_total s).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum.norm (poisson_total s).summable.norm]
  refine tsum_congr fun n ↦ ?_
  rw [padded_expansion, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton,
    Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hj))]
  field_simp

variable {P : C → Prop} {F : Multiset C → ℝ}

private theorem padded_step (hw' : ∑ c, w c = 1) (hv' : ∑ c, v c = 1)
    (he : ∀ c, P c → (r : ℝ) * w c = (s : ℝ) * v c)
    (hi : ∀ S c, ¬P c → F ({c} + S) = F S) :
    ((r : ℝ) • sample w + (s : ℝ) • (1 : Operator C)) F =
      ((s : ℝ) • sample v + (r : ℝ) • (1 : Operator C)) F := by
  funext S
  have hcenter (a : ℝ) (u : C → ℝ) (hu : ∑ c, u c = 1) :
      (∑ c, a * u c * (F ({c} + S) - F S)) = a * sample u F S - a * F S := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_assoc, ← mul_sum,
      sample_apply, hu, one_mul]
  have h : (∑ c, (r : ℝ) * w c * (F ({c} + S) - F S)) =
      ∑ c, (s : ℝ) * v c * (F ({c} + S) - F S) := by
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases hc : P c
    · rw [he c hc]
    · rw [hi S c hc, sub_self, mul_zero, mul_zero]
  rw [hcenter _ _ hw', hcenter _ _ hv'] at h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linarith only [h]

private theorem padded_pow (hw' : ∑ c, w c = 1) (hv' : ∑ c, v c = 1)
    (he : ∀ c, P c → (r : ℝ) * w c = (s : ℝ) * v c)
    (hi : ∀ S c, ¬P c → F ({c} + S) = F S) (n : ℕ) :
    (((r : ℝ) • sample w + (s : ℝ) • (1 : Operator C)) ^ n) F =
      (((s : ℝ) • sample v + (r : ℝ) • (1 : Operator C)) ^ n) F := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, padded_step hw' hv' he hi]
    apply ih
    intro S c hc
    have h : sample v F ({c} + S) = sample v F S := by
      rw [sample_apply, sample_apply]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [add_left_comm, hi _ c hc]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.add_apply,
      Pi.smul_apply, h, hi S c hc]

/-- Poisson padding. Equal intensities on active clauses give equal expectations
for every bounded observable unaffected by insertion of inactive clauses.
No positivity of either total rate is required. -/
theorem poisson_pad (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1)
    (hv : ∀ c, 0 ≤ v c) (hv' : ∑ c, v c = 1)
    (he : ∀ c, P c → (r : ℝ) * w c = (s : ℝ) * v c)
    (hf : ∀ S, F S ∈ Set.Icc (0 : ℝ) 1) (hi : ∀ S c, ¬P c → F ({c} + S) = F S) :
    (∑' j, (poissonMeasure r).real {j} * fixedMass w F j) =
      ∑' j, (poissonMeasure s).real {j} * fixedMass v F j := by
  rw [padded_series r s hw hw' hf, padded_series s r hv hv' hf]
  refine tsum_congr fun n ↦ ?_
  rw [mul_comm (Real.exp _), padded_pow hw' hv' he hi]

end

end Papers.arxiv_2611_05981.Escape
