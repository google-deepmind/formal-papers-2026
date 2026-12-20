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

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The one-step marginal update

We first condition on all child marginals. Averaging the literal signs gives
an identity independent of those marginals. Then we average the degree with
the Poisson law. The clause width in this file is `d + 1`.
-/

namespace Papers.arxiv_2611_05981

public section

namespace TreeUpdate

open Finset ProbabilityTheory
open scoped NNReal

noncomputable section

variable {d N : ℕ}

/-- The root value falsifying this literal, followed by the falsifying values
of the children. All `2^(d+1)` choices have the same probability. -/
abbrev Signs (d : ℕ) := Bool × (Fin d → Bool)

/-- Probability of the sign-selected child value. -/
@[expose] def signed (q : ℝ) (s : Bool) : ℝ := if s then q else 1 - q

/-- The probability of satisfying one clause for a specified root value. -/
@[expose] def factor (b : Bool) (q : Fin d → ℝ) (s : Signs d) : ℝ :=
  if s.1 = b then 1 - ∏ i, signed (q i) (s.2 i) else 1

/-- Root weights `W_b` of Definitions 4.1 and 6.3. -/
@[expose] def weight (b : Bool) (q : Fin N → Fin d → ℝ) (s : Fin N → Signs d) : ℝ :=
  ∏ j, factor b (q j) (s j)

/-- The normalizer `F` is twice the acceptance probability. -/
@[expose] def normalizer (q : Fin N → Fin d → ℝ) (s : Fin N → Signs d) : ℝ :=
  weight false q s + weight true q s

/-- Posterior root marginal. Use the null-event convention of Definition 6.3. -/
@[expose] def posterior (q : Fin N → Fin d → ℝ) (s : Fin N → Signs d) : ℝ :=
  if normalizer q s = 0 then 1 / 2 else weight true q s / normalizer q s

theorem sum_factor (b : Bool) (q : Fin d → ℝ) :
    ∑ s : Signs d, factor b q s = (2 : ℝ) ^ (d + 1) - 1 := by
  have he : ∑ a : Fin d → Bool, ∏ i, signed (q i) (a i) = (1 : ℝ) := by
    rw [← Fintype.prod_sum (fun i t => signed (q i) t)]
    simp [signed]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;>
    simp [factor, sum_sub_distrib, he, pow_succ] <;> ring

theorem sum_weight (b : Bool) (q : Fin N → Fin d → ℝ) :
    ∑ s : Fin N → Signs d, weight b q s = ((2 : ℝ) ^ (d + 1) - 1) ^ N := by
  unfold weight
  rw [← Fintype.prod_sum (fun j s => factor b (q j) s)]
  simp only [sum_factor, prod_const, card_fin]

/-- Conditional on arbitrary child marginals and degree, the mean acceptance
probability is the same as for fair independent assignments. -/
theorem mean_acceptance (q : Fin N → Fin d → ℝ) :
    (∑ s : Fin N → Signs d, normalizer q s / 2) / Fintype.card (Fin N → Signs d) =
      (1 - ((2 : ℝ) ^ (d + 1))⁻¹) ^ N := by
  rw [← sum_div, normalizer_sum, Fintype.card_fun, Fintype.card_fin]
  simp only [Signs, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (2 : ℝ) * 2 ^ d = 2 ^ (d + 1) by ring, add_self_div_two, ← div_pow]
  congr 1
  rw [sub_div, div_self (by positivity), one_div]
where
  normalizer_sum : ∑ s, normalizer q s = ((2 : ℝ) ^ (d + 1) - 1) ^ N +
      ((2 : ℝ) ^ (d + 1) - 1) ^ N := by
    simp only [normalizer, sum_add_distrib, sum_weight]

/-- The accepted degree parameter `(2^(d+1) - 1) λ`. -/
@[expose] def acceptedRate (d : ℕ) (a : ℝ≥0) : ℝ≥0 :=
  ⟨((2 : ℝ) ^ (d + 1) - 1) * a, mul_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) a.coe_nonneg⟩

/-- The joint probability of acceptance and degree `N` factors exactly.
This gives the accepted Poisson law after dividing by the positive acceptance rate. -/
theorem accepted_degree (a : ℝ≥0) (q : Fin N → Fin d → ℝ) :
    (poissonMeasure (2 ^ (d + 1) * a)).real {N} *
      ((∑ s : Fin N → Signs d, normalizer q s / 2) / Fintype.card (Fin N → Signs d)) =
    Real.exp (-a : ℝ) * (poissonMeasure (acceptedRate d a)).real {N} := by
  rw [mean_acceptance, poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  have hr : (acceptedRate d a : ℝ) = (2 ^ (d + 1) - 1) * (a : ℝ) := rfl
  simp only [hr, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  have he : -((2 : ℝ) ^ (d + 1) * a) = -(a : ℝ) + -((2 ^ (d + 1) - 1) * (a : ℝ)) := by
    ring
  rw [he, Real.exp_add, div_mul_eq_mul_div, mul_assoc, ← mul_pow]
  have hc : (2 : ℝ) ^ (d + 1) * a * (1 - (2 ^ (d + 1) : ℝ)⁻¹) =
      (2 ^ (d + 1) - 1) * (a : ℝ) := by
    field_simp
  rw [hc]
  ring

/-- The acceptance calculation of §4.1 for arbitrary arrays of child marginals
conditional on each degree. The series is convergent, even at zero rate. -/
theorem acceptance_hasSum (a : ℝ≥0) (q : ∀ N, Fin N → Fin d → ℝ) :
    HasSum (fun N => (poissonMeasure (2 ^ (d + 1) * a)).real {N} *
      ((∑ s : Fin N → Signs d, normalizer (q N) s / 2) / Fintype.card (Fin N → Signs d)))
      (Real.exp (-a : ℝ)) := by
  simp only [accepted_degree]
  simp only [poissonMeasure_real_singleton]
  simpa only [mul_one] using
    (hasSum_one_poissonMeasure (acceptedRate d a)).mul_left (Real.exp (-a : ℝ))

private theorem unit_prod {ι : Type} (f : ι → ℝ) (s : Finset ι)
    (h : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) : (∏ i ∈ s, f i) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact ⟨mul_nonneg (h i).1 ih.1, (mul_le_of_le_one_left ih.1 (h i).2).trans ih.2⟩

theorem signed_mem {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (s : Bool) :
    signed q s ∈ Set.Icc (0 : ℝ) 1 := by
  cases s
  · exact ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
  · exact hq

theorem weight_mem (b : Bool) (q : Fin N → Fin d → ℝ) (s : Fin N → Signs d)
    (hq : ∀ j i, q j i ∈ Set.Icc (0 : ℝ) 1) : weight b q s ∈ Set.Icc (0 : ℝ) 1 := by
  apply unit_prod
  intro j
  unfold factor
  split
  · have hp := unit_prod (fun i => signed (q j i) ((s j).2 i)) univ
      (fun i => signed_mem (hq j i) _)
    exact ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  · simp

theorem acceptance_mem (q : Fin N → Fin d → ℝ) (s : Fin N → Signs d)
    (hq : ∀ j i, q j i ∈ Set.Icc (0 : ℝ) 1) : normalizer q s / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := weight_mem true q s hq
  obtain ⟨h₃, h₄⟩ := weight_mem false q s hq
  unfold normalizer
  constructor <;> linarith

/-- Every root value has positive weight for interior marginals and a
positive number of children per clause, including a root of degree zero. -/
theorem weight_pos (hd : 0 < d) (b : Bool) (q : Fin N → Fin d → ℝ)
    (s : Fin N → Signs d) (hq : ∀ j i, q j i ∈ Set.Ioo (0 : ℝ) 1) :
    0 < weight b q s := by
  apply prod_pos
  intro j _
  unfold factor
  split
  · let i : Fin d := ⟨0, hd⟩
    let f := fun t => signed (q j t) ((s j).2 t)
    have hmem (t : Fin d) : f t ∈ Set.Icc (0 : ℝ) 1 :=
      signed_mem ⟨(hq j t).1.le, (hq j t).2.le⟩ _
    have hlt : f i < 1 := by
      unfold f signed
      split
      · exact (hq j i).2
      · exact sub_lt_self _ (hq j i).1
    apply sub_pos.mpr
    rw [← mul_prod_erase _ f (mem_univ i)]
    exact (mul_le_of_le_one_right (hmem i).1 (unit_prod f _ hmem).2).trans_lt hlt
  · exact zero_lt_one

/-- The ordinary marginal in Definition 6.3 is strictly interior. -/
theorem posterior_mem (hd : 0 < d) (q : Fin N → Fin d → ℝ) (s : Fin N → Signs d)
    (hq : ∀ j i, q j i ∈ Set.Ioo (0 : ℝ) 1) : posterior q s ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 := weight_pos hd false q s hq
  have h1 := weight_pos hd true q s hq
  have h : 0 < normalizer q s := add_pos h0 h1
  rw [posterior, ite_eq_right h.ne']
  exact ⟨div_pos h1 h, (div_lt_one h).mpr (lt_add_of_pos_left _ h0)⟩

/-- Inverting all root signs swaps the two weights and leaves the acceptance
probability unchanged. -/
theorem invert_root (q : Fin N → Fin d → ℝ) (s : Fin N → Signs d) :
    let t := fun j => (!(s j).1, (s j).2)
    normalizer q t = normalizer q s ∧ posterior q t = 1 - posterior q s := by
  intro t
  have hw (b : Bool) : weight b q t = weight (!b) q s := by
    apply prod_congr rfl
    intro j _
    simp only [factor, t]
    cases (s j).1 <;> cases b <;> rfl
  have hn : normalizer q t = normalizer q s := by
    simp only [normalizer, hw, Bool.not_false, Bool.not_true, add_comm]
  refine ⟨hn, ?_⟩
  rw [posterior, posterior, hn, hw, Bool.not_true]
  split
  · norm_num
  next h =>
    field_simp
    unfold normalizer
    ring

end

end TreeUpdate

end

end Papers.arxiv_2611_05981
