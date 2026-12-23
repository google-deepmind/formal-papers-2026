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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Transfer from fixed tuples to tuples of uniform solutions

The counting argument in §2.3 applies to any finite family of solution sets. Here `p` is
the mass function of the formula, `S ω` its solution set and `B ω x` the probability of
the bad event after averaging any auxiliary randomness. The inequalities are homogeneous
in the weights when the cutoff parameters are fixed, so no normalization is needed.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

noncomputable section

variable {Ω X : Type*} [Fintype Ω] {r : ℕ}
  (p : Ω → ℝ) (S : Ω → Finset X) (B : Ω → (Fin r → X) → ℝ)

/-- The expected probability of the bad event under `r` independent uniform solutions,
restricted to formulas with at least `M / L` solutions (for positive `L`). An empty
solution set contributes zero, as in §2.1. -/
@[expose] def uniformEventMass (M L : ℝ) : ℝ :=
  ∑ ω with M ≤ L * (S ω).card ∧ (S ω).Nonempty,
    (p ω * ∑ x ∈ Fintype.piFinset (fun _ : Fin r ↦ S ω), B ω x) / (S ω).card ^ r

variable [DecidableEq X]

/-- Probability that all the coordinates of a fixed tuple are solutions. -/
@[expose] def tupleMass (x : Fin r → X) : ℝ :=
  ∑ ω with x ∈ Fintype.piFinset (fun _ ↦ S ω), p ω

/-- Joint probability that the tuple consists of solutions and the bad event occurs. -/
@[expose] def tupleEventMass (x : Fin r → X) : ℝ :=
  ∑ ω with x ∈ Fintype.piFinset (fun _ ↦ S ω), p ω * B ω x

theorem tupleEventMass_nonneg (hp : ∀ ω, 0 ≤ p ω)
    (hB : ∀ ω x, B ω x ∈ Set.Icc (0 : ℝ) 1) (x : Fin r → X) :
    0 ≤ tupleEventMass p S B x :=
  sum_nonneg fun ω _ ↦ mul_nonneg (hp ω) (hB ω x).1

section
variable [Fintype X]

/-- Counting ordered solution tuples by the formula or by the tuple gives the same mass. -/
theorem sum_tupleEventMass :
    ∑ x, tupleEventMass p S B x =
      ∑ ω, p ω * ∑ x ∈ Fintype.piFinset (fun _ : Fin r ↦ S ω), B ω x := by
  simp only [tupleEventMass, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun ω _ ↦ by rw [sum_ite_mem, univ_inter, mul_sum]

/-- The total mass of ordered solution tuples is the corresponding solution-count moment. -/
theorem sum_tupleMass (r : ℕ) :
    ∑ x : Fin r → X, tupleMass p S x = ∑ ω, p ω * ((S ω).card : ℝ) ^ r := by
  simpa only [tupleEventMass, tupleMass, mul_one, sum_const, Fintype.card_piFinset_const,
    nsmul_eq_mul, Nat.cast_pow] using
    sum_tupleEventMass p S (fun _ (_ : Fin r → X) ↦ 1)

end

variable [Finite X]
variable {p S B} {b M L : ℝ}

/-- Lemma 2.9, moment reduction for any tuple size. The conditional bound is needed only
for tuples whose conditioning event has positive probability. -/
theorem uniformTransfer_moment (hp : ∀ ω, 0 ≤ p ω) (hB : ∀ ω x, B ω x ∈ Set.Icc (0 : ℝ) 1)
    (hM : 0 < M) (hL : 0 < L)
    (hcond : ∀ x, 0 < tupleMass p S x → tupleEventMass p S B x / tupleMass p S x ≤ b) :
    uniformEventMass p S B M L ≤
      b * (L / M) ^ r * ∑ ω, p ω * ((S ω).card : ℝ) ^ r := by
  let := Fintype.ofFinite X
  have hfixed (x : Fin r → X) : tupleEventMass p S B x ≤ b * tupleMass p S x := by
    rcases (show 0 ≤ tupleMass p S x from sum_nonneg fun ω _ ↦ hp ω).eq_or_lt with hz | hpos
    · have hle : tupleEventMass p S B x ≤ tupleMass p S x :=
        sum_le_sum fun ω _ ↦ mul_le_of_le_one_right (hp ω) (hB ω x).2
      rw [← hz, mul_zero]
      exact hle.trans_eq hz.symm
    · exact (div_le_iff₀ hpos).mp (hcond x hpos)
  let w (ω : Ω) := p ω * ∑ x ∈ Fintype.piFinset (fun _ : Fin r ↦ S ω), B ω x
  have hw (ω : Ω) : 0 ≤ w ω := mul_nonneg (hp ω) (sum_nonneg fun x _ ↦ (hB ω x).1)
  have hpow : 0 ≤ (L / M) ^ r := pow_nonneg (div_pos hL hM).le _
  calc
    uniformEventMass p S B M L ≤
        ∑ ω with M ≤ L * (S ω).card ∧ (S ω).Nonempty, (L / M) ^ r * w ω := by
      refine sum_le_sum fun ω hω ↦ ?_
      have ht : M / L ≤ ((S ω).card : ℝ) :=
        (div_le_iff₀ hL).mpr ((mem_filter.mp hω).2.1.trans_eq (mul_comm _ _))
      calc
        w ω / ((S ω).card : ℝ) ^ r ≤ w ω / (M / L) ^ r :=
          div_le_div_of_nonneg_left (hw ω) (pow_pos (div_pos hM hL) _)
            (pow_le_pow_left₀ (div_pos hM hL).le ht _)
        _ = (L / M) ^ r * w ω := by rw [div_eq_mul_inv, ← inv_pow, inv_div, mul_comm]
    _ ≤ ∑ ω, (L / M) ^ r * w ω :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ ↦ mul_nonneg hpow (hw ω)
    _ = (L / M) ^ r * ∑ x, tupleEventMass p S B x := by rw [← mul_sum, sum_tupleEventMass]
    _ ≤ (L / M) ^ r * ∑ x : Fin r → X, b * tupleMass p S x :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ hfixed x) hpow
    _ = _ := by rw [← mul_sum, sum_tupleMass, mul_left_comm, ← mul_assoc]

/-- The one-assignment conclusion of Lemma 2.9. Here `M` is the expected number of
solutions and `L` is any positive cutoff factor, in particular the paper's `L_Z`. -/
theorem uniformTransfer_one {B : Ω → (Fin 1 → X) → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hB : ∀ ω x, B ω x ∈ Set.Icc (0 : ℝ) 1)
    (hM : 0 < M) (hL : 0 < L) (hmean : ∑ ω, p ω * (S ω).card = M)
    (hcond : ∀ x, 0 < tupleMass p S x → tupleEventMass p S B x / tupleMass p S x ≤ b) :
    uniformEventMass p S B M L ≤ b * L := by
  have h := uniformTransfer_moment hp hB hM hL hcond
  simp only [pow_one, hmean, mul_assoc, div_mul_cancel₀ _ hM.ne'] at h
  exact h

end

end

end Papers.arxiv_2611_05981
