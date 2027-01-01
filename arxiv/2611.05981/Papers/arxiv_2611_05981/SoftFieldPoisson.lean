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

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered Poisson samples with summable intensities

The intensity of each mark is its expected count. Summing over ordered
tuples at each length gives normalization and the exponential formula
without dividing by the total intensity, which can be zero.
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Finset

/-- A finite ordered list of points, indexed by its length. -/
abbrev Cloud (A : Type) := Σ j : ℕ, Fin j → A

variable {A : Type} {p a : A → ℝ}

/-- Probability of an ordered cloud with intensity function `p`. -/
@[expose] def weight (p : A → ℝ) (x : Cloud A) : ℝ :=
  Real.exp (-(∑' i, p i)) / x.1.factorial * ∏ i, p (x.2 i)

/-- Add the marks of all points, counting repetitions. -/
@[expose] def shift {M : Type} [AddCommMonoid M] (a : A → M) (x : Cloud A) : M :=
  ∑ i, a (x.2 i)

theorem weight_nonneg (hp : ∀ i, 0 ≤ p i) (x : Cloud A) : 0 ≤ weight p x :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ hp _)

private theorem tuples (hs : Summable p) (j : ℕ) :
    HasSum (fun x : Fin j → A ↦ ∏ i, p (x i)) ((∑' i, p i) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← (Fin.consEquiv (fun _ : Fin (j + 1) ↦ A)).hasSum_iff]
    refine (hs.hasSum.mul ih (summable_mul_of_summable_norm hs.norm
      ih.summable.norm)).congr_fun ?_
    rintro ⟨v, x⟩
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

/-- The total mass is one, including at zero intensity. -/
theorem weight_total (hp : ∀ i, 0 ≤ p i) (hs : Summable p) : HasSum (weight p) 1 := by
  let t := ∑' i, p i
  let g (j : ℕ) := Real.exp (-t) / j.factorial * t ^ j
  have hg : HasSum g 1 := by
    convert (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t)) using 1
    · funext j
      unfold g
      ring
    · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h (j : ℕ) : HasSum (fun x : Fin j → A ↦ weight p ⟨j, x⟩) (g j) :=
    (tuples hs j).mul_left _
  refine hg.sigma_of_hasSum h ((summable_sigma_of_nonneg (weight_nonneg hp)).mpr
    ⟨fun j ↦ (h j).summable, ?_⟩)
  simpa only [fun j ↦ (h j).tsum_eq] using hg.summable

/-- Exponential formula for a cloud of independent Poisson counts. -/
theorem weight_exp_sum (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (he : Summable (fun i ↦ p i * Real.exp (a i))) :
    HasSum (fun x ↦ weight p x * Real.exp (shift a x))
      (Real.exp (∑' i, p i * (Real.exp (a i) - 1))) := by
  let q (i : A) := p i * Real.exp (a i)
  have hq : ∀ i, 0 ≤ q i := fun i ↦ mul_nonneg (hp i) (Real.exp_pos _).le
  have heq : (∑' i, p i * (Real.exp (a i) - 1)) = (∑' i, q i) - ∑' i, p i := by
    simp only [mul_sub, mul_one]
    exact he.tsum_sub hs
  rw [heq]
  have h := (weight_total hq he).mul_left (Real.exp ((∑' i, q i) - ∑' i, p i))
  rw [mul_one] at h
  refine h.congr_fun fun x ↦ ?_
  have hprod : (∏ i, q (x.2 i)) = (∏ i, p (x.2 i)) * Real.exp (shift a x) := by
    simp only [q, prod_mul_distrib, shift, Real.exp_sum]
  rw [weight, weight, hprod, ← mul_assoc, ← mul_div_assoc, ← Real.exp_add]
  rw [sub_add_eq_add_sub, add_neg_cancel, zero_sub]
  ring

theorem weight_exp (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (he : Summable (fun i ↦ p i * Real.exp (a i))) :
    Summable (fun x ↦ weight p x * Real.exp (shift a x)) :=
  (weight_exp_sum hp hs he).summable

end

end

end Papers.arxiv_2611_05981.SoftField
