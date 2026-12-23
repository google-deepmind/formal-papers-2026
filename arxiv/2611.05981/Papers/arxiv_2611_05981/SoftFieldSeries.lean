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

public import Papers.arxiv_2611_05981.SoftFieldOperator

/-!
# Ordered Poisson series and the one-shift recurrence
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Finset

variable {A M : Type} [AddCommMonoid M] {p : A → ℝ} {f : M → ℝ}

/-- Poisson weights before the common exponential normalization. -/
@[expose] def tupleWeight (p : A → ℝ) (n : ℕ) (x : Fin n → A) :=
  exp (∑' i, p i) * weight p ⟨n, x⟩

theorem tupleWeight_eq (p : A → ℝ) (n : ℕ) (x : Fin n → A) :
    tupleWeight p n x = (∏ i, p (x i)) / n.factorial := by
  rw [tupleWeight, weight, ← mul_assoc, ← mul_div_assoc, ← exp_add, add_neg_cancel, exp_zero]
  ring

theorem tupleWeight_nonneg (hp : ∀ i, 0 ≤ p i) (n : ℕ) (x : Fin n → A) :
    0 ≤ tupleWeight p n x :=
  mul_nonneg (exp_pos _).le (weight_nonneg hp _)

theorem tupleWeight_sum (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (n : ℕ) :
    Summable (tupleWeight p n) :=
  ((weight_total hp hs).summable.sigma_factor n).mul_left _

/-- The n-th coefficient in the exponential series of the shift operator. -/
@[expose] def coeff (p : A → ℝ) (y : A → M) (f : M → ℝ) (n : ℕ) :=
  applyShifts (tupleWeight p n) (fun x ↦ shift y ⟨n, x⟩) f

theorem Test.coeff_test {g : ℝ → ℝ} (hf : Test g) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (y : A → ℝ) (n : ℕ) : Test (coeff p y g n) :=
  hf.shifts (tupleWeight_nonneg hp n) (tupleWeight_sum hp hs n) _

theorem Probe.coeff_test (hf : Probe f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (y : A → M) (n : ℕ) : Probe (coeff p y f n) :=
  hf.shifts (tupleWeight_nonneg hp n) (tupleWeight_sum hp hs n) _

theorem coeff_zero (p : A → ℝ) (y : A → M) (f : M → ℝ) (t : M) : coeff p y f 0 t = f t := by
  simp [coeff, applyShifts, tupleWeight_eq, shift]

theorem coeff_series (hf : Probe f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → M) (t : M) :
    HasSum (fun n ↦ coeff p y f n t)
      (exp (∑' i, p i) * applyShifts (weight p) (shift y) f t) := by
  have h := (hf.weighted_sum (weight_nonneg hp) (weight_total hp hs).summable
    (fun x ↦ t + shift y x)).mul_left (exp (∑' i, p i))
  rw [applyShifts, ← tsum_mul_left, h.tsum_sigma]
  simpa only [coeff, applyShifts, tupleWeight, mul_assoc] using h.sigma.hasSum

theorem coeff_succ (hf : Probe f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → M)
    (n : ℕ) (t : M) : ((n : ℝ) + 1) * coeff p y f (n + 1) t =
      applyShifts p y (coeff p y f n) t := by
  let E := Fin.consEquiv (fun _ : Fin (n + 1) ↦ A)
  have h := (hf.weighted_sum (tupleWeight_nonneg hp (n + 1)) (tupleWeight_sum hp hs (n + 1))
    (fun x ↦ t + shift y ⟨n + 1, x⟩)).mul_left ((n : ℝ) + 1)
  have hE := h.comp_injective E.injective
  rw [coeff, applyShifts, ← tsum_mul_left, ← E.tsum_eq, applyShifts]
  refine hE.tsum_prod.trans ?_
  refine tsum_congr fun i ↦ ?_
  rw [coeff, applyShifts, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  simp only [Function.comp_apply, E, tupleWeight_eq, Fin.consEquiv_apply, shift,
    Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, add_assoc]
  field_simp

end

end

end Papers.arxiv_2611_05981.SoftField
