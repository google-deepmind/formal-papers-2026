/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierFreeModelTests
public import Papers.fourier_ten_percent.FourierPencilComparison
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Tactic.Bound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The same univariate polynomials implement the cutoff and inverse tests in the
finite eigenbasis and the free continuous functional calculus. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Polynomial Finset RandomColorSpectralWindow Monoid.CoprodI
open scoped Polynomial Matrix.Norms.L2Operator

/-- The even quadratic polynomial with constant coefficient `b` and quadratic coefficient
`c`. -/
def quadraticPoly (b c : ℝ) : ℝ[X] := C b + C c * X^2

/-- The degree-at-most `2 * m` polynomial for the powered spectral cutoff. -/
def cutoffPoly (K a : ℝ) (m : ℕ) : ℝ[X] :=
  (quadraticPoly (K^2/(K^2-a^2)) (-(K^2-a^2)⁻¹)) ^ m

/-- The odd polynomial for the truncated geometric-series approximation to the inverse test. -/
def inverseTestPoly (K : ℝ) (m : ℕ) : ℝ[X] :=
  C (-(K^2)⁻¹) * X * ∑ j ∈ range m, (quadraticPoly 1 (-(K^2)⁻¹))^j

@[simp] theorem eval_cutoffPoly (K a x : ℝ) (m : ℕ) :
    (cutoffPoly K a m).eval x = (cutoff K a x)^m := by
  simp only [cutoffPoly, quadraticPoly, eval_pow, eval_add, eval_mul, eval_C, eval_X]
  congr 1
  unfold cutoff
  ring

@[simp] theorem eval_inverseTestPoly (K x : ℝ) (m : ℕ) :
    (inverseTestPoly K m).eval x = inverseTest K x m := by
  simp only [inverseTestPoly, quadraticPoly, inverseTest, eval_mul, eval_pow, eval_add, eval_X,
    eval_C, eval_finsetSum, div_eq_mul_inv, neg_mul, ← sub_eq_add_neg]
  simp only [mul_comm ((K^2)⁻¹)]

theorem spectral_aeval {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (h : A.IsHermitian) (p : ℝ[X]) :
    spectral h p.eval = aeval A p := by
  have eq : spectral h p.eval = h.cfc p.eval := rfl
  rw [eq, ← h.cfc_eq, cfc_polynomial p A (show IsSelfAdjoint A from h)]

theorem finite_cutoff_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (h : A.IsHermitian) (K a : ℝ) (m : ℕ) :
    (spectral h (cutoff K a))^m = aeval A (cutoffPoly K a m) := by
  rw [← spectral_aeval h, ← spectral_pow]
  simp only [eval_cutoffPoly]

theorem finite_inverseTest_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (h : A.IsHermitian) (K : ℝ) (m : ℕ) :
    spectral h (fun x => inverseTest K x m) = aeval A (inverseTestPoly K m) := by
  rw [← spectral_aeval h]
  simp only [eval_inverseTestPoly]

variable {W : Type*}
theorem free_cutoff_eq (A : Operator W) (hA : IsSelfAdjoint A) (K a : ℝ) (m : ℕ) :
    cfc (fun x : ℝ => (cutoff K a x)^m) A = aeval A (cutoffPoly K a m) := by
  rw [← cfc_polynomial _ A hA]
  congr 1
  funext x
  exact (eval_cutoffPoly K a x m).symm

theorem free_inverseTest_eq (A : Operator W) (hA : IsSelfAdjoint A) (K : ℝ) (m : ℕ) :
    cfc (fun x : ℝ => inverseTest K x m) A = aeval A (inverseTestPoly K m) := by
  rw [← cfc_polynomial _ A hA]
  congr 1
  funext x
  exact (eval_inverseTestPoly K x m).symm

/-- A common moment estimate for two pencils transfers to any fixed polynomial
with an explicit weighted absolute coefficient sum. -/
theorem observed_aeval_error {A B M : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    [NormedAddCommGroup M] [NormedSpace ℝ M] (L : A →ₗ[ℝ] M) (R : B →ₗ[ℝ] M)
    (u : A) (v : B) (p : ℝ[X]) (b : ℕ → ℝ)
    (h : ∀ k ≤ p.natDegree, ‖L (u ^ k) - R (v ^ k)‖ ≤ b k) :
    ‖L (aeval u p)-R (aeval v p)‖ ≤
      ∑ k ∈ range (p.natDegree+1), |p.coeff k| * b k := by
  simp only [aeval_eq_sum_range, map_sum, map_smul, ← sum_sub_distrib, ← smul_sub]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h k (Nat.le_of_lt_succ (mem_range.mp hk))) (abs_nonneg _)

section MomentBounds
variable {A B M : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

private theorem quadratic_step (b c : ℝ) (n m : ℕ) :
    X^n * quadraticPoly b c ^ (m+1) =
      C b * (X^n * quadraticPoly b c ^ m) +
      C c * (X^(n+2) * quadraticPoly b c ^ m) := by
  rw [pow_succ,pow_add]
  unfold quadraticPoly
  ring

/-- A bound for monomials through degree `n+2m` controls a quadratic test
raised to power `m`. The absolute coefficient cost grows exponentially in `m`. -/
theorem quadratic_power_error (L : A →ₗ[ℝ] M) (R : B →ₗ[ℝ] M)
    (u : A) (v : B) (b c : ℝ) (n m : ℕ) {T ε : ℝ}
    (mom : ∀ k ≤ n + 2 * m, ‖L (u ^ k) - R (v ^ k)‖ ≤ T ^ k * ε) :
    ‖L (aeval u (X^n * quadraticPoly b c ^ m)) -
      R (aeval v (X^n * quadraticPoly b c ^ m))‖ ≤
      T^n * (|b|+|c| * T^2)^m * ε := by
  induction m generalizing n with
  | zero => simpa using mom n (by omega)
  | succ m ih =>
    rw [quadratic_step]
    simp only [map_add, map_mul, aeval_C, ← Algebra.smul_def, map_smul, add_sub_add_comm,
      ← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ |b| * (T^n * (|b|+|c| * T^2)^m * ε) +
          |c| * (T^(n+2) * (|b|+|c| * T^2)^m * ε) := by
        apply add_le_add
        · simpa only [map_mul] using mul_le_mul_of_nonneg_left (ih n (fun k hk => mom k (by omega)))
              (abs_nonneg b)
        · simpa only [map_mul] using mul_le_mul_of_nonneg_left (ih (n+2)
              (fun k hk => mom k (by omega))) (abs_nonneg c)
      _ = _ := by rw [pow_add,pow_succ]; ring

/-- Coefficient cost for the actual cutoff test of the two pencils. -/
theorem cutoff_test_error (L : A →ₗ[ℝ] M) (R : B →ₗ[ℝ] M)
    (u : A) (v : B) (K a : ℝ) (m : ℕ) {T ε : ℝ}
    (mom : ∀ k ≤ 2 * m, ‖L (u ^ k) - R (v ^ k)‖ ≤ T ^ k * ε) :
    ‖L (aeval u (cutoffPoly K a m)) - R (aeval v (cutoffPoly K a m))‖ ≤
      (|K^2/(K^2-a^2)|+|(K^2-a^2)⁻¹| * T^2)^m * ε := by
  simpa [cutoffPoly] using quadratic_power_error L R u v (K^2/(K^2-a^2)) (-(K^2-a^2)⁻¹)
    0 m (by simpa using mom)

/-- The inverse test uses monomials through degree at most `2m`, with a
geometric sum of explicit coefficient costs for the individual powers. -/
theorem inverse_test_error (L : A →ₗ[ℝ] M) (R : B →ₗ[ℝ] M)
    (u : A) (v : B) (K : ℝ) (m : ℕ) {T ε : ℝ}
    (mom : ∀ k ≤ 2 * m, ‖L (u ^ k) - R (v ^ k)‖ ≤ T ^ k * ε) :
    ‖L (aeval u (inverseTestPoly K m)) - R (aeval v (inverseTestPoly K m))‖ ≤
      |(K^2)⁻¹| * T * (∑ j ∈ range m, (1+|(K^2)⁻¹| * T^2)^j) * ε := by
  let c := -(K^2)⁻¹
  have repr : inverseTestPoly K m =
      ∑ j ∈ range m, C c * (X^1 * quadraticPoly 1 c ^ j) := by
    simp [inverseTestPoly, c, Finset.mul_sum, mul_assoc]
  rw [repr]
  simp only [map_sum, map_mul, aeval_C, ← Algebra.smul_def, map_smul,
    ← sum_sub_distrib, ← smul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range m, |c| * (T * (1+|c| *T^2)^j * ε) := by
      apply sum_le_sum
      intro j hj
      rw [norm_smul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
      have hj' := mem_range.mp hj
      simpa only [map_mul, abs_one, pow_one] using
        quadratic_power_error L R u v 1 c 1 j (fun k hk => mom k (by omega))
    _ = _ := by
      simp only [c, abs_neg]
      simp [Finset.mul_sum,Finset.sum_mul,mul_assoc]

/-- A single exponential majorant suffices uniformly over the polynomial degree. -/
theorem inverse_test_geometric_cost (K T : ℝ) (m : ℕ) :
    (∑ j ∈ range m, (1+|(K^2)⁻¹| * T^2)^j) ≤ (2*(1+|(K^2)⁻¹| * T^2))^m := by
  let b := 1+|(K^2)⁻¹| * T^2
  have hb : 1 ≤ b := le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (sq_nonneg _))
  change (∑ j ∈ range m, b^j) ≤ (2*b)^m
  calc
    _ ≤ ∑ _j ∈ range m, b^m := sum_le_sum fun j hj =>
      pow_le_pow_right₀ hb (Nat.le_of_lt (mem_range.mp hj))
    _ = (m:ℝ)*b^m := by simp
    _ ≤ (2:ℝ)^m * b^m := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hb) _)
      exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
    _ = _ := (mul_pow ..).symm

end MomentBounds

section Comparison
open FourierCenteredWords FourierPencilComparison
variable {S J A B M : Type*} [DecidableEq S] [DecidableEq J]
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- A simultaneous reduced-word entry bound for a matched affine pencil controls
both spectral tests. Only words of length at most twice the test order are used. -/
theorem affine_spectral_tests_error (α : Label S J → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (P : Label S J → A) (Q : Label S J → B)
    (hP : ∀ i j, i.1 = j.1 → P i * P j = (if i = j then 1 else 0 : ℝ) • P i)
    (hQ : ∀ i j, i.1 = j.1 → Q i * Q j = (if i = j then 1 else 0 : ℝ) • Q i)
    (L : A →ₗ[ℝ] M) (R : B →ₗ[ℝ] M) (p : Terms S J) (m : ℕ) (K a : ℝ)
    (affine : ∀ u ∈ p, u.2.length ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v, FourierCenteredWords.Reduced v → v.length ≤ 2 * m →
      ‖L (word (centered α P) v) - R (word (centered α Q) v)‖ ≤ ε) :
    let T := mass p * 2
    let u := FourierPencilComparison.eval P p
    let v := FourierPencilComparison.eval Q p
    ‖L (aeval u (cutoffPoly K a m))-R (aeval v (cutoffPoly K a m))‖ ≤
        (|K^2/(K^2-a^2)|+|(K^2-a^2)⁻¹| * T^2)^m * ε ∧
    ‖L (aeval u (inverseTestPoly K m))-R (aeval v (inverseTestPoly K m))‖ ≤
        |(K^2)⁻¹| * T * (∑ j ∈ range m, (1+|(K^2)⁻¹| * T^2)^j) * ε := by
  dsimp only
  have moments (k : ℕ) (hk : k ≤ 2*m) :
      ‖L ((FourierPencilComparison.eval P p)^k)-R ((FourierPencilComparison.eval Q p)^k)‖ ≤
        (mass p*2)^k*ε := by
    simpa only [mul_pow, mul_assoc] using affine_power_error α hα P Q hP hQ L R p k affine hε
      (fun w hw hl => h w hw (hl.trans hk))
  exact ⟨cutoff_test_error L R _ _ K a m moments, inverse_test_error L R _ _ K m moments⟩

end Comparison
end FourierFreeModel

end

end Papers.fourier_ten_percent
