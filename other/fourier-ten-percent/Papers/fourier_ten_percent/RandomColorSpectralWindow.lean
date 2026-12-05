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

public import Papers.fourier_ten_percent.RandomHermitianGap
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Explicit spectral cutoffs for the sparse-revelation proof, in a chosen
Hermitian eigenbasis and for arbitrary compressed site blocks. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomColorSpectralWindow
open Matrix Finset RandomHermitianBorder
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Finite functional calculus in the actual eigenbasis of a Hermitian matrix. -/
@[expose] def spectral {A : Matrix I I ℂ} (h : A.IsHermitian) (f : ℝ → ℝ) : Matrix I I ℂ :=
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  U * realDiag (fun i => f (h.eigenvalues i)) * Uᴴ

theorem spectral_id {A : Matrix I I ℂ} (h : A.IsHermitian) : spectral h id = A := by
  exact h.spectral_theorem.symm

theorem spectral_one {A : Matrix I I ℂ} (h : A.IsHermitian) :
    spectral h (fun _ => 1) = 1 := by
  simp only [spectral,realDiag,Complex.ofReal_one,diagonal_one,mul_one]
  exact Unitary.mul_star_self_of_mem h.eigenvectorUnitary.2

theorem spectral_mul {A : Matrix I I ℂ} (h : A.IsHermitian) (f g : ℝ → ℝ) :
    spectral h (fun x => f x * g x) = spectral h f * spectral h g := by
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  have vu : Uᴴ*U=1 := Unitary.star_mul_self_of_mem h.eigenvectorUnitary.2
  change U * _ * Uᴴ = (U * _ * Uᴴ) * (U * _ * Uᴴ)
  have eq : realDiag (fun i => f (h.eigenvalues i) * g (h.eigenvalues i)) =
      realDiag (fun i => f (h.eigenvalues i)) * realDiag (fun i => g (h.eigenvalues i)) := by
    simp [realDiag, diagonal_mul_diagonal]
  rw [eq]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, vu,one_mul]

theorem spectral_pow {A : Matrix I I ℂ} (h : A.IsHermitian) (f : ℝ → ℝ) (m : ℕ) :
    spectral h (fun x => f x ^ m) = (spectral h f)^m := by
  induction m with
  | zero => simp [spectral_one]
  | succ m ih =>
    simp only [pow_succ]
    rw [spectral_mul,ih]

omit [Fintype J] [DecidableEq J] in
/-- Pointwise domination on the eigenvalues gives a genuine semidefinite
inequality on a compression with any number of columns and any geometry. -/
theorem spectral_order_compress {A : Matrix I I ℂ} (h : A.IsHermitian)
    (E : Matrix I J ℂ) (f g : ℝ → ℝ) (hfg : ∀ i, f (h.eigenvalues i) ≤ g (h.eigenvalues i)) :
    (Eᴴ * spectral h g * E - Eᴴ * spectral h f * E).PosSemidef := by
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  let D := realDiag (fun i => g (h.eigenvalues i) - f (h.eigenvalues i))
  have pos : D.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast sub_nonneg.mpr (hfg i)
  have deq : D=realDiag (fun i => g (h.eigenvalues i))-realDiag (fun i => f (h.eigenvalues i)) := by
    simp [D,realDiag,←diagonal_sub]
  have heq : Eᴴ * (U*D*Uᴴ) * E = Eᴴ * spectral h g * E - Eᴴ * spectral h f * E := by
    rw [deq]
    simp [spectral,U,Matrix.mul_sub,Matrix.sub_mul]
  rw [← heq]
  exact (pos.mul_mul_conjTranspose_same U).conjTranspose_mul_mul_same E

/-- The indicator of the closed spectral window centered at zero. -/
@[expose] def windowValue (a x : ℝ) : ℝ := if |x| ≤ a then 1 else 0

theorem window_idempotent {A : Matrix I I ℂ} (h : A.IsHermitian) (a : ℝ) :
    spectral h (windowValue a) * spectral h (windowValue a) = spectral h (windowValue a) := by
  rw [← spectral_mul]
  apply congrArg (spectral h)
  funext x
  by_cases hc : |x| ≤ a <;> simp [windowValue,hc]

/-- The quadratic cutoff equal to one at the window boundary and zero at the spectral radius. -/
@[expose] def cutoff (K a x : ℝ) := (K^2-x^2)/(K^2-a^2)

theorem cutoff_nonneg {K a x : ℝ} (ha : 0 ≤ a) (haK : a < K) (hx : |x| ≤ K) :
    0 ≤ cutoff K a x := by
  have hK : 0 ≤ K := ha.trans haK.le
  have h₁ := sq_le_sq.mpr (by simpa [abs_of_nonneg hK] using hx : |x| ≤ |K|)
  have h₂ := sq_lt_sq.mpr (by simpa [abs_of_nonneg ha,abs_of_nonneg hK] using haK : |a| < |K|)
  exact div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂.le)

theorem window_le_cutoff_pow {K a x : ℝ} (ha : 0 ≤ a) (haK : a < K) (hx : |x| ≤ K) (m : ℕ) :
    windowValue a x ≤ (cutoff K a x)^m := by
  by_cases hwin : |x| ≤ a
  · simp only [windowValue,ite_eq_left hwin]
    apply one_le_pow₀
    have h₁ := sq_le_sq.mpr (by simpa [abs_of_nonneg ha] using hwin : |x| ≤ |a|)
    have h₂ := sq_lt_sq.mpr (by simpa [abs_of_nonneg ha,abs_of_nonneg (ha.trans haK.le)] using haK :
        |a| < |K|)
    exact (one_le_div (sub_pos.mpr h₂)).2 (by linarith)
  · simpa [windowValue,hwin] using pow_nonneg (cutoff_nonneg ha haK hx) m

theorem outer_decay {K a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbK : b ≤ K)
    (hx : |x| ≤ K) (haway : b ≤ |x|) (m : ℕ) :
    (cutoff K a x)^m ≤ (cutoff K a b)^m ∧ 0 ≤ cutoff K a b ∧ cutoff K a b < 1 := by
  have haK := hab.trans_le hbK
  have hK := ha.trans haK.le
  have hb := ha.trans hab.le
  have hden : 0 < K^2-a^2 :=
      sub_pos.mpr (sq_lt_sq.mpr (by simpa [abs_of_nonneg ha, abs_of_nonneg hK]))
  have hbx := sq_le_sq.mpr (by simpa [abs_of_nonneg hb] using haway : |b| ≤ |x|)
  have hab' := sq_lt_sq.mpr (by simpa [abs_of_nonneg ha,abs_of_nonneg hb] using hab : |a| < |b|)
  refine ⟨pow_le_pow_left₀ (cutoff_nonneg ha haK hx)
      (div_le_div_of_nonneg_right (by linarith) hden.le) m,
    cutoff_nonneg ha haK (by simpa [abs_of_nonneg hb] using hbK), ?_⟩
  exact (div_lt_one hden).2 (by linarith)

omit [Fintype J] in
/-- Small compressed polynomial moments bound every actual window block in
Loewner order, with no scalar or rank-one assumption on the observation. -/
theorem window_leverage {A : Matrix I I ℂ} (h : A.IsHermitian) (E : Matrix I J ℂ)
    {K a cap : ℝ} (ha : 0 ≤ a) (haK : a < K) (hK : ∀ i, |h.eigenvalues i| ≤ K)
    (m : ℕ) (hm : ((cap : ℂ) • (1 : Matrix J J ℂ) -
      Eᴴ * (spectral h (cutoff K a)) ^ m * E).PosSemidef) :
    ((cap : ℂ) • (1 : Matrix J J ℂ) - Eᴴ*spectral h (windowValue a)*E).PosSemidef := by
  have bound := spectral_order_compress h E (windowValue a) (fun x => (cutoff K a x)^m)
      (fun i => window_le_cutoff_pow ha haK (hK i) m)
  rw [spectral_pow] at bound
  convert hm.add bound using 1
  abel


/-- An actual polynomial in x, defined at zero as well as on the complement
of a spectral window. It approximates -1/x, the complementary resolvent. -/
@[expose] def inverseTest (K x : ℝ) (m : ℕ) :=
  -(x / K^2) * ∑ j ∈ range m, (1 - x^2/K^2)^j

theorem inverseTest_identity (K x : ℝ) (m : ℕ) :
    x * inverseTest K x m = (1 - x^2/K^2)^m - 1 := by
  rw [← geom_sum_mul]
  unfold inverseTest
  ring

theorem inverseTest_envelope {K x : ℝ} (hK : 0 < K) (hx : |x| ≤ K) (m : ℕ) :
    (inverseTest K x m)^2 ≤ (m:ℝ)/K^2 := by
  let z := 1-x^2/K^2
  let S := ∑ j ∈ range m, z^j
  have hsq : x^2 ≤ K^2 := sq_le_sq.mpr (by simpa [abs_of_pos hK] using hx)
  have hden : 0 < K^2 := sq_pos_of_pos hK
  have hz : 0 ≤ z := sub_nonneg.mpr ((div_le_one hden).mpr hsq)
  have hz' : z ≤ 1 := sub_le_self _ (div_nonneg (sq_nonneg _) hden.le)
  have hS : 0 ≤ S := sum_nonneg fun _ _ => pow_nonneg hz _
  have hS' : S ≤ m := calc
    _ ≤ ∑ _j ∈ range m, (1:ℝ) := sum_le_sum fun _ _ => pow_le_one₀ hz hz'
    _ = _ := by simp
  have gid : S * (z-1) = z^m - 1 := geom_sum_mul z m
  have gc : (x^2/K^2)*S ≤ 1 := by
    dsimp [z] at gid
    nlinarith [pow_nonneg hz m]
  calc
    _ = ((x^2/K^2)*S)*S/K^2 := by simp only [inverseTest,S,z]; ring
    _ ≤ (1*S)/K^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right gc hS) hden.le
    _ ≤ _ := by simpa using div_le_div_of_nonneg_right hS' hden.le

theorem inverseTest_error {K g x : ℝ} (hg : 0 < g) (hK : g ≤ K)
    (hgap : g ≤ |x|) (hx : |x| ≤ K) (m : ℕ) :
    |inverseTest K x m + 1/x| ≤ (1 - g^2/K^2)^m / g := by
  have hK' := hg.trans_le hK
  have hden := sq_pos_of_pos hK'
  have hx' : x ≠ 0 := abs_ne_zero.mp (ne_of_gt (hg.trans_le hgap))
  have hsq : x^2 ≤ K^2 := sq_le_sq.mpr (by simpa [abs_of_pos hK'] using hx)
  have hsq' : g^2 ≤ x^2 := sq_le_sq.mpr (by simpa [abs_of_pos hg] using hgap)
  have hz : 0 ≤ 1-x^2/K^2 := sub_nonneg.mpr ((div_le_one hden).mpr hsq)
  have heq : inverseTest K x m + 1/x = (1-x^2/K^2)^m / x := by
    apply (eq_div_iff hx').2
    have hh := inverseTest_identity K x m
    rw [add_mul, div_mul_cancel₀ _ hx', mul_comm (inverseTest K x m) x]
    linarith
  rw [heq,abs_div,abs_of_nonneg (pow_nonneg hz _)]
  apply div_le_div₀ (pow_nonneg
      (hz.trans (sub_le_sub_left (div_le_div_of_nonneg_right hsq' hden.le) 1)) _) _ hg hgap
  exact pow_le_pow_left₀ hz (sub_le_sub_left (div_le_div_of_nonneg_right hsq' hden.le) 1) _

end RandomColorSpectralWindow

end

end Papers.fourier_ten_percent
