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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A trace-power inequality for exchangeable Hermitian pairs. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierMatrixConcentration
open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {H : Type*} [Fintype H] [DecidableEq H] {A B : Matrix H H ℂ}

private theorem spectral_pow (ha : A.IsHermitian) (r : ℕ) :
    A^r = (ha.eigenvectorUnitary : Matrix H H ℂ) *
      diagonal (fun i => ((ha.eigenvalues i : ℂ)^r)) *
      (ha.eigenvectorUnitary : Matrix H H ℂ)ᴴ := by
  let U := (ha.eigenvectorUnitary : Matrix H H ℂ)
  have uu : U*Uᴴ = 1 := Unitary.mul_star_self_of_mem ha.eigenvectorUnitary.2
  have u'u : Uᴴ*U = 1 := Unitary.star_mul_self_of_mem ha.eigenvectorUnitary.2
  change A^r = U * _ * Uᴴ
  induction r with
  | zero => simpa [diagonal_one] using uu.symm
  | succ r ih =>
    have spec : A = U * diagonal (fun i => (ha.eigenvalues i : ℂ)) * Uᴴ := ha.spectral_theorem
    rw [pow_succ,ih]
    conv_lhs => arg 2; rw [spec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, u'u, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    simp [pow_succ]

/-- The overlap of the two eigenbases gives a positive weight for every pair of
eigenvalues, including eigenspaces of multiplicity greater than one. -/
private def spectralWeight (ha : A.IsHermitian) (hb : B.IsHermitian) (i j : H) : ℝ :=
  Complex.normSq (((ha.eigenvectorUnitary : Matrix H H ℂ)ᴴ *
    (hb.eigenvectorUnitary : Matrix H H ℂ)) i j)

private theorem mixed_trace (ha : A.IsHermitian) (hb : B.IsHermitian) (r s : ℕ) :
    (A^r * B^s).trace.re = ∑ i, ∑ j,
      spectralWeight ha hb i j * (ha.eigenvalues i ^ r * hb.eigenvalues j ^ s) := by
  let U := (ha.eigenvectorUnitary : Matrix H H ℂ)
  let V := (hb.eigenvectorUnitary : Matrix H H ℂ)
  let W := Uᴴ*V
  let D := diagonal (fun i => (ha.eigenvalues i : ℂ)^r)
  let E := diagonal (fun j => (hb.eigenvalues j : ℂ)^s)
  have c : (A^r * B^s).trace = (D*W*E*Wᴴ).trace := by
    rw [spectral_pow ha,spectral_pow hb]
    change ((U*D*Uᴴ)*(V*E*Vᴴ)).trace = (D*W*E*Wᴴ).trace
    rw [show (U*D*Uᴴ)*(V*E*Vᴴ) = U*(D*W*E*Vᴴ) by simp [W,Matrix.mul_assoc],
      trace_mul_comm U, show Wᴴ = Vᴴ * U by simp [W]]
    simp only [Matrix.mul_assoc]
  rw [c]
  simp only [trace, diag_apply, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  simp only [D,E,Matrix.mul_diagonal, Matrix.diagonal_mul,conjTranspose_apply]
  change (((ha.eigenvalues i : ℂ)^r * W i j *
    (hb.eigenvalues j : ℂ)^s) * conj (W i j)).re = _
  rw [show ((ha.eigenvalues i : ℂ)^r * W i j * (hb.eigenvalues j : ℂ)^s) *
    conj (W i j) = (W i j * conj (W i j)) *
    ((ha.eigenvalues i : ℂ)^r * (hb.eigenvalues j : ℂ)^s) by ring,Complex.mul_conj]
  simp only [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  rfl

private theorem scalar_power_difference (a b : ℝ) (p : ℕ) :
    (a-b)*(a^(2*p+1)-b^(2*p+1)) ≤
      (2*(p:ℝ)+1) * ((a-b)^2 * (a^(2*p)+b^(2*p))) := by
  let L := max |a| |b|
  have pa : |a| ≤ L := le_max_left _ _
  have pb : |b| ≤ L := le_max_right _ _
  have L0 : 0 ≤ L := (abs_nonneg a).trans pa
  have term (i : ℕ) (hi : i ∈ range (2*p+1)) :
      a^i*b^(2*p+1-1-i) ≤ a^(2*p)+b^(2*p) := by
    have hi' : i ≤ 2*p := Nat.le_of_lt_succ (mem_range.mp hi)
    calc
      _ ≤ |a^i*b^(2*p+1-1-i)| := le_abs_self _
      _ = |a|^i * |b|^(2*p-i) := by simp [abs_mul, abs_pow]
      _ ≤ L^i * L^(2*p-i) := mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg a) pa _) (pow_le_pow_left₀ (abs_nonneg b) pb _)
        (by positivity) (pow_nonneg L0 _)
      _ = L^(2*p) := by rw [←pow_add, Nat.add_sub_of_le hi']
      _ ≤ _ := by
        rcases le_total |a| |b| with h|h
        · simp only [L,max_eq_right h,Even.pow_abs (even_two_mul _)]
          exact le_add_of_nonneg_left ((even_two_mul p).pow_nonneg a)
        · simp only [L,max_eq_left h,Even.pow_abs (even_two_mul _)]
          exact le_add_of_nonneg_right ((even_two_mul p).pow_nonneg b)
  have hsum := sum_le_sum term
  rw [sum_const,card_range,nsmul_eq_mul] at hsum
  have eq := geom_sum₂_mul a b (2*p+1)
  calc
    _ = (a-b)^2 * ∑ i ∈ range (2*p+1), a^i*b^(2*p+1-1-i) := by rw [←eq]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hsum (sq_nonneg (a-b))
      push_cast at h
      simpa only [Nat.add_sub_cancel, mul_left_comm (2*(p:ℝ)+1)] using h

private theorem trace_sq_left (A B : Matrix H H ℂ) (k : ℕ) :
    ((A-B)^2*A^k).trace.re =
      (A^(k+2)).trace.re - (A^(k+1)*B).trace.re -
      (A^(k+1)*B).trace.re + (A^k*B^2).trace.re := by
  have ab : (A*B*A^k).trace = (A^(k+1)*B).trace := by
    rw [trace_mul_cycle,←pow_succ]
  have ba : (B*A*A^k).trace = (A^(k+1)*B).trace := by
    rw [Matrix.mul_assoc,←pow_succ',trace_mul_comm]
  have bb : (B*B*A^k).trace = (A^k*B^2).trace := by rw [trace_mul_comm,pow_two]
  have aa : A*A*A^k = A^(k+2) := by rw [←pow_two,←pow_add,add_comm 2]
  have eq : (A-B)^2*A^k = A*A*A^k-A*B*A^k-B*A*A^k+B*B*A^k := by noncomm_ring
  rw [eq,trace_add,trace_sub,trace_sub,aa,ab,ba,bb]
  simp only [Complex.add_re,Complex.sub_re]

/-- The real trace of a Hermitian pair is bounded in terms of its squared
difference and the even powers. This inequality holds without commutation. -/
theorem trace_power_difference (ha : A.IsHermitian) (hb : B.IsHermitian) (p : ℕ) :
    ((A-B)*(A^(2*p+1)-B^(2*p+1))).trace.re ≤
      (2*(p:ℝ)+1) * (((A-B)^2*(A^(2*p)+B^(2*p))).trace.re) := by
  let k := 2*p
  let q := k+1
  let t (r s : ℕ) := (A^r*B^s).trace.re
  have left : ((A-B)*(A^q-B^q)).trace.re =
      t (q+1) 0 - t 1 q - t q 1 + t 0 (q+1) := by
    have expand : (A-B)*(A^q-B^q) = A*A^q-A*B^q-B*A^q+B*B^q := by noncomm_ring
    simp only [expand,trace_add,trace_sub,Complex.add_re,Complex.sub_re,t,pow_zero,pow_one,
      Matrix.mul_one, Matrix.one_mul,←pow_succ',trace_mul_comm B (A^q)]
  have right : ((A-B)^2*(A^k+B^k)).trace.re =
      (t (k+2) 0 - t (k+1) 1 - t (k+1) 1 + t k 2) +
      (t 0 (k+2) - t 1 (k+1) - t 1 (k+1) + t 2 k) := by
    have negsq : (A-B)^2 = (B-A)^2 := by rw [←neg_sub A B,neg_sq]
    rw [Matrix.mul_add,trace_add,Complex.add_re,trace_sq_left,negsq,trace_sq_left]
    simp only [t,pow_zero,pow_one,Matrix.mul_one,Matrix.one_mul,trace_mul_comm (B^(k+1)) A,
      trace_mul_comm (B^k) (A^2)]
  change ((A-B)*(A^q-B^q)).trace.re ≤ (2*(p:ℝ)+1)*((A-B)^2*(A^k+B^k)).trace.re
  rw [left,right]
  have mt (r s : ℕ) : t r s = ∑ i, ∑ j,
      spectralWeight ha hb i j * (ha.eigenvalues i^r * hb.eigenvalues j^s) := mixed_trace ha hb r s
  simp_rw [mt]
  simp only [←sum_sub_distrib, ←sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  let a := ha.eigenvalues i
  let b := hb.eigenvalues j
  let w := spectralWeight ha hb i j
  have h := mul_le_mul_of_nonneg_left (scalar_power_difference a b p)
    (show 0≤w from Complex.normSq_nonneg _)
  change w*(a^(q+1)*b^0) - w*(a^1*b^q) - w*(a^q*b^1) + w*(a^0*b^(q+1)) ≤ _
  change _ ≤ (2*(p:ℝ)+1)*((w*(a^(k+2)*b^0)-w*(a^(k+1)*b^1)-w*(a^(k+1)*b^1)+w*(a^k*b^2))+
    (w*(a^0*b^(k+2))-w*(a^1*b^(k+1))-w*(a^1*b^(k+1))+w*(a^2*b^k)))
  dsimp only [q,k] at *
  simp only [pow_succ,pow_zero,mul_one,one_mul] at *
  linarith


/-- An even trace moment dominates the corresponding power of the Euclidean
operator norm, including in an empty coordinate space. -/
theorem norm_pow_le_trace (ha : A.IsHermitian) (p : ℕ) (hp : 0 < p) :
    ‖A‖^(2*p) ≤ (A^(2*p)).trace.re := by
  classical
  let U := (ha.eigenvectorUnitary : Matrix H H ℂ)
  let a := ha.eigenvalues
  have u'u : Uᴴ*U = 1 := Unitary.star_mul_self_of_mem ha.eigenvectorUnitary.2
  have htrace : (A^(2*p)).trace.re = ∑ i,a i^(2*p) := by
    rw [spectral_pow ha,trace_mul_cycle,u'u,Matrix.one_mul,trace_diagonal,Complex.re_sum]
    simp [a,←Complex.ofReal_pow]
  rw [htrace]
  cases isEmpty_or_nonempty H with
  | inl h =>
    let := h
    rw [Subsingleton.elim A 0,norm_zero,zero_pow (by omega : 2*p ≠ 0)]
    simp
  | inr h =>
    let := h
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun i => |a i|) univ_nonempty
    have normdiag : ‖A‖ = ‖diagonal (fun j => (a j : ℂ))‖ := by
      rw [ha.spectral_theorem]
      change ‖U * diagonal (fun j => (a j : ℂ)) * star U‖ = _
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem ha.eigenvectorUnitary.2),
        CStarRing.norm_mem_unitary_mul _ ha.eigenvectorUnitary.2]
    have cap : ‖A‖ ≤ |a i| := by
      rw [normdiag, Matrix.l2_opNorm_diagonal,
        pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro j
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hi j (mem_univ j)
    calc
      _ ≤ |a i|^(2*p) := pow_le_pow_left₀ (norm_nonneg _) cap _
      _ = a i^(2*p) := (even_two_mul p).pow_abs _
      _ ≤ _ := single_le_sum (f:=fun j => a j^(2*p))
        (fun j _ => (even_two_mul p).pow_nonneg _) (mem_univ i)


end FourierMatrixConcentration

end

end Papers.fourier_ten_percent
