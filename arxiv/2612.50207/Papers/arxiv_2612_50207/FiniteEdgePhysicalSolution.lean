/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-! # Existence of the upper half-plane solution of the finite signed covariance equation -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Complex Polynomial

private lemma exists_upper_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : 0 < A.trace.im) : ∃ v ∈ A.charpoly.roots, 0 < v.im := by
  rw [Matrix.trace_eq_sum_roots_charpoly] at h
  by_contra! hall
  have bound (s : Multiset ℂ) (hs : ∀ v ∈ s, v.im ≤ 0) : s.sum.im ≤ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.sum_cons, Complex.add_im]
      exact add_nonpos (hs a (Multiset.mem_cons_self _ _))
        (ih (fun v hv ↦ hs v (Multiset.mem_cons_of_mem hv)))
  exact (not_lt_of_ge (bound _ hall)) h

/-- Every spectral parameter in the upper half-plane has an upper half-plane solution.
The real weights may have either sign or vanish. In reciprocal coordinates the equation
is the eigenvalue equation for a matrix whose trace has strictly positive imaginary part. -/
theorem finiteEdgeMap_exists_upper {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (r : Fin n → ℝ) {v : ℂ} (hv : 0 < v.im) :
    ∃ z : ℂ, 0 < z.im ∧ -(γ:ℂ)/z + (n:ℂ)⁻¹ * ∑ j, (r j:ℂ)/(1+z*r j) = v := by
  classical
  let a (j : Fin n) : ℂ := r j
  let b : ℂ := (v - (n:ℂ)⁻¹ * ∑ j, a j) / γ
  let A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
    fromBlocks (diagonal a) (Matrix.of fun i _ ↦ a i) (Matrix.of fun _ j ↦ -(n:ℂ)⁻¹ / γ * a j)
      (Matrix.of fun _ _ ↦ b)
  have htrace : 0 < A.trace.im := by
    have ha : (∑ j, a j).im = 0 := by simp [a, Complex.im_sum]
    have ht : A.trace = (∑ j, a j) + b := by simp [A, Matrix.trace, Fintype.sum_sum_type]
    rw [ht, Complex.add_im, ha, zero_add]
    simp [b, div_eq_mul_inv, Complex.mul_im, ha, hv, hγ, Complex.inv_im, Complex.inv_re]
  obtain ⟨k,hroot,hk⟩ := exists_upper_root A htrace
  have hdet : (Matrix.scalar _ k - A).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hroot
  obtain ⟨w, hw, heig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have eqn : A *ᵥ w = k • w := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at heig
    simpa only [Matrix.scalar_apply, Matrix.diagonal_const_mulVec] using heig.symm
  let v₀ := w (.inr ())
  have hk' : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hka (j) : k - a j ≠ 0 := by
    intro h
    have eq := sub_eq_zero.mp h
    simp [eq,a] at hk
  have hj (j) : w (.inl j) = a j * v₀ / (k-a j) := by
    have e := congrFun eqn (.inl j)
    simp [A, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fintype.sum_sum_type] at e
    apply (eq_div_iff (hka j)).mpr
    change w (.inl j) * (k-a j) = a j * w (.inr ())
    linear_combination -e
  have hv₀ : v₀ ≠ 0 := by
    intro h
    apply hw
    ext (j | j)
    · simp [hj,h]
    · cases j
      exact h
  have elast := congrFun eqn (.inr ())
  change _ = k * v₀ at elast
  simp only [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hj,
    Fintype.sum_unique] at elast
  have term (j) : -(n:ℂ)⁻¹ / γ * a j * (a j*v₀/(k-a j)) =
      (-(n:ℂ)⁻¹/γ * (a j)^2/(k-a j))*v₀ := by ring
  rw [Finset.sum_congr rfl (fun j _ ↦ term j), ← Finset.sum_mul] at elast
  change _ + b * v₀ = k*v₀ at elast
  rw [← add_mul] at elast
  have hsum := mul_right_cancel₀ hv₀ elast
  have hγ' : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hrel : (γ:ℂ)*k + (n:ℂ)⁻¹ * (∑ j, (a j + a j^2/(k-a j))) = v := by
    simp only [Finset.sum_add_distrib]
    have ht : (∑ j, -(n:ℂ)⁻¹ / (γ:ℂ) * a j^2/(k-a j)) =
        -(n:ℂ)⁻¹ / γ * ∑ j, a j^2/(k-a j) := by
      rw [Finset.mul_sum]; congr 1; ext j; ring
    rw [ht] at hsum
    dsimp only [b] at hsum
    field_simp [hγ'] at hsum
    linear_combination -hsum
  refine ⟨-k⁻¹, ?_, ?_⟩
  · rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hk (Complex.normSq_pos.mpr hk')
  · have hterm (j) : a j/(1+ -k⁻¹*a j) = a j + a j^2/(k-a j) := by
      have hd : 1 + -k⁻¹*a j = (k-a j)/k := by field_simp; ring
      rw [hd]
      field_simp [hka j,hk']; ring
    change -(γ:ℂ) / -k⁻¹ + _ * ∑ j, a j / (1 + -k⁻¹ * a j) = v
    simpa only [neg_div_neg_eq, div_inv_eq_mul, hterm] using hrel

end Papers.arxiv_2612_50207
