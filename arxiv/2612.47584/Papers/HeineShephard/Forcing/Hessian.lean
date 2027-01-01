/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.HeineShephard.Reduction.EdgeEnergy

/-!
# The tridiagonal Hessian in §6.1

The endpoints of a variation vanish. On the n−1 remaining coordinates,
the second variation gives the Dirichlet difference operator shifted by
−2λ times the identity. The discrete Picone bound proves minimality of
the eigenvalue corresponding to the positive sine mode.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Shear
open Finset Module.End

/-- Extend values on the interior vertices by the two Dirichlet values. -/
def dirichlet {n : ℕ} (x : Fin (n - 1) → ℝ) (j : ℕ) :=
  if h : 0 < j ∧ j < n then x ⟨j - 1, by omega⟩ else 0

/-- The diagonal is 2(1−λ) and the two neighbouring diagonals are −1. -/
def hessian (n : ℕ) (l : ℝ) : Module.End ℝ (Fin (n - 1) → ℝ) where
  toFun x j := 2 * (1 - l) * x j - dirichlet (n := n) x j - dirichlet (n := n) x (j+2)
  map_add' x y := by
    funext j
    simp only [dirichlet, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext j
    simp only [dirichlet, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

variable {n : ℕ} {u : Vertices} (l : ℝ)

private theorem inner_value (hu : EndsZero n u) (j : ℕ) (hj : j ≤ n) :
    dirichlet (n := n) (fun i => u (i+1)) j = u j := by
  unfold dirichlet
  split
  · simp only [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  · rcases (show j = 0 ∨ j = n by omega) with rfl | rfl
    · exact hu.1.symm
    · exact hu.2.symm

theorem hessian_apply (hu : EndsZero n u) (j : Fin (n - 1)) :
    hessian n l (fun i => u (i+1)) j =
      step u j - step u (j+1) - 2*l*u (j+1) := by
  change 2 * (1 - l) * u (j+1) - dirichlet (n := n) (fun i => u (i+1)) j -
    dirichlet (n := n) (fun i => u (i+1)) (j+2) = _
  rw [inner_value hu _ (by omega), inner_value hu _ (by omega)]
  simp only [step]
  ring

/-- The operator computes twice the quadratic coefficient in `score_vary`. -/
theorem hessian_form (hu : EndsZero n u) :
    ∑ j : Fin (n - 1), hessian n l (fun i => u (i+1)) j * u (j+1) = 2 * quad n l u := by
  cases n with
  | zero => simp [quad, kinetic, normSq]
  | succ n =>
    simp_rw [hessian_apply l hu]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => (step u j - step u (j+1) - 2*l*u (j+1)) * u (j+1))]
    simp only [Nat.add_sub_cancel, quad, kinetic, normSq, sq, sum_steps_parts,
      hu.1, hu.2, mul_zero, sub_zero, zero_add]
    rw [sum_range_succ' (f := fun j => u j * u j)]
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hu.1, zero_mul, add_zero]
    ring

theorem hessian_sine (hn : 2 ≤ n) :
    (hessian n l).HasEigenvector (2 * (cut n - l)) (fun j => sineMode n (j+1)) := by
  have hs := sine_mode hn
  refine ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
  · funext j
    rw [hessian_apply l hs.1, hs.2.2 _ (by omega)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro he
    have h := congrFun he ⟨0, by omega⟩
    exact (hs.2.1 1 (by omega) (by omega)).ne' h

/-- The least eigenvalue for each n ≥ 2, with no restriction on λ. -/
theorem hessian_least (hn : 2 ≤ n) :
    IsLeast {r | (hessian n l).HasEigenvalue r} (2 * (cut n - l)) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hs := (hessian_sine l hn).1
    rw [h] at hs
    exact (hessian_sine l hn).2 (by simpa using hs)
  intro r hr
  obtain ⟨x, hx⟩ := HasEigenvalue.exists_hasEigenvector hr
  let u := dirichlet (n := n) x
  have hu : EndsZero n u := by simp [EndsZero, u, dirichlet]
  have he (j : Fin (n - 1)) : u (j+1) = x j := by
    simp [u, dirichlet, show j.val + 1 < n by omega]
  have hp : 0 < normSq n u := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx.2
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j+1, mem_range.mpr (by omega),
      sq_pos_of_ne_zero (by rw [he]; exact hj)⟩
  have hform := hessian_form l hu
  rw [show (fun j : Fin (n - 1) => u (j+1)) = x from funext he, hx.apply_eq_smul] at hform
  have hr' : r * normSq n u = 2 * quad n l u := by
    rw [← hform]
    simp only [Pi.smul_apply, smul_eq_mul, ← he, mul_assoc, ← mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => u (j+1) * u (j+1)), normSq]
    cases n with
    | zero => omega
    | succ m => simp [sum_range_succ' (f := fun j => u j * u j), hu.1, sq]
  apply le_of_mul_le_mul_right _ hp
  unfold quad at hr'
  linarith [(sine_mode hn).picone hu]

end Papers.HeineShephard.Arithmetic.Shear

end
