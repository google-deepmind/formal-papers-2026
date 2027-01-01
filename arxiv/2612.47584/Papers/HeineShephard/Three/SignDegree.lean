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

public import Mathlib.Algebra.MvPolynomial.Funext
public import Papers.HeineShephard.PlanarRealization.HeineForms

/-!
# Polynomial restrictions to coordinate hyperplanes

The argument on pp. 13–14 only needs a degree bound. It suffices to work
over the reals. After diagonalizing a symmetric matrix, use its eigenvalues
as variables. A monomial of degree less than the size of the matrix omits
one of them, so its coefficient is visible on a coordinate hyperplane.
-/

@[expose] public section

namespace Papers.HeineShephard.Planar.SignDegree

open Finset MvPolynomial

variable {ι σ : Type} {n : ℕ}

theorem eval_subst (u : σ → MvPolynomial ι ℝ) (x : ι → ℝ) (p : MvPolynomial σ ℝ) :
    eval x (aeval u p) = eval (fun i => eval x (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

/-- Substitution by linear polynomials does not increase total degree. -/
theorem subst_degree (u : σ → MvPolynomial ι ℝ) (hu : ∀ i, (u i).totalDegree ≤ 1)
    (p : MvPolynomial σ ℝ) : (aeval u p).totalDegree ≤ p.totalDegree := by
  nth_rw 1 [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  change (C _ : MvPolynomial ι ℝ).totalDegree + _ ≤ _
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans <| le_trans ?_ (le_totalDegree hd)
  exact sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hu i)).trans_eq (mul_one _))

private theorem coeff_update (p : MvPolynomial (Fin n) ℝ) (s : Fin n) (d : Fin n →₀ ℕ)
    (hd : d s = 0) :
    (aeval (Function.update (MvPolynomial.X (R := ℝ)) s 0) p).coeff d = p.coeff d := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a => simp
  | add p q hp hq =>
    rw [map_add]
    exact congrArg₂ (· + ·) (hp d hd) (hq d hd)
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    by_cases hj : j = s
    · subst j
      simp [coeff_mul_X', Finsupp.mem_support_iff, hd]
    · rw [Function.update_of_ne hj, coeff_mul_X', coeff_mul_X']
      rw [hp _ (by simp [Finsupp.tsub_apply, hd])]

/-- A polynomial of degree less than n is determined by the coordinate hyperplanes. -/
theorem zero_of_hyperplanes (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree < n)
    (hz : ∀ (s : Fin n) (x : Fin n → ℝ), x s = 0 → eval x p = 0) : p = 0 := by
  by_contra hp
  obtain ⟨d, hv⟩ := exists_coeff_ne_zero hp
  obtain ⟨s, hs⟩ := p.exists_degree_lt 1 (by simpa using hd) (mem_support_iff.mpr hv)
  have he : aeval (Function.update (MvPolynomial.X (R := ℝ)) s 0) p = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [eval_subst, map_zero]
    exact hz s _ (by simp)
  have hc := coeff_update p s d (by omega)
  rw [he] at hc
  exact hv hc.symm

private theorem infinite_scaled_squares (a : ℝ) (ha : a ≠ 0) :
    (Set.range fun x : ℝ => a * x ^ 2).Infinite := by
  have hinj : Function.Injective fun k : ℕ => a * (k : ℝ) ^ 2 := by
    intro k l he
    have hs : (k : ℝ) ^ 2 = (l : ℝ) ^ 2 := mul_left_cancel₀ ha he
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp hs
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k, rfl⟩

/-- On each hyperplane we can further restrict each free coordinate to scaled
squares. The scale may have either sign but must be nonzero. -/
theorem hyperplanes_of_scaled_squares (p : MvPolynomial (Fin (n + 1)) ℝ)
    (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (hz : ∀ (s : Fin (n + 1)) (t : Fin n → ℝ),
      eval (s.insertNth 0 (fun i => a i * t i ^ 2)) p = 0) :
    ∀ (s : Fin (n + 1)) (x : Fin (n + 1) → ℝ), x s = 0 → eval x p = 0 := by
  intro s x hx
  let u : Fin (n + 1) → MvPolynomial (Fin n) ℝ := s.insertNth 0 MvPolynomial.X
  have hu (y : Fin n → ℝ) :
      eval y (aeval u p) = eval (s.insertNth 0 y) p := by
    rw [eval_subst]
    congr 2
    funext j
    cases j using Fin.succAboveCases s <;> simp [u]
  have he : aeval u p = 0 := by
    refine funext_set (fun i => Set.range fun z : ℝ => a i * z ^ 2)
      (fun i => infinite_scaled_squares _ (ha i)) fun y hy => ?_
    choose t ht using fun i => hy i (Set.mem_univ _)
    rw [hu, map_zero, ← funext ht]
    exact hz s t
  have h := hu (x ∘ s.succAbove)
  rw [he, map_zero] at h
  have hxe : s.insertNth 0 (x ∘ s.succAbove) = x := by
    funext j
    cases j using Fin.succAboveCases s <;> simp [hx]
  rwa [hxe, eq_comm] at h

end Papers.HeineShephard.Planar.SignDegree
