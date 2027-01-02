/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! # The finite scalar edge equation for signed sample covariance -/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Filter
open scoped Topology

/-- The left side of the finite scalar edge equation. -/
noncomputable def finiteEdgeEquation {n : ℕ} (r : Fin n → ℝ) (u : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j, (u * r j / (1 + u * r j)) ^ 2

/-- The inverse Stieltjes transform for the finite list of signed weights. -/
noncomputable def finiteEdgeMap {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) (u : ℝ) : ℝ :=
  -γ / u + (n : ℝ)⁻¹ * ∑ j, r j / (1 + u * r j)

/-- Away from the poles, differentiate each summand of the edge equation. -/
theorem finiteEdgeEquation_hasDerivAt {n : ℕ} (r : Fin n → ℝ) {u : ℝ}
    (hden : ∀ j, 1 + u * r j ≠ 0) :
    HasDerivAt (finiteEdgeEquation r)
      ((n : ℝ)⁻¹ * ∑ j, 2 * u * (r j)^2 / (1 + u * r j)^3) u := by
  have hterm (j : Fin n) : HasDerivAt (fun x : ℝ ↦ (x * r j / (1 + x * r j))^2)
      (2 * u * (r j)^2 / (1 + u * r j)^3) u := by
    have h := (hasDerivAt_id u).mul_const (r j)
    convert ((h.fun_div (h.const_add 1) (hden j)).pow 2) using 1
    · funext x; rfl
    · simp [id]; field_simp [hden j]; ring
  exact (HasDerivAt.fun_sum (fun j _ ↦ hterm j)).const_mul _

/-- Before the first pole a negative weight makes the derivative strictly positive. -/
theorem finiteEdgeEquation_deriv_pos {n : ℕ} (r : Fin n → ℝ) {u : ℝ} (hu : 0 < u)
    (hden : ∀ j, 0 < 1 + u * r j) (hr : ∃ j, r j < 0) :
    0 < deriv (finiteEdgeEquation r) u := by
  rw [(finiteEdgeEquation_hasDerivAt r (fun j ↦ (hden j).ne')).deriv]
  obtain ⟨k,hk⟩ := hr
  have hn : 0 < (n : ℝ) := by exact_mod_cast k.pos
  apply mul_pos (inv_pos.mpr hn)
  apply Finset.sum_pos'
  · intro j _
    exact div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (pow_nonneg (hden j).le _)
  · exact ⟨k,Finset.mem_univ _,div_pos (mul_pos (by positivity) (sq_pos_of_neg hk))
      (pow_pos (hden k) _)⟩

/-- The critical points of the inverse Stieltjes transform solve the scalar edge equation. -/
theorem finiteEdgeMap_hasDerivAt {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {u : ℝ}
    (hu : u ≠ 0) (hden : ∀ j, 1 + u * r j ≠ 0) :
    HasDerivAt (finiteEdgeMap γ r) ((γ - finiteEdgeEquation r u) / u^2) u := by
  have hfirst : HasDerivAt (fun x : ℝ ↦ -γ / x) (γ / u^2) u := by
    convert (hasDerivAt_const u (-γ)).fun_div (hasDerivAt_id u) hu using 1 <;> simp [id]
  have hterm (j : Fin n) : HasDerivAt (fun x : ℝ ↦ r j / (1 + x * r j))
      (-((u * r j / (1 + u * r j))^2) / u^2) u := by
    have h := ((hasDerivAt_id u).mul_const (r j)).const_add 1
    convert (hasDerivAt_const u (r j)).fun_div h (hden j) using 1 <;>
      first | rfl | (simp [id]; field_simp [hu,hden j])
  convert hfirst.add ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hterm j)).const_mul
    ((n : ℝ)⁻¹)) using 1 <;> try rfl
  unfold finiteEdgeEquation
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  ring

/-- At a solution, the second derivative is the negative derivative of the edge equation
divided by the square of the solution. -/
theorem finiteEdgeMap_curvature_eq {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {u : ℝ}
    (hu : u ≠ 0) (hden : ∀ j, 1 + u * r j ≠ 0) (hroot : finiteEdgeEquation r u = γ) :
    deriv (deriv (finiteEdgeMap γ r)) u = -deriv (finiteEdgeEquation r) u / u^2 := by
  have hnear : deriv (finiteEdgeMap γ r) =ᶠ[𝓝 u]
      (fun x ↦ (γ - finiteEdgeEquation r x) / x^2) := by
    have h₁ : ∀ᶠ x in 𝓝 u, ∀ j, 1 + x * r j ≠ 0 := by
      apply eventually_all.mpr
      intro j
      exact ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt).eventually_ne
        (hden j)
    filter_upwards [h₁,(continuousAt_id.eventually_ne hu)] with x hx hx₀
    exact (finiteEdgeMap_hasDerivAt γ r hx₀ hx).deriv
  have h := finiteEdgeEquation_hasDerivAt r hden
  have hz := (h.const_sub γ).fun_div ((hasDerivAt_id u).pow 2) (pow_ne_zero 2 hu)
  rw [hnear.deriv_eq]
  change deriv (fun x ↦ (γ - finiteEdgeEquation r x) / (id ^ (2 : ℕ)) x) u = _
  rw [hz.deriv, h.deriv, hroot]
  simp [id]
  field_simp [hu]

/-- A positive solution before the first pole is a nondegenerate maximum of the edge map. -/
theorem finiteEdgeMap_curvature_neg {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {u : ℝ} (hu : 0 < u)
    (hden : ∀ j, 0 < 1 + u * r j) (hr : ∃ j, r j < 0) (hroot : finiteEdgeEquation r u = γ) :
    deriv (deriv (finiteEdgeMap γ r)) u < 0 := by
  rw [finiteEdgeMap_curvature_eq γ r hu.ne' (fun j ↦ (hden j).ne') hroot]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (finiteEdgeEquation_deriv_pos r hu hden hr))
    (sq_pos_of_pos hu)

end Papers.arxiv_2612_50207
