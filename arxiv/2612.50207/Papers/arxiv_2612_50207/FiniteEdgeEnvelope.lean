/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeBranch
import Mathlib.Tactic

/-! # The derivative of the finite Schur edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207

/-- Differentiating the finite edge along a differentiable solution branch. The
coefficient of the branch derivative vanishes by the scalar edge equation at `t`. -/
theorem finiteEdgeEnvelope_hasDerivAt {n : ℕ} (γ x : ℝ) (h : Fin n → ℝ) (v : ℝ → ℝ)
    {t : ℝ} (ht : t ≠ 0) (hv : DifferentiableAt ℝ v t) (hu : v t ≠ 0)
    (hd : ∀ j, 1 + v t * finiteSchurWeights h t j ≠ 0)
    (hroot : finiteEdgeEquation (finiteSchurWeights h t) (v t) = γ) :
    HasDerivAt (fun s ↦ s*x + finiteEdgeMap γ (finiteSchurWeights h s) (v s))
      (x + (n : ℝ)⁻¹ * ∑ j, (1 + h j/t^2)/(1 + v t*finiteSchurWeights h t j)^2) t := by
  let r := finiteSchurWeights h
  let D := deriv v t / (v t)^2
  have hr (j : Fin n) : HasDerivAt (fun s ↦ r s j) (1 + h j / t^2) t := by
    convert (hasDerivAt_id t).sub ((hasDerivAt_const t (h j)).fun_div (hasDerivAt_id t) ht)
      using 1 <;> first | rfl | simp [id, neg_div]
  have hfirst : HasDerivAt (fun s ↦ -γ / v s) (γ * D) t := by
    convert (hasDerivAt_const t (-γ)).fun_div hv.hasDerivAt hu using 1
    simp [D]
    ring
  have hterm (j : Fin n) : HasDerivAt (fun s ↦ r s j / (1 + v s * r s j))
      ((1 + h j / t^2) / (1 + v t * r t j)^2 -
        (v t * r t j / (1 + v t * r t j))^2 * D) t := by
    have hden := (hv.hasDerivAt.mul (hr j)).const_add 1
    convert (hr j).fun_div hden (hd j) using 1
    dsimp [D]
    have hj : 1 + v t * r t j ≠ 0 := hd j
    field_simp [hj,hu,ht]
    ring
  have hlinear : HasDerivAt (fun s : ℝ ↦ s * x) x t := by simpa using (hasDerivAt_id t).mul_const x
  convert hlinear.add (hfirst.add ((HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ ↦ hterm j)).const_mul ((n : ℝ)⁻¹))) using 1 <;> try rfl
  change (n:ℝ)⁻¹ * ∑ j, (v t * r t j / (1 + v t * r t j))^2 = γ at hroot
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hroot]
  change x + (n:ℝ)⁻¹ * ∑ j, (1 + h j / t^2) / (1 + v t * r t j)^2 = _
  ring

end Papers.arxiv_2612_50207
