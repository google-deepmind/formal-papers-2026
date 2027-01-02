/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeImplicit
public import Papers.arxiv_2612_50207.FiniteEdgeEnvelope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Derivative of the finite conditional edge in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set

/-- The scalar edge evaluated at its critical point, including the ridge shift. -/
noncomputable def finiteShiftedEdge {n : ℕ} (p : ℕ) (x : ℝ) (h : Fin n → ℝ)
    (t : ℝ) : ℝ :=
  t * x + finiteEdgeMap ((p : ℝ) / n) (finiteSchurWeights h t) (finiteSchurCriticalPoint p h t)

/-- Differentiation of the shifted edge along the finite critical branch. -/
theorem finiteShiftedEdge_hasDerivAt {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (x : ℝ)
    (h : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) :
    HasDerivAt (finiteShiftedEdge p x h)
      (x + (n : ℝ)⁻¹ * ∑ j, (1 + h j / t^2) /
        (1 + finiteSchurCriticalPoint p h t * finiteSchurWeights h t j)^2) t := by
  have hu := finiteSchurCriticalPoint_spec hn hp h ht htop
  exact finiteEdgeEnvelope_hasDerivAt ((p : ℝ) / n) x h (finiteSchurCriticalPoint p h) ht.ne'
    (finiteSchurCriticalPoint_differentiableAt hn hp h ht htop) hu.1.1.ne'
    (fun j ↦ (finiteSchurCriticalPoint_denominator_pos hn hp h ht htop j).ne') hu.2

/-- For nonnegative hat eigenvalues the derivative is strictly greater than the ridge penalty. -/
theorem finiteShiftedEdge_deriv_gt {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (x : ℝ)
    (h : Fin n → ℝ) (hh : ∀ j, 0 ≤ h j) {t : ℝ} (ht : 0 < t)
    (htop : t < Real.sqrt (⨆ j, h j)) : x < deriv (finiteShiftedEdge p x h) t := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [(finiteShiftedEdge_hasDerivAt hn hp x h ht htop).deriv, lt_add_iff_pos_right]
  apply mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  exact div_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg (hh j) (sq_nonneg _)))
    (sq_pos_of_pos (finiteSchurCriticalPoint_denominator_pos hn hp h ht htop j))

/-- With a nonnegative ridge penalty, the finite conditional edge is strictly increasing
throughout its open interval of definition. -/
theorem finiteShiftedEdge_strictMonoOn {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (x : ℝ)
    (h : Fin n → ℝ) (hx : 0 ≤ x) (hh : ∀ j, 0 ≤ h j) :
    StrictMonoOn (finiteShiftedEdge p x h) (Ioo 0 (Real.sqrt (⨆ j, h j))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · intro t ht
    exact (finiteShiftedEdge_hasDerivAt hn hp x h ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    have hmem := interior_subset ht
    exact hx.trans_lt (finiteShiftedEdge_deriv_gt hn hp x h hh hmem.1 hmem.2)

end Papers.arxiv_2612_50207
