/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteShiftedEdgeDerivative
public import Papers.arxiv_2612_50207.RidgeHatContraction
public import Papers.arxiv_2612_50207.StrongSignalSeparation

/-! # The derivative of the conditional edge for the sample ridge hat matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Set
open scoped MatrixOrder

/-- For the ridge hat spectrum, the derivative of the conditional edge exceeds
the first-view penalty throughout the interval before the upper spectral endpoint. -/
theorem ridgeHat_finiteShiftedEdge_hasDerivAt {n p q : ℕ} (hn : 0 < n) (hp : 0 < p)
    (Y : Matrix (Fin n) (Fin q) ℝ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    let h := (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).isHermitian.eigenvalues
    ∀ t : ℝ, 0 < t → t < Real.sqrt (⨆ j, h j) →
      HasDerivAt (finiteShiftedEdge p x h)
        (x + (n:ℝ)⁻¹ * ∑ j, (1+h j/t^2)/(1+finiteSchurCriticalPoint p h t*finiteSchurWeights h t j)^2) t ∧
      x < deriv (finiteShiftedEdge p x h) t := by
  intro h t ht htop
  have hh : ∀ j, 0 ≤ h j :=
    (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).eigenvalues_nonneg
  exact ⟨finiteShiftedEdge_hasDerivAt hn hp x h ht htop,
    finiteShiftedEdge_deriv_gt hn hp x h hh ht htop⟩

/-- For known-mean or sample-centered observations, a nonnegative first-view
penalty makes the conditional edge strictly increasing, so it has at most one zero
in the admissible interval. Both designs use the n observed rows and divisor n. -/
theorem ridgeHat_finiteShiftedEdge_strictMonoOn {n p q : ℕ} {Ω : Type*}
    (hn : 0 < n) (hp : 0 < p) (R : Fin n → Ω → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin q)) (c : Bool) (ω : Ω) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    let Y := ccaAnalysisRows R m c ω
    let h := (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).isHermitian.eigenvalues
    let U := Ioo 0 (Real.sqrt (⨆ j, h j))
    StrictMonoOn (finiteShiftedEdge p x h) U ∧
      Set.Subsingleton {t ∈ U | finiteShiftedEdge p x h t = 0} := by
  intro Y h U
  have hh : ∀ j, 0 ≤ h j :=
    (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).eigenvalues_nonneg
  have hmono := finiteShiftedEdge_strictMonoOn hn hp x h hx hh
  refine ⟨hmono,?_⟩
  rintro a ⟨ha,ha₀⟩ b ⟨hb,hb₀⟩
  exact hmono.injOn ha hb (ha₀.trans hb₀.symm)

end Papers.arxiv_2612_50207
