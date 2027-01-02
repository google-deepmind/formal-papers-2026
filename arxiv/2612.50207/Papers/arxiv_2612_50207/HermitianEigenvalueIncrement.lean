/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OrderedPencil
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! # Löwner bounds on increments of ordered Hermitian eigenvalues -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem exists_ordered_ordinary_basis {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    ∃ F : OrderedPencilBasis A 1, F.root = hA.eigenvalues₀ := by
  let hs := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hs.eigenvectorBasis finrank_euclideanSpace
  let v := b.toBasis.map (WithLp.linearEquiv 2 ℝ (d → ℝ))
  refine ⟨⟨PosDef.one, v, hA.eigenvalues₀, hA.eigenvalues₀_antitone, ?_, ?_⟩, rfl⟩
  · intro i j
    rw [one_mulVec]
    change WithLp.ofLp (b i) ⬝ᵥ WithLp.ofLp (b j) = _
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
      orthonormal_iff_ite.mp b.orthonormal i j
  · intro i
    rw [one_mulVec]
    exact congrArg WithLp.ofLp (hs.apply_eigenvectorBasis finrank_euclideanSpace i)

/-- If the increment of two real symmetric matrices lies between two scalar matrices,
the increment of every decreasingly ordered eigenvalue lies between the same scalars. -/
theorem hermitian_eigenvalue_increment_bounds {A B : Matrix d d ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {l h : ℝ}
    (hl : l • 1 ≤ B - A) (hh : B - A ≤ h • 1) (j : Fin (Fintype.card d)) :
    l ≤ hB.eigenvalues₀ j - hA.eigenvalues₀ j ∧ hB.eigenvalues₀ j - hA.eigenvalues₀ j ≤ h := by
  have quot (v : d → ℝ) (hv : v ≠ 0) :
      l ≤ generalizedRayleighQuotient B 1 v - generalizedRayleighQuotient A 1 v ∧
      generalizedRayleighQuotient B 1 v - generalizedRayleighQuotient A 1 v ≤ h := by
    have hvv : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial, one_mulVec] using
        (PosDef.one : (1 : Matrix d d ℝ).PosDef).dotProduct_mulVec_pos hv
    have hlo := (Matrix.le_iff.mp hl).dotProduct_mulVec_nonneg v
    have hhi := (Matrix.le_iff.mp hh).dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hlo hhi
    simpa only [generalizedRayleighQuotient, one_mulVec, ← sub_div, le_div_iff₀ hvv,
      div_le_iff₀ hvv] using And.intro hlo hhi
  obtain ⟨F, hF⟩ := exists_ordered_ordinary_basis hA
  obtain ⟨G, hG⟩ := exists_ordered_ordinary_basis hB
  rw [← hF, ← hG]
  constructor
  · obtain ⟨v, hv, hn, hGv⟩ := (G.courantFischer j).2 _ (F.leading_finrank j).ge
    linarith only [(quot v hn).1, (F.courantFischer j).1 v hv hn, hGv]
  · obtain ⟨v, hv, hn, hFv⟩ := (F.courantFischer j).2 _ (G.leading_finrank j).ge
    linarith only [(quot v hn).2, (G.courantFischer j).1 v hv hn, hFv]

end Papers.arxiv_2612_50207
