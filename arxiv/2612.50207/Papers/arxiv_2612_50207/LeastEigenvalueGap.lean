/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! # The quadratic form on the complement of the least eigendirection -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped InnerProductSpace

/-- A gap between the last two ordered eigenvalues gives a lower bound on the
quadratic form of the shifted matrix on the complement of its least eigenvector. -/
theorem exists_least_eigenvector_gap {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (hA : A.IsHermitian) (dim : 2 ≤ Fintype.card d) (κ g : ℝ)
    (hκ : hA.eigenvalues₀ ⟨Fintype.card d - 1, by omega⟩ = κ)
    (hgap : κ + g ≤ hA.eigenvalues₀ ⟨Fintype.card d - 2, by omega⟩) :
    ∃ u : d → ℝ, u ≠ 0 ∧ A *ᵥ u = κ • u ∧ ∀ v : d → ℝ, u ⬝ᵥ v = 0 →
      g * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((A - κ • 1) *ᵥ v) := by
  classical
  let last : Fin (Fintype.card d) := ⟨Fintype.card d - 1, by omega⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  let b := hA.eigenvectorBasis
  let u := fun i ↦ (b i).ofLp
  have he (i : d) : A *ᵥ u i = hA.eigenvalues i • u i := hA.mulVec_eigenvectorBasis i
  have hlast : hA.eigenvalues (e last) = κ := by simpa [IsHermitian.eigenvalues, e, last] using hκ
  refine ⟨u (e last), fun h ↦ b.toBasis.ne_zero _ (WithLp.ofLp_injective 2 h), ?_, ?_⟩
  · rw [he, hlast]
  intro v hv
  let c := fun i ↦ v ⬝ᵥ u i
  have hvsum : ∑ i, c i • u i = v := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_sum, ofLp_toLp,
      ofLp_smul, c, u] using congrArg WithLp.ofLp (b.sum_repr' (toLp 2 v))
  have hlen : v ⬝ᵥ v = ∑ i, c i ^ 2 := calc
    _ = v ⬝ᵥ (∑ i, c i • u i) := congrArg (v ⬝ᵥ ·) hvsum.symm
    _ = _ := by simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, c, sq]
  have hform : v ⬝ᵥ (A *ᵥ v) = ∑ i, hA.eigenvalues i * c i ^ 2 := calc
    _ = v ⬝ᵥ (A *ᵥ (∑ i, c i • u i)) := congrArg (fun z ↦ v ⬝ᵥ (A *ᵥ z)) hvsum.symm
    _ = _ := by
      simp only [mulVec_sum, mulVec_smul, he, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [c]; ring
  have hlower : (κ + g) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
    rw [hlen, hform, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = e last
    · have hz : c i = 0 := hi ▸ (dotProduct_comm v (u (e last))).trans hv
      simp [hz]
    · have hi' : e.symm i ≠ last := by
        intro h
        exact hi (by simpa using congrArg e h)
      have hidx : e.symm i ≤ (⟨Fintype.card d - 2, by omega⟩ : Fin (Fintype.card d)) := by
        have hne : (e.symm i).val ≠ Fintype.card d - 1 := fun h ↦ hi' (Fin.ext h)
        have := (e.symm i).isLt
        change (e.symm i).val ≤ Fintype.card d - 2
        omega
      exact mul_le_mul_of_nonneg_right (hgap.trans (hA.eigenvalues₀_antitone hidx)) (sq_nonneg _)
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith only [hlower]

end Papers.arxiv_2612_50207
