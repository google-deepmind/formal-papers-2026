/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianExpectedOracleRegret
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic

/-! # The least posterior eigenvalue at zero signal -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

/-- At zero signal the posterior matrix is diagonal. Its smallest eigenvalue is the
smaller full view dimension divided by the original sample size, for every data set. -/
theorem sphericalPosteriorLowEigenvalues_zero (n p q : ℕ) (z : SphericalSample n p q) :
    (sphericalPosteriorLowEigenvalues n p q 0 z).1 =
      min (((p+1 : ℕ) : ℝ)/n) (((q+1 : ℕ) : ℝ)/n) := by
  classical
  let I := Fin (p+1) ⊕ Fin (q+1)
  let gx := (((p+1 : ℕ) : ℝ)/n)
  let gy := (((q+1 : ℕ) : ℝ)/n)
  let a : I → ℝ := Sum.elim (fun _ ↦ gx) (fun _ ↦ gy)
  let S := empiricalGram (fun i ↦ (z i).ofLp)
  let K := posteriorOracleMatrix S gx gy 0
  have hK := posteriorOracleMatrix_isHermitian S
    (empiricalGram_posSemidef (fun i ↦ (z i).ofLp)).isHermitian gx gy 0
  have hdiag : K = diagonal a := by
    ext (i|i) (j|j) <;> simp [K,posteriorOracleMatrix,a]
  let N := Fintype.card I
  have hN : 0 < N := by dsimp [N,I]; simp
  let last : Fin N := ⟨N-1, by omega⟩
  let e : Fin N ≃ I := Fintype.equivOfCardEq (Fintype.card_fin N)
  have hlast : hK.eigenvalues (e last) = hK.eigenvalues₀ last := by
    change hK.eigenvalues₀ (e.symm (e last)) = _
    rw [e.symm_apply_apply]
  have hs : Set.range hK.eigenvalues = Set.range a := by
    calc
      _ = spectrum ℝ K := hK.spectrum_real_eq_range_eigenvalues.symm
      _ = _ := by rw [hdiag, spectrum_diagonal]
  change hK.eigenvalues₀ last = min gx gy
  apply le_antisymm
  · have bound (i : I) : hK.eigenvalues₀ last ≤ a i := by
      obtain ⟨j,hj⟩ := hs.symm ▸ (Set.mem_range_self i : a i ∈ Set.range a)
      rw [← hj]
      change hK.eigenvalues₀ last ≤ hK.eigenvalues₀ (e.symm j)
      apply hK.eigenvalues₀_antitone
      exact Fin.le_iff_val_le_val.mpr (by have := (e.symm j).isLt; dsimp [last]; omega)
    exact le_min (bound (Sum.inl 0)) (bound (Sum.inr 0))
  · obtain ⟨i,hi⟩ := hs ▸ (Set.mem_range_self (e last) :
        hK.eigenvalues (e last) ∈ Set.range hK.eigenvalues)
    rw [hlast] at hi
    rw [← hi]
    cases i with
    | inl _ => exact min_le_left _ _
    | inr _ => exact min_le_right _ _

end Papers.arxiv_2612_50207
