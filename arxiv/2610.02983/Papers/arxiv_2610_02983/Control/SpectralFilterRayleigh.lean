module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Control.FilterRayleighBound
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The spectral terminal space in Remark 7.4 satisfies the paper's Rayleigh bound. -/
public noncomputable section

namespace Papers.arxiv_2610_02983.Physical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The space spanned by all eigenvectors at eigenvalues at most the physical cutoff. -/
@[expose] def spectralFilterSpace (A : X →L[ℝ] X) (cutoff : ℝ) : Submodule ℝ X :=
  Submodule.span ℝ {x | ∃ ev : ℝ, ev ≤ cutoff ∧ A x = ev • x}

/-- Higher modes are orthogonal to the entire spectral span, including combinations of
eigenvectors belonging to several different retained eigenvalues. -/
private theorem spectralFilter_orthogonal (A : X →L[ℝ] X) (hA : A.IsSymmetric)
    {cutoff ev : ℝ} (hHigh : cutoff < ev) (z : X) (hz : A z = ev • z)
    {x : X} (hx : x ∈ spectralFilterSpace A cutoff) : inner ℝ x z = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨μ, hμ, hv⟩ := hv
    have h : inner ℝ (A v) z = inner ℝ v (A z) := hA v z
    rw [hv, hz, real_inner_smul_left, real_inner_smul_right] at h
    exact (mul_eq_zero.mp (show (μ - ev) * inner ℝ v z = 0 by
      rw [sub_mul, h, sub_self])).resolve_left
      (sub_ne_zero.mpr (hμ.trans_lt hHigh).ne)
  | zero => exact inner_zero_left _
  | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
  | smul c v _ hv => rw [real_inner_smul_left, hv, mul_zero]

/-- The Rayleigh supremum of the actual low spectral subspace is at most its cutoff. -/
theorem spectralFilter_rayleigh_le [FiniteDimensional ℝ X] (A : X →L[ℝ] X)
    (hA : A.IsSymmetric) {cutoff : ℝ} (hc : 0 ≤ cutoff) :
    filterRayleigh A (spectralFilterSpace A cutoff) ≤ cutoff := by
  classical
  let n := Module.finrank ℝ X
  let E := hA.eigenvectorBasis (n := n) rfl
  let ev := hA.eigenvalues (n := n) rfl
  have hEig (i : Fin n) : A (E i) = ev i • E i := hA.apply_eigenvectorBasis rfl i
  apply filterRayleigh_le_of_energy_bound A _ hc
  intro x hx
  rw [← real_inner_self_eq_norm_sq, ← E.sum_inner_mul_inner (A x) x,
    ← E.sum_inner_mul_inner x x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hpair : inner ℝ (A x) (E i) = inner ℝ x (A (E i)) := hA x (E i)
  rw [hpair, hEig i, real_inner_smul_right, real_inner_comm x (E i)]
  by_cases hi : ev i ≤ cutoff
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hi (mul_self_nonneg (inner ℝ x (E i)))
  · rw [spectralFilter_orthogonal A hA (lt_of_not_ge hi) (E i) (hEig i) hx]
    simp

/-- The spectral filter with the physical cutoff from Remark 7.4 satisfies the
terminal-space condition for the filtered reversal estimate. -/
theorem spectralFilter_physical_rayleigh [FiniteDimensional ℝ X] (A : X →L[ℝ] X)
    (hA : A.IsSymmetric) {T θ d₀ S : ℝ} (hT : 0 < T) (hcut : 0 ≤ θ * d₀ * S) :
    T * filterRayleigh A (spectralFilterSpace A (θ * d₀ * S / T)) ≤ θ * d₀ * S := by
  have h := spectralFilter_rayleigh_le A hA (div_nonneg hcut hT.le)
  calc
    _ ≤ T * (θ * d₀ * S / T) := mul_le_mul_of_nonneg_left h hT.le
    _ = θ * d₀ * S := by field_simp

end Papers.arxiv_2610_02983.Physical
