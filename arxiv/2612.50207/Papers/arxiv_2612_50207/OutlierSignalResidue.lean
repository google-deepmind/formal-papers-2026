/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OutlierSchurResidue
public import Papers.arxiv_2612_50207.OutlierSchurSimpleZero

/-! # The residue at the informative root for fixed ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix
open scoped Topology

/-- Above threshold, every Euclidean unit null vector of the signal Schur matrix gives
the same residue. The denominator is strictly positive. -/
theorem outlierSignalSchur_inverse_residue {g k x y ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    let s := scalarSpectral g k x y (performanceCoordinate g k ρ (x,y))
    let S := outlierSignalSchur g k x y ρ
    let D : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ deriv (fun t ↦ S t i j) s
    ∀ h : Fin 2 → ℝ, h ⬝ᵥ h = 1 → S s *ᵥ h = 0 →
      0 < h ⬝ᵥ (D *ᵥ h) ∧ Tendsto (fun t ↦ (t - s) • (S t)⁻¹) (𝓝[≠] s)
        (𝓝 ((h ⬝ᵥ (D *ᵥ h))⁻¹ • vecMulVec h h)) := by
  intro s S D h hn hkern
  obtain ⟨hs,hzero,hslope,hdiff,_⟩ := outlierSignalSchur_simple_zero hg hk hx hy hsup
  have hd (i j : Fin 2) : HasDerivAt (fun t ↦ S t i j) (D i j) s :=
    (hdiff i j).hasDerivAt
  have hsym : S s 1 0 = S s 0 1 := rfl
  obtain ⟨hu,hv,_⟩ := exteriorTracePair_dyson_spec hg hk hx hy hs
  have htrace : 0 < (S s).trace := by
    rw [Matrix.trace, Fin.sum_univ_two]
    change 0 < g / (exteriorTracePair g k x y s).1 + k / (exteriorTracePair g k x y s).2
    exact add_pos (div_pos hg hu) (div_pos hk hv)
  have hprod := (hasDerivAt_det_of_unit_null hd hsym hn hkern).deriv
  exact ⟨pos_of_mul_pos_right (hprod ▸ hslope) htrace.le,
    schur_inverse_residue_of_simple_det hd hsym hn hkern hzero hslope.ne'⟩

end Papers.arxiv_2612_50207.SphericalDesign
