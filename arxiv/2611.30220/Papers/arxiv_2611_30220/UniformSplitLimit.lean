/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.FixedMarginalSlope
public import Papers.arxiv_2611_30220.FixedMarginalSpectrum

/-! The boundary slope from splitting any coordinate of the uniform ancillary spectrum. -/
public section
noncomputable section
open Filter Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2611_30220.Ancilla
open Papers.arxiv_2611_30220.ConditionalContinuity

/-- Splitting any one of the equal ancillary eigenvalues has right-hand slope 1/k. -/
theorem uniform_splitSlope_tendsto (C : Type*) [Fintype C] [Nonempty C] (i : C) :
    Tendsto (splitSlope (fun _ : C ↦ 1 / (Fintype.card C : ℝ)) i) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / (Fintype.card C : ℝ))) := by
  classical
  let M := uniformMatrix C
  let hM : M.PosSemidef := (uniformMatrix_density C).1
  let w := hM.isHermitian.eigenvalues
  let c : ℂ := 1 / (Fintype.card C : ℂ)
  let U := Unitary.conjStarAlgAut ℂ _ hM.isHermitian.eigenvectorUnitary
  have hm : M = c • 1 := rfl
  have hd : diagonal (fun j ↦ (w j : ℂ)) = c • 1 := by
    apply U.injective
    change U (diagonal (fun j ↦ (w j : ℂ))) = U (c • 1)
    rw [map_smul, map_one, ← hm]
    exact hM.isHermitian.spectral_theorem.symm
  have hw (j : C) : w j = 1 / (Fintype.card C : ℝ) := by
    have hc : (w j : ℂ) = c := by simpa using congrArg (fun N : Matrix C C ℂ ↦ N j j) hd
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one] using hc
  obtain ⟨j, _, htop⟩ := exists_spatialSign_top_coordinate hM (uniformMatrix_density C).2
  change (∫ t in Ioi (0 : ℝ), w j / (1 + t * w j) * ∏ a, (1 + t * w a)⁻¹) =
    ‖spatialSign (uniformMatrix C)‖ at htop
  simp only [hw, spatialSign_norm_maximallyMixed] at htop
  have hk : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlim := splitSlope_tendsto (fun _ : C ↦ 1 / (Fintype.card C : ℝ))
    (fun _ ↦ (one_div_pos.mpr hk).le) i (one_div_pos.mpr hk)
  rwa [htop] at hlim

end Papers.arxiv_2611_30220.Ancilla
