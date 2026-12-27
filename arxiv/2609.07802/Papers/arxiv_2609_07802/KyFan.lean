/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Defs
public import PaperLib.Analysis.Matrix.OrthonormalPolar

/-!
# Variational representation (1.2)–(1.3)

Ky Fan's maximum principle (`m = 1`, `n = d`): `‖A‖_* = Σ_k σ_k(A) = max_{U ∈ 𝒰_d} Re tr(Uᴴ A)`,
attained exactly at the unitary polar factors `𝒫(A)` of `A`; and the resulting variational
formula for `α_ℂ(d)`. These are the square, unitary-group specializations of PaperLib's
`Matrix.isGreatest_re_trace_isUnitaryCols` and
`Matrix.re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open MeasureTheory ProbabilityTheory Matrix

/-- Every square complex matrix has a unitary polar factor `𝒫(A)`. -/
theorem exists_isOrthonormalPolarFactor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ P ∈ unitaryGroup (Fin d) ℂ, IsOrthonormalPolarFactor A P := by
  obtain ⟨P, hP⟩ := exists_isOrthonormalPolarFactor_of_card_le le_rfl A
  obtain ⟨_, hcols, -⟩ := id hP
  exact ⟨P, isUnitaryCols_iff_mem_unitaryGroup.mp hcols, hP⟩

/-- Equation (1.2), second equality: the maximum is attained at a polar factor `𝒫(A)`, and only
there. -/
theorem re_trace_polar {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P ∈ unitaryGroup (Fin d) ℂ) :
    (trace (Pᴴ * A)).re = A.matrixNuclearNorm ↔ IsOrthonormalPolarFactor A P :=
  re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor
    (isUnitaryCols_iff_mem_unitaryGroup.mpr hP) A

/-- Equation (1.2), first equality: `‖A‖_* = max_{U ∈ 𝒰_d} Re tr(Uᴴ A)`. -/
theorem isGreatest_re_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsGreatest {r | ∃ U ∈ unitaryGroup (Fin d) ℂ, r = (trace (Uᴴ * A)).re}
      A.matrixNuclearNorm := by
  have h := isGreatest_re_trace_isUnitaryCols le_rfl A
  convert h using 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, isUnitaryCols_iff_mem_unitaryGroup, eq_comm]
  rfl

/-- Equation (1.3): `α_ℂ(d) = (d√d)⁻¹ 𝔼[max_{U ∈ 𝒰_d} Re tr(Uᴴ G_d)]`, `d ≥ 1`. -/
theorem alphaC_eq_variational (d : ℕ) (hd : 1 ≤ d) :
    alphaC d = 1 / ((d : ℝ) * Real.sqrt d) *
      ∫ G, sSup {r | ∃ U ∈ unitaryGroup (Fin d) ℂ, r = (trace (Uᴴ * G)).re}
        ∂(stdComplexGaussianMatrix d d) := by
  rw [alphaC_def, ← integral_const_mul]
  congr 1
  funext G
  rw [(isGreatest_re_trace G).csSup_eq, matrixNuclearNorm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  field_simp

end Papers.arxiv_2609_07802
