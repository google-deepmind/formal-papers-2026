/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeNormalize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
namespace Score

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : E} {W : ι → E} {B : ω → E} {Y : ι → ω → E} {G : Mat ι}

omit [DecidableEq ι] in
theorem synthesize (hg : ∀ i j, ⟪W i, W j⟫_ℂ = G i j) (u : ι → ℂ) :
    ‖∑ i, u i • W i‖ ^ 2 = (star u ⬝ᵥ G *ᵥ u).re := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),RCLike.re_to_complex]
  congr 1
  rw [sum_inner]
  simp only [inner_smul_left,inner_sum,inner_smul_right,hg,Matrix.mulVec,dotProduct,
    Pi.star_apply,Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem synthesis_bound (hg : ∀ i j, ⟪W i, W j⟫_ℂ = G i j)
    (hw : Window G) (u : ι → ℂ) :
    ‖∑ i, u i • W i‖ ^ 2 ≤ 2 * ∑ i, ‖u i‖ ^ 2 := by
  have h := (Complex.nonneg_iff.mp (hw.upper.dotProduct_mulVec_nonneg u)).1
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,Complex.sub_re,sub_nonneg,← synthesize hg] at h
  have he : (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
    simpa using (star_diagonal (WithLp.toLp 2 u : EuclideanSpace ℂ ι)).trans
      (EuclideanSpace.norm_sq_eq _)
  simpa [Complex.mul_re,he] using h

omit [DecidableEq ι] in
theorem analysis_eq (W : ι → E) (X : E) :
    (⟪∑ i, ⟪W i,X⟫_ℂ • W i,X⟫_ℂ).re = ∑ i, ‖⟪W i,X⟫_ℂ‖ ^ 2 := by
  simp only [sum_inner,inner_smul_left,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.re_sum,Complex.ofReal_re]

theorem bessel (hg : ∀ i j, ⟪W i, W j⟫_ℂ = G i j)
    (hw : Window G) (X : E) :
    ∑ i, ‖⟪W i,X⟫_ℂ‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 := by
  let u := fun i => ⟪W i,X⟫_ℂ
  let r := ∑ i, ‖u i‖^2
  let y := ∑ i, u i • W i
  have hr : 0 ≤ r := sum_nonneg fun _ _ => sq_nonneg _
  have hy : ‖y‖^2 ≤ 2 * r := synthesis_bound hg hw u
  have hx : r ≤ ‖y‖ * ‖X‖ :=
    (analysis_eq W X).symm.trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  have h := pow_le_pow_left₀ hr hx 2
  rw [mul_pow] at h
  have hz := h.trans (mul_le_mul_of_nonneg_right hy (sq_nonneg ‖X‖))
  change r ≤ _
  by_contra! he
  nlinarith [sq_nonneg ‖X‖]

end Score
end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
