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

public import Papers.quantum_learning_and_measurement.VectorStar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Dimension cost of the interference term

The image of a memory before a fresh call is a subspace D. A change of phase
makes the overlap of each old derivative with the state real. The radial
part then has no real cross term with a skew generator. Only the subspace
of D orthogonal to the occupied state contributes.
-/

noncomputable section
namespace Phase.VectorMemory
open scoped InnerProductSpace ComplexConjugate
open Submodule Module

variable {p d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Parseval on U converts a row contraction to a trace bound. -/
theorem projected_trace (U : Submodule ℂ E) [FiniteDimensional ℂ U]
    (e : Fin p → E) {ρ : ℝ} (hrow : ∀ z, ∑ i, ‖⟪z, e i⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 * ρ) :
    ∑ i, ‖U.starProjection (e i)‖ ^ 2 ≤ (finrank ℂ U : ℝ) * ρ := by
  let b := stdOrthonormalBasis ℂ U
  have he (i : Fin p) : ‖U.starProjection (e i)‖ ^ 2 =
      ∑ r, ‖⟪(b r : E), e i⟫_ℂ‖ ^ 2 := by
    rw [U.starProjection_apply, Submodule.norm_coe,
      ← b.sum_sq_norm_inner_right (U.orthogonalProjectionOnto (e i))]
    simp_rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin (finrank ℂ U), ρ := by
      refine Finset.sum_le_sum fun r _ => ?_
      simpa only [Submodule.norm_coe, b.norm_eq_one, one_pow, one_mul] using hrow (b r)
    _ = _ := by simp

lemma project_cross (D : Submodule ℂ E) [FiniteDimensional ℂ D]
    {x y z : E} (hx : x ∈ D) (hne : x ≠ 0) (hy : y ∈ D)
    (hr : (⟪x, y⟫_ℂ).im = 0) (hs : (⟪x, z⟫_ℂ).re = 0) :
    (⟪y, z⟫_ℂ).re = (⟪y, ((ℂ ∙ x)ᗮ ⊓ D).starProjection z⟫_ℂ).re := by
  let U := (ℂ ∙ x)ᗮ ⊓ D
  let r : ℝ := (⟪x,y⟫_ℂ).re / ‖x‖ ^ 2
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  have he : ⟪x,y⟫_ℂ = (r : ℂ) * ⟪x,x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, div_mul_cancel₀ _ hnorm]
    exact Complex.ext rfl hr
  have hm : y - (r : ℂ) • x ∈ U := by
    refine ⟨mem_orthogonal_singleton_iff_inner_right.mpr ?_, D.sub_mem hy (D.smul_mem _ hx)⟩
    rw [inner_sub_right, inner_smul_right, he, sub_self]
  have hp : ⟪x, U.starProjection z⟫_ℂ = 0 :=
    mem_orthogonal_singleton_iff_inner_right.mp (U.starProjection_apply_mem z).1
  have h := inner_eq_zero_symm.mp (starProjection_inner_eq_zero z _ hm)
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, inner_sub_right,
    inner_sub_right, hp, sub_zero] at h
  have hj := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.mul_re, hs, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, Complex.zero_re] at hj
  exact sub_eq_zero.mp hj

lemma projected_energy (D : Submodule ℂ E) [FiniteDimensional ℂ D]
    {x : E} (hx : x ∈ D) (hne : x ≠ 0) (hd : finrank ℂ D ≤ d)
    (e : Fin p → E) (hrow : ∀ z, ∑ i, ‖⟪z, e i⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖x‖ ^ 2)
    (he : ∑ i, ‖e i‖ ^ 2 ≤ p * ‖x‖ ^ 2) :
    ∑ i, ‖((ℂ ∙ x)ᗮ ⊓ D).starProjection (e i)‖ ^ 2 ≤
      (min p (d-1) : ℕ) * ‖x‖ ^ 2 := by
  have hdim := finrank_add_inf_finrank_orthogonal ((span_singleton_le_iff_mem x D).mpr hx)
  rw [finrank_span_singleton hne] at hdim
  let U := (ℂ ∙ x)ᗮ ⊓ D
  have hu : finrank ℂ U ≤ d - 1 := by unfold U; omega
  rcases le_total p (d-1) with hp | hp
  · rw [min_eq_left hp]
    exact le_trans (Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (U.norm_starProjection_apply_le (e i)) 2)) he
  · rw [min_eq_right hp]
    exact (projected_trace U e hrow).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (sq_nonneg _))

/-- Complex directional derivatives with real state overlap satisfy the
storage bound, including the zero state of a null history. -/
theorem interference (D : Submodule ℂ E) [FiniteDimensional ℂ D]
    (x : E) (y e : Fin p → E) (hx : x ∈ D) (hd : finrank ℂ D ≤ d)
    (hy : ∀ i, y i ∈ D) (hr : ∀ i, (⟪x, y i⟫_ℂ).im = 0)
    (hs : ∀ i, (⟪x, e i⟫_ℂ).re = 0)
    (hrow : ∀ z, ∑ i, ‖⟪z, e i⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖x‖ ^ 2)
    (he : ∑ i, ‖e i‖ ^ 2 ≤ p * ‖x‖ ^ 2) :
    ∑ i, (⟪y i, e i⟫_ℂ).re ≤
      Real.sqrt (((min p (d-1) : ℕ) : ℝ) * ‖x‖ ^ 2 * ∑ i, ‖y i‖ ^ 2) := by
  suffices ∃ z : Fin p → E, (∀ i, (⟪y i, e i⟫_ℂ).re = (⟪y i, z i⟫_ℂ).re) ∧
      ∑ i, ‖z i‖ ^ 2 ≤ ((min p (d-1) : ℕ) : ℝ) * ‖x‖ ^ 2 by
    obtain ⟨z, hz, hsum⟩ := this
    simp_rw [hz]
    calc
      _ ≤ ∑ i, ‖z i‖ * ‖y i‖ := by
        refine Finset.sum_le_sum fun i _ => (Complex.re_le_norm _).trans ?_
        rw [mul_comm]
        exact norm_inner_le_norm _ _
      _ ≤ _ := Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => ‖z i‖) (fun i => ‖y i‖)).trans
        (mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  by_cases hne : x = 0
  · exact ⟨e, fun _ => rfl, by simpa only [hne, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero] using he⟩
  exact ⟨fun i => ((ℂ ∙ x)ᗮ ⊓ D).starProjection (e i),
    fun i => project_cross D hx hne (hy i) (hr i) (hs i),
    projected_energy D hx hne hd e hrow he⟩

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
