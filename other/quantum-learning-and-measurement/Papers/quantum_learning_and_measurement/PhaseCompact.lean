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

public import Papers.quantum_learning_and_measurement.PhaseDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compactness and attainment in the two block programs

A positive matrix of trace zero is zero. Compactness on the unit sphere
therefore bounds the whole trace-two slice. Its constrained projection is
the feasible set of cross blocks.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)}

omit [DecidableEq n] in
theorem psd_trace_two_compact :
    IsCompact {T : Mat n | T.PosSemidef ∧ T.trace.re = 2} := by
  classical
  let S := Metric.sphere (0 : Mat n) 1 ∩ {T | T.PosSemidef}
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right isClosed_setOfPred_posSemidef
  have hne : S.Nonempty :=
    ⟨1, mem_sphere_zero_iff_norm.mpr norm_one, PosSemidef.one⟩
  have htrace : Continuous fun T : Mat n => T.trace.re :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  obtain ⟨A, ha, hmin⟩ := hc.exists_isMinOn hne htrace.continuousOn
  have hp : A.PosSemidef := ha.2
  have hpos : 0 < A.trace.re := by
    apply lt_of_le_of_ne (Complex.nonneg_iff.mp hp.trace_nonneg).1
    intro hz
    have h := mem_sphere_zero_iff_norm.mp ha.1
    rw [trace_re_zero hp hz.symm, norm_zero] at h
    exact zero_ne_one h
  apply (isCompact_closedBall (0 : Mat n) (2 / A.trace.re)).of_isClosed_subset
  · rw [Set.ofPred_and]
    exact isClosed_setOfPred_posSemidef.inter (isClosed_eq htrace continuous_const)
  intro X hx
  obtain ⟨hx, htx⟩ := hx
  have hnx : 0 < ‖X‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    norm_num at htx
  have hunit : ‖X‖⁻¹ • X ∈ S := by
    refine ⟨mem_sphere_zero_iff_norm.mpr ?_, hx.smul (by positivity)⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnx.ne']
  have h := isMinOn_iff.mp hmin _ hunit
  change A.trace.re ≤ (‖X‖⁻¹ • X).trace.re at h
  rw [trace_smul, Complex.smul_re, smul_eq_mul, htx, le_inv_mul_iff₀ hnx] at h
  rwa [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hpos]

omit [Nonempty n] in
lemma cross_image :
    {Z | cross V Z} = toBlocks₁₂ ''
      ((calibrated V : Set (Mat (n ⊕ n))) ∩ {T | T.PosSemidef ∧ T.trace.re = 2}) := by
  ext Z
  constructor
  · rintro ⟨F,G,hf,hg,h⟩
    refine ⟨fromBlocks F Z Zᴴ G, ⟨?_, h, ?_⟩, rfl⟩
    · rw [SetLike.mem_coe, calibrated_iff]
      exact fun P hp Q hq => (hf.rp_eq hp).trans (hg.rp_eq hq).symm
    · rw [trace_fromBlocks, hf.trace, hg.trace, Complex.add_re, Complex.one_re]
      norm_num
  · rintro ⟨T, ⟨h₁,h₂,h₃⟩, rfl⟩
    obtain ⟨F,Z,W,G,rfl⟩ := choose_blocks T
    have he := psd_corner_adj h₂
    subst W
    have ht := calibrated_trace h₁
    rw [trace_fromBlocks, Complex.add_re] at h₃
    have htf : F.trace.re = 1 := by linarith
    have hz := calibrated_testers h₁ h₂ (by linarith)
    rw [htf, inv_one, one_smul] at hz
    exact hz

theorem cross_compact (V : Submodule ℝ (Mat n)) :
    IsCompact {Z | cross V Z} := by
  rw [cross_image]
  apply (psd_trace_two_compact.inter_left (calibrated V).isClosed_of_finiteDimensional).image
  exact continuous_id.matrix_submatrix Sum.inl Sum.inr

omit [Nonempty n] [DecidableEq n] in
lemma continuous_trace_mul (J : Mat n) : Continuous fun Z => (J * Z).trace :=
  (continuous_const.matrix_mul continuous_id).matrix_trace

omit [Nonempty n] [DecidableEq n] in
lemma continuous_rp (J : Mat n) : Continuous (rp J) :=
  Complex.continuous_re.comp (continuous_trace_mul J)

theorem cross_attains (hv : traceless V) {f : Mat n → ℝ}
    (hc : ContinuousOn f {Z | cross V Z}) :
    IsGreatest (f '' {Z | cross V Z}) (sSup (f '' {Z | cross V Z})) := by
  obtain ⟨Z,hz,hmax⟩ := (cross_compact V).exists_isMaxOn (cross_nonempty hv) hc
  have h : IsGreatest (f '' {Z | cross V Z}) (f Z) := by
    refine ⟨⟨Z, hz, rfl⟩, ?_⟩
    rintro _ ⟨Y,hy,rfl⟩
    exact isMaxOn_iff.mp hmax _ hy
  rw [h.csSup_eq]
  exact h

/-- The single-copy real support function. -/
def support (V : Submodule ℝ (Mat n)) (J : Mat n) :=
  sSup (rp J '' {Z | cross V Z})

/-- The maximum and minimum agree and both are attained. -/
theorem support_duality (hv : traceless V) (J : Mat n) :
    IsGreatest (rp J '' {Z | cross V Z}) (support V J) ∧
    IsLeast {c | dual V J c} (support V J) := by
  have hg := cross_attains hv (continuous_rp J).continuousOn
  refine ⟨hg, dual_of_bound hv (fun Z hz => hg.2 ⟨Z,hz,rfl⟩), ?_⟩
  intro c hc
  obtain ⟨Z,hz,hval⟩ := hg.1
  unfold support
  rw [← hval]
  exact dual.bound hc hz


end Phase
end

end Papers.quantum_learning_and_measurement
