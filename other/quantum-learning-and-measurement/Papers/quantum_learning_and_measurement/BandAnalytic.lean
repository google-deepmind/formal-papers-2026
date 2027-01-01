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

public import Papers.quantum_learning_and_measurement.BandFlow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Analytic dependence of the terminal state on frequency. Derived from the
almost-everywhere evolution equations by a comparison of difference quotients. -/
noncomputable section
open Complex Real Filter Set Metric Topology Asymptotics
namespace QuantumLearning.Band
open MeasureTheory
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
attribute [local instance] realSpace

namespace Dynamics

variable {D : Dynamics V} {ψ : ℂ → ℝ → V} {u : V}

/-- A dimension-independent estimate from the maximum along the path. -/
lemma forced {γ : ℝ → V} {B : ℝ} (hB : 0 ≤ B) {z : ℂ} (hz : 0 ≤ z.re)
    (hγ : AbsolutelyContinuousOnInterval γ 0 D.T) (h0 : γ 0 = 0)
    (he : ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
      ∃ r : V, ‖r‖ ≤ B ∧ HasDerivAt γ (D.gen z t (γ t) + r) t)
    {t : ℝ} (ht : t ∈ Icc 0 D.T) : ‖γ t‖ ≤ 2 * D.T * B := by
  have hc := hγ.continuousOn.norm
  rw [uIcc_of_le D.T0] at hc
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hc
  refine (hmax ht).trans ?_
  have hm : ∀ᵐ v ∂volume.restrict (Icc 0 D.T),
      deriv (fun x => ‖γ x‖^2) v ≤ 2 * ‖γ s‖ * B := by
    filter_upwards [he,D.dissipative,ae_restrict_mem measurableSet_Icc] with v hh hd hv
    obtain ⟨r,hr,hder⟩ := hh
    rw [hder.norm_sq.deriv,inner_add_right,hd]
    have hmul := mul_le_mul (show ‖γ v‖ ≤ ‖γ s‖ from hmax hv) hr
      (norm_nonneg _) (norm_nonneg _)
    have hneg : -z.re * ‖D.A v (γ v)‖^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith only [hneg,hmul,real_inner_bound (γ v) r]
  have hi := ac_bound (ac_norm_sq (ac_subinterval hs hγ)) hs.1 intervalIntegrable_const
    (hm.filter_mono (ae_mono (Measure.restrict_mono_set _ (Icc_subset_Icc_right hs.2))))
  rw [h0,norm_zero,intervalIntegral.integral_const,smul_eq_mul] at hi
  have hT := D.T0
  have hp := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ 2 * ‖γ s‖ * B by positivity)
  change ‖γ s‖ ≤ _
  by_cases h : ‖γ s‖ = 0
  · rw [h]
    positivity
  exact le_of_mul_le_mul_left (by linarith only [hi,hp]) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm
      h))

/-- `sensitivity` is given by `2*D.T*D.M`. -/
def sensitivity (D : Dynamics V) : ℝ := 2*D.T*D.M

lemma sensitivity_nonneg (D : Dynamics V) : 0 ≤ D.sensitivity :=
  mul_nonneg (mul_nonneg (by norm_num) D.T0) D.M0

theorem Solution.lipschitz (S : D.Solution ψ u) {z w : ℂ}
    (hz : 0 ≤ z.re) (hw : 0 ≤ w.re)
    {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    ‖ψ w t - ψ z t‖ ≤ D.sensitivity*‖w-z‖ := by
  have he : ∀ᵐ s ∂volume.restrict (Icc 0 D.T),
      ∃ r : V, ‖r‖ ≤ D.M*‖w-z‖ ∧
         HasDerivAt (ψ w - ψ z) (D.gen z s ((ψ w - ψ z) s) + r) s := by
    filter_upwards [S.ode z hz,S.ode w hw,D.coeff,ae_restrict_mem measurableSet_Icc]
      with s h1 h2 hc hs
    refine ⟨(z-w) • D.G s (ψ w s),?_,?_⟩
    · rw [norm_smul,norm_sub_rev,mul_comm]
      exact mul_le_mul_of_nonneg_right
        (((D.G s).le_of_opNorm_le hc.1 _).trans
          (mul_le_of_le_one_right D.M0 (S.contract hw hs))) (norm_nonneg _)
    · rw [← D.gen_sub,Pi.sub_apply,map_sub,
        show D.gen z s (ψ w s) - D.gen z s (ψ z s) +
          (D.gen w s (ψ w s) - D.gen z s (ψ w s)) =
          D.gen w s (ψ w s) - D.gen z s (ψ z s) by abel]
      exact h2.sub h1
  rw [sensitivity,mul_assoc (2*D.T)]
  exact forced (mul_nonneg D.M0 (norm_nonneg _)) hz ((S.ac w hw).sub (S.ac z hz))
    (by simp [S.start w hw,S.start z hz]) he ht

/-- Difference quotient of the state with respect to the complex parameter. -/
def quot (ψ : ℂ → ℝ → V) (z w : ℂ) : ℝ → V :=
  (w-z)⁻¹ • (ψ w - ψ z)

lemma Solution.quot_ode (S : D.Solution ψ u) {z w : ℂ}
    (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hne : w ≠ z) :
    ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
    HasDerivAt (quot ψ z w) (D.gen z t (quot ψ z w t) - D.G t (ψ w t)) t := by
  filter_upwards [S.ode z hz,S.ode w hw] with t h1 h2
  have hh := (h2.sub h1).const_smul (w-z)⁻¹
  have hgen : D.gen w t (ψ w t) - D.gen z t (ψ z t) =
      D.gen z t (ψ w t - ψ z t) - (w-z) • D.G t (ψ w t) := by
    rw [map_sub,← neg_sub z w,neg_smul,←D.gen_sub]
    abel
  rw [hgen,smul_sub _ (D.gen z t (ψ w t - ψ z t)),inv_smul_smul₀ (sub_ne_zero.mpr hne),
      ← map_smul] at hh
  exact hh

lemma Solution.slope_bound (S : D.Solution ψ u) {z w v : ℂ}
    (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hv : 0 ≤ v.re)
    (hwz : w ≠ z) (hvz : v ≠ z) :
    ‖slope (fun a => ψ a D.T) z w - slope (fun a => ψ a D.T) z v‖ ≤
      D.sensitivity^2*‖w-v‖ := by
  have h0 : (quot ψ z w - quot ψ z v) 0 = 0 := by
    simp [quot,S.start _ hz,S.start _ hw,S.start _ hv]
  have hac : AbsolutelyContinuousOnInterval (quot ψ z w - quot ψ z v) 0 D.T :=
    (((S.ac _ hw).sub (S.ac _ hz)).const_smul _).sub (((S.ac _ hv).sub (S.ac _ hz)).const_smul _)
  have he : ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
      ∃ r : V, ‖r‖ ≤ D.M*(D.sensitivity*‖w-v‖) ∧
        HasDerivAt (quot ψ z w - quot ψ z v)
          (D.gen z t ((quot ψ z w - quot ψ z v) t) + r) t := by
    filter_upwards [S.quot_ode hz hw hwz,S.quot_ode hz hv hvz,
      D.coeff,ae_restrict_mem measurableSet_Icc] with t h1 h2 hc ht
    refine ⟨-D.G t (ψ w t - ψ v t),?_,?_⟩
    · rw [norm_neg]
      exact ((D.G t).le_of_opNorm_le hc.1 _).trans
        (mul_le_mul_of_nonneg_left (S.lipschitz hv hw ht) D.M0)
    · have hh := h1.sub h2
      convert hh using 1
      rw [Pi.sub_apply,map_sub,map_sub]
      abel
  rw [slope_def_module,slope_def_module,
      show D.sensitivity^2*‖w-v‖ = 2*D.T*(D.M*(D.sensitivity*‖w-v‖)) by
        unfold sensitivity
        ring]
  exact forced (mul_nonneg D.M0 (mul_nonneg D.sensitivity_nonneg (norm_nonneg _))) hz
    hac h0 he ⟨D.T0,le_rfl⟩

theorem Solution.differentiable [CompleteSpace V] (S : D.Solution ψ u) {z : ℂ}
    (hz : 0 < z.re) : DifferentiableAt ℂ (fun a => ψ a D.T) z := by
  let f (a : ℂ) := ψ a D.T
  have h : Cauchy (map (slope f z) (𝓝[≠] z)) := by
    rw [Metric.cauchy_iff]
    refine ⟨by infer_instance, fun ε hε => ?_⟩
    let δ := ε / (2 * (D.sensitivity^2 + 1))
    have hd : 0 < δ := by unfold δ; positivity
    let U := {w : ℂ | 0 < w.re ∧ w ≠ z ∧ dist w z < δ}
    have hu : U ∈ 𝓝[≠] z := by
      have hr := (continuous_re.continuousAt (x := z)).eventually (lt_mem_nhds hz)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hr,self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hd)] with w hw hne hh
      exact ⟨hw,hne,hh⟩
    refine ⟨slope f z '' U,image_mem_map hu,?_⟩
    rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [dist_eq_norm]
    refine (S.slope_bound hz.le hw.1.le hv.1.le hw.2.1 hv.2.1).trans_lt ?_
    have ht := (dist_triangle_right w v z).trans_lt (add_lt_add hw.2.2 hv.2.2)
    rw [dist_eq_norm] at ht
    calc
      _ ≤ (D.sensitivity^2+1) * ‖w-v‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (norm_nonneg _)
      _ < (D.sensitivity^2+1) * (δ+δ) := mul_lt_mul_of_pos_left ht (by positivity)
      _ = ε := by unfold δ; field_simp; ring
  obtain ⟨a,ha⟩ := CompleteSpace.complete h
  exact (hasDerivAt_iff_tendsto_slope.mpr
    (show Tendsto (slope f z) (𝓝[≠] z) (𝓝 a) from ha)).differentiableAt

/-- Extend outside the closed right half-plane by the boundary value
at the same imaginary coordinate. This extension is only used for continuity. -/
def project (z : ℂ) : ℂ := ⟨max 0 z.re,z.im⟩

lemma project_eq {z : ℂ} (hz : 0 ≤ z.re) : project z = z := by
  simp [project,max_eq_right hz]

lemma project_cont : Continuous project := by
  have he : project = fun z : ℂ => ↑(max 0 z.re) + ↑z.im * I := by
    funext z
    apply Complex.ext <;> simp [project]
  rw [he]
  fun_prop

/-- `output` is given by `ψ (project z) D.T`. -/
def output (D : Dynamics V) (ψ : ℂ → ℝ → V) (z : ℂ) : V := ψ (project z) D.T

lemma output_eq {z : ℂ} (hz : 0 ≤ z.re) : D.output ψ z = ψ z D.T := by
  rw [output,project_eq hz]

theorem Solution.output_cont (S : D.Solution ψ u) : Continuous (D.output ψ) := by
  have hl : LipschitzOnWith D.sensitivity.toNNReal
      (fun z => ψ z D.T) {z : ℂ | 0 ≤ z.re} := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm, Real.coe_toNNReal _ D.sensitivity_nonneg]
    exact S.lipschitz hy hx ⟨D.T0,le_rfl⟩
  exact hl.continuousOn.comp_continuous project_cont (fun z => le_max_left _ z.re)

theorem Solution.output_diff [CompleteSpace V] (S : D.Solution ψ u) {z : ℂ}
    (hz : 0 < z.re) : DifferentiableAt ℂ (D.output ψ) z := by
  refine (S.differentiable hz).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_re.continuousAt (x := z)).eventually (lt_mem_nhds hz)] with w hw
  exact output_eq (le_of_lt hw)

end Dynamics
end QuantumLearning.Band
end

end Papers.quantum_learning_and_measurement
