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

public import Papers.quantum_learning_and_measurement.BandMeasurement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! A bound before any measurement or partial trace. -/
noncomputable section
open Complex Real Filter Set Metric Topology Asymptotics
namespace QuantumLearning.Band
open MeasureTheory
open scoped InnerProductSpace

variable {f : ℂ → ℂ} {E : ℝ}

/-- `mix` is given by `↑(1-s) + ↑s*u`. -/
def mix (s : ℝ) (u : ℂ) : ℂ := ↑(1-s) + ↑s*u

lemma mix_loss (u : ℂ) (s : ℝ) :
    ‖mix s u‖^2 = 1 - 2 * (s*(1-s)*(1-u.re)) - s^2 * (1 - ‖u‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,mix,Complex.ofReal_sub,
    ofReal_one,add_re,sub_re,add_im,sub_im,one_re,one_im,ofReal_re,ofReal_im,
    re_ofReal_mul,im_ofReal_mul]
  ring

lemma mix_bound {u : ℂ} (h : ‖u‖ ≤ 1) (s : ℝ) :
    Real.exp (s*(1-s)*(1-u.re)) * ‖mix s u‖ ≤ 1 := by
  let g := s*(1-s)*(1-u.re)
  have hl : ‖mix s u‖^2 ≤ Real.exp (-g)*Real.exp (-g) := by
    rw [mix_loss,←Real.exp_add]
    have hh := Real.add_one_le_exp (-g + -g)
    have hu : 0 ≤ 1 - ‖u‖^2 := by nlinarith [norm_nonneg u]
    have hn := mul_nonneg (sq_nonneg s) hu
    unfold g at *
    linarith only [hh,hn]
  have he := le_of_sq_le_sq (show ‖mix s u‖^2 ≤ (Real.exp (-g))^2 by rw [sq (Real.exp _)]; exact hl)
    (Real.exp_pos _).le
  change Real.exp g * _ ≤ _
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos g).le).trans ?_
  rw [←Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem quadratic_interval (R : Readout (fun _ : Unit => f) (fun _ => 1) E)
    (hb : ∀ x, ‖f (edge x)‖ ≤ 1) {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, (1 - (f (edge x)).re)) ≤ π*E := by
  have hc : Continuous (fun x : ℝ => (1 - (f (edge x)).re)) := by
    have he : Continuous edge := by unfold edge; fun_prop
    have hf : Continuous (fun x => f (edge x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        ((R.regular ()).cont _ (edge_re x).ge).comp he.continuousAt
    exact continuous_const.sub (continuous_re.comp hf)
  let A := ∫ x in a..b, (1 - (f (edge x)).re)
  have hs (s : ℝ) (hp : 0 < s) (hs : s ≤ 1) : (1-s)*A ≤ π*E := by
    have RT : Readout (fun _ : Unit => fun z => mix s (f z)) (fun _ => 1) (s*E) := by
      refine ⟨fun _ => (Regular.const ↑(1-s)).add
        ((Regular.const ↑s).mul (R.regular ())),?_,?_⟩
      · intro _
        have ht := ((R.radial ()).const_mul (↑s : ℂ)).const_add (↑(1-s) : ℂ)
        simpa [mix] using ht
      · intro y hy
        have hr := mul_le_mul_of_nonneg_left (R.budget y hy) hp.le
        simp only [Fintype.sum_unique,mix,add_re,ofReal_re,re_ofReal_mul] at hr ⊢
        linarith only [hr]
    let g (_ : Unit) (x : ℝ) := s*(1-s)*(1-(f (edge x)).re)
    have hall (x : ℝ) : ∑ _ : Unit, ‖mix s (f (edge x))‖ ≤ 1 := by
      simp only [Fintype.sum_unique]
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),mix_loss]
      have hu : 0 ≤ 1-‖f (edge x)‖^2 := by nlinarith [hb x,norm_nonneg (f (edge x))]
      have hh := (Complex.re_le_norm (f (edge x))).trans (hb x)
      nlinarith [mul_nonneg (sq_nonneg s) hu,
          mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hs)) (sub_nonneg.mpr hh)]
    have hin : ∀ x ∈ Ioo a b,
        ∑ i, Real.exp (g i x) * ‖mix s (f (edge x))‖ ≤ 1 := by
      intro x _
      rw [Fintype.sum_unique]
      exact mix_bound (hb x) s
    have h := support_continuous RT (fun _ => by norm_num) (by simp) hab
      (show ∀ i, Continuous (g i) from fun _ => continuous_const.mul hc) hall hin
    simp only [Fintype.sum_unique,g,mul_one,intervalIntegral.integral_const_mul] at h
    apply le_of_mul_le_mul_left _ hp
    unfold A
    linarith only [h]
  have ht : Tendsto (fun s : ℝ => (1-s)*A) (𝓝[>] 0) (𝓝 A) := by
    simpa using (show Continuous (fun s : ℝ => (1-s)*A) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hp h1
  exact hs s hp (le_of_lt h1)

theorem quadratic_full (R : Readout (fun _ : Unit => f) (fun _ => 1) E)
    (hb : ∀ x, ‖f (edge x)‖ ≤ 1) :
    Integrable (fun x => 1 - (f (edge x)).re) ∧
    (∫ x, 1 - (f (edge x)).re) ≤ π*E := by
  let g (x : ℝ) := 1 - (f (edge x)).re
  have hc : Continuous g := by
    have he : Continuous edge := by unfold edge; fun_prop
    have hf : Continuous (fun x => f (edge x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        ((R.regular ()).cont _ (edge_re x).ge).comp he.continuousAt
    exact continuous_const.sub (continuous_re.comp hf)
  have he : ∀ᶠ r : ℝ in atTop, (∫ x in -r..r, g x) ≤ π*E := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact quadratic_interval R hb (by linarith : -r < r)
  have hi : Integrable g := by
    refine integrable_of_intervalIntegral_norm_bounded (π*E) (fun _ => hc.integrableOn_Ioc)
      tendsto_neg_atTop_atBot tendsto_id ?_
    have hn (x : ℝ) : ‖g x‖ = g x := Real.norm_of_nonneg
      (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb x)))
    simpa only [hn,id] using he
  exact ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot
    tendsto_id) he⟩

namespace Dynamics

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {D : Dynamics V} {ψ : ℂ → ℝ → V} {u : V} {e w : ℝ → V}

/-- An integrability and cost certificate for the full purified trajectory
at its terminal time, with no choice of readout. -/
theorem trajectory_bound (F : D.Reference e w u) (S : D.Solution ψ u) :
    Integrable (fun x => ‖ψ (edge x) D.T - e D.T‖^2) ∧
    (∫ x, ‖ψ (edge x) D.T - e D.T‖^2) ≤ 2*π*D.cost w := by
  let m (_ : Unit) := ContinuousLinearMap.id ℂ V
  have M : Instrument m := ⟨by intro v v'; simp [m]⟩
  have hu := F.unit D.T ⟨D.T0,le_rfl⟩
  let f (z : ℂ) := ⟪e D.T,D.output ψ z⟫_ℂ
  have R : Readout (fun _ : Unit => f) (fun _ => 1) (D.cost w) := by
    rw [show (fun _ : Unit => (1:ℝ)) = law m (e D.T) by
      funext i
      simp [law,m,hu]]
    exact F.readout S M
  have hb (x : ℝ) : ‖f (edge x)‖ ≤ 1 := by
    rw [show f (edge x) = ⟪e D.T,ψ (edge x) D.T⟫_ℂ by
      unfold f
      rw [output_eq (edge_re x).ge]]
    refine (norm_inner_le_norm _ _).trans ?_
    simp [hu,S.edge_norm]
  obtain ⟨hi,hl⟩ := quadratic_full R hb
  have he (x : ℝ) : ‖ψ (edge x) D.T - e D.T‖^2 = 2*(1-(f (edge x)).re) := by
    unfold f
    rw [output_eq (edge_re x).ge,norm_sub_sq (𝕜 := ℂ),inner_re_symm,
      RCLike.re_to_complex,S.edge_norm,hu]
    ring
  simp_rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  linarith only [hl]

end Dynamics
end QuantumLearning.Band
end

end Papers.quantum_learning_and_measurement
