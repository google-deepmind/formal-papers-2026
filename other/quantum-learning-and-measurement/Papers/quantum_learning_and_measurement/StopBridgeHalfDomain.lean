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

public import Papers.quantum_learning_and_measurement.StopBridgeHalfIntervals

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

open Complex (I)

/-- `halfDisk` is given by `{w : ℂ | ‖w‖ ≤ 8 ∧ 0 ≤ w.im}`. -/
def halfDisk := {w : ℂ | ‖w‖ ≤ 8 ∧ 0 ≤ w.im}

theorem real_mem (ht : t ∈ Set.Icc (-8 : ℝ) 8) : (t:ℂ) ∈ halfDisk := by
  simp only [halfDisk,Set.mem_ofPred_eq,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_im]
  exact ⟨abs_le.mpr ht,le_rfl⟩

theorem rim_norm (t : ℝ) : ‖rim t‖ = 8 := by
  rw [rim,norm_mul,Complex.norm_ofNat,circle_norm,mul_one]

theorem rim_mem (ht : t ∈ Set.Icc (0 : ℝ) π) : rim t ∈ halfDisk := by
  refine ⟨(rim_norm _).le,?_⟩
  rw [rim,circle_exp,Complex.mul_im,Complex.exp_ofReal_mul_I_im]
  have hh := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  norm_num
  positivity

theorem circle_periodic (t : ℝ) : circle (t+2*π) = circle t := by
  rw [two_mul,circle_add,circle_add,circle_pi,neg_mul_neg,one_mul,mul_one]

theorem full_turn (hz : z ∈ sphere (0 : ℂ) 1) : ∃ t ∈ Set.Icc (-π/2) (3*π/2), circle t = z := by
  rw [mem_sphere,dist_zero_right] at hz
  have hh := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul,← circle_exp] at hh
  have ha := Complex.neg_pi_lt_arg z
  have hb := Complex.arg_le_pi z
  by_cases h : -π/2 ≤ z.arg
  · exact ⟨_,⟨h,by linarith [pi_pos]⟩,hh⟩
  exact ⟨z.arg+2*π,⟨by linarith [pi_pos],by linarith⟩,(circle_periodic _).trans hh⟩

theorem halfMap_boundary (hz : z ∈ sphere (0 : ℂ) 1) : halfMap z ∈ halfDisk := by
  obtain ⟨u,⟨ha,hb⟩,rfl⟩ := full_turn hz
  rcases le_total u (π/2) with hu | hu
  · have h : u ∈ diameter '' Set.Icc (-8) 8 := by rw [diameter_image];exact ⟨ha,hu⟩
    obtain ⟨t,ht,rfl⟩ := h
    rw [diameter_map ht]
    exact real_mem ht
  have h : u ∈ arc '' Set.Icc 0 π := by rw [arc_image];exact ⟨hu,hb⟩
  obtain ⟨t,ht,rfl⟩ := h
  rw [arc_map ht]
  exact rim_mem ht

theorem disk_max (hf : DiffContOnCl ℂ f (ball 0 1))
    (hh : ∀ v ∈ sphere (0 : ℂ) 1, ‖f v‖ ≤ a) (hz : z ∈ closedBall (0 : ℂ) 1) : ‖f z‖ ≤ a := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf
  · rw [frontier_ball _ one_ne_zero];exact hh
  rw [closure_ball _ one_ne_zero];exact hz

theorem halfMap_diff : DiffContOnCl ℂ halfMap (ball 0 1) := by
  refine ⟨halfMap_analytic.differentiableOn,?_⟩
  rw [closure_ball _ one_ne_zero]
  exact fun _ hz => (halfMap_continuous hz).continuousWithinAt

/-- `upperTest` is given by `Complex.exp (w * I)`. -/
def upperTest (w : ℂ) := Complex.exp (w * I)

theorem upper_equiv (w : ℂ) : ‖upperTest w‖ ≤ 1 ↔ 0 ≤ w.im := by
  rw [upperTest,Complex.norm_exp,Complex.mul_I_re,exp_le_one_iff,neg_nonpos]

theorem upper_max (hf : DiffContOnCl ℂ f (ball 0 1))
    (hb : ∀ v ∈ sphere (0 : ℂ) 1, 0 ≤ (f v).im)
    (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ (f z).im := by
  have hg : Differentiable ℂ upperTest := by unfold upperTest;fun_prop
  have hh : DiffContOnCl ℂ (fun v => upperTest (f v)) (ball 0 1) :=
    ⟨hg.comp_differentiableOn hf.differentiableOn,
      hg.continuous.comp_continuousOn hf.continuousOn⟩
  apply (upper_equiv (f z)).mp
  exact disk_max (f:=fun v => upperTest (f v)) (z:=z) hh (fun v hv => (upper_equiv (f v)).mpr (hb v
      hv)) hz

theorem halfMap_mem (hz : z ∈ closedBall (0 : ℂ) 1) : halfMap z ∈ halfDisk :=
  ⟨disk_max halfMap_diff (fun _ hv => (halfMap_boundary hv).1) hz,
    upper_max halfMap_diff (fun _ hv => (halfMap_boundary hv).2) hz⟩

theorem composed (hf : AnalyticOnNhd ℂ f halfDisk) (h0 : f 0 = 1) :
    Disk (f ∘ halfMap) := by
  have hm : Set.MapsTo halfMap (closedBall 0 1) halfDisk := fun _ hz => halfMap_mem hz
  refine ⟨fun z hz => (hf _ (hm (ball_subset_closedBall hz))).comp (halfMap_analytic z hz),
    hf.continuousOn.comp (fun _ hz => (halfMap_continuous hz).continuousWithinAt) hm,
    (hf _ (hm one_in)).differentiableAt.comp _ (halfMap_smooth ?_),?_⟩
  · rw [radical_re];norm_num
  rw [Function.comp_apply,halfMap_anchor,h0]

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
