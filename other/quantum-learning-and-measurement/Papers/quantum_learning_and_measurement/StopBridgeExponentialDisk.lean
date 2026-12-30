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

public import Papers.quantum_learning_and_measurement.StopBridgeRandomDisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

variable {X Y : Type} [MeasurableSpace X] [Fintype Y]
    {μ : Measure X} {A : Y → ℂ} {B : X → Y → ℂ → ℂ} {K α : ℝ}

/-- `phase` is given by `Complex.exp (α*w*Complex.I)`. -/
def phase (α : ℝ) (w : ℂ) := Complex.exp (α*w*Complex.I)

theorem exp_contract (hw : w.re ≤ 0) : ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  have hc : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_le Complex.reCLM.isLinear 0
  have hh := hc.norm_image_sub_le_of_norm_deriv_le
    (f:=Complex.exp) (fun _ _ => Complex.differentiableAt_exp)
    (C:=1) (fun z hz => by rw [Complex.deriv_exp,Complex.norm_exp,exp_le_one_iff];exact hz)
    (x:=0) (by simp) (y:=w) hw
  simpa only [Complex.exp_zero,sub_zero,one_mul] using hh

theorem phase_zero (α : ℝ) : phase α 0 = 1 := by simp [phase]

theorem phase_continuous (α : ℝ) : Continuous (phase α) := by unfold phase;fun_prop

theorem phase_analytic (α : ℝ) (w : ℂ) : AnalyticAt ℂ (phase α) w := by
  unfold phase
  fun_prop

theorem phase_real (α t : ℝ) : phase α t = circle (α*t) := by
  rw [phase,circle_exp,Complex.ofReal_mul]

theorem exponent_left (ha : 0 ≤ α) (hw : 0 ≤ w.im) : ((α:ℂ)*w*Complex.I).re ≤ 0 := by
  rw [Complex.mul_I_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,neg_nonpos]
  exact mul_nonneg ha hw

theorem phase_inside (ha : 0 ≤ α) (hw : 0 ≤ w.im) : phase α w ∈ closedBall (0:ℂ) 1 := by
  rw [mem_closedBall,dist_zero_right,phase,Complex.norm_exp,exp_le_one_iff]
  exact exponent_left ha hw

theorem phase_distance (ha : 0 ≤ α) (hw : 0 ≤ w.im) :
    ‖phase α w - 1‖ ≤ α * ‖w‖ := by
  refine (exp_contract (exponent_left ha hw)).trans_eq ?_
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]

theorem phase_arc (ha : 0 < α) (ha' : α ≤ 1 / 2) (ht : t ∈ Set.Icc (3 : ℝ) 4) :
    2*α ≤ ‖circle (α*t)-1‖ := by
  have h1 := mul_le_mul_of_nonneg_left ht.1 ha.le
  have h2 := mul_le_mul_of_nonneg_left ht.2 ha.le
  have hp : 0 < α*t/2 := by linarith
  have hu : α*t/2 ≤ 1 := by linarith
  have hh : (α*t/2)^3 ≤ α*t/2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hp.le (pow_le_one₀ hp.le hu)
  rw [chord ⟨by linarith,by linarith [pi_gt_three]⟩]
  linarith [sin_gt_sub_cube hp]

end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
