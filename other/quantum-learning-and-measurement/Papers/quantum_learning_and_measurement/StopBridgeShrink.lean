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

public import Papers.quantum_learning_and_measurement.StopBridgeScalarMean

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

/-- Fields of `Disk` for the companion construction: `analytic`, `continuous`, `smooth`, `anchor`.
-/
structure Disk (f : ℂ → ℂ) : Prop where
  /-- `Disk.analytic` has type `AnalyticOnNhd ℂ f (ball 0 1)`. -/
  analytic : AnalyticOnNhd ℂ f (ball 0 1)
  /-- `Disk.continuous` has type `ContinuousOn f (closedBall 0 1)`. -/
  continuous : ContinuousOn f (closedBall 0 1)
  /-- `Disk.smooth` has type `DifferentiableAt ℂ f 1`. -/
  smooth : DifferentiableAt ℂ f 1
  /-- `Disk.anchor` has type `f 1 = 1`. -/
  anchor : f 1 = 1

open scoped Classical in
/-- `shrink` is given by `if band s then fun z : ℂ => f (s*z) else fun _ => f 0`. -/
def shrink (f : ℂ → ℂ) (s : ℝ) := if band s then fun z : ℂ => f (s*z) else fun _ => f 0

theorem enter (hs : band s) (hz : z ∈ closedBall (0 : ℂ) 1) :
    (s:ℂ)*z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
  rw [mem_closedBall,dist_zero_right] at hz
  exact (mul_le_of_le_one_right hs.1.le hz).trans_lt hs.2

theorem Disk.shrunk (hf : Disk f) (s : ℝ) : inside (shrink f s) := by
  intro z hz
  rw [shrink]
  split
  next hs => exact (hf.analytic _ (enter hs hz)).comp (analyticAt_const.mul analyticAt_id)
  exact analyticAt_const

theorem Disk.pointwise (hf : Disk f) (hz : z ∈ closedBall (0 : ℂ) 1) :
    Tendsto (fun s => shrink f s z) (𝓝[<] 1) (𝓝 (f z)) := by
  have h : Tendsto (fun s : ℝ => (s:ℂ)*z) (𝓝[<] 1) (𝓝[closedBall (0:ℂ) 1] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [one_mul] using radial_tendsto.mul_const z,?_⟩
    exact band_eventual.mono fun _ hs => ball_subset_closedBall (enter hs hz)
  refine ((hf.continuous _ hz).tendsto.comp h).congr' ?_
  filter_upwards [band_eventual] with s hs
  rw [shrink,ite_eq_left hs];rfl

theorem Disk.loss_continuous (hf : Disk f) : Continuous (loss f) :=
  continuous_entropy.comp (boundary_continuous hf.continuous)

theorem Disk.loss_limit (hf : Disk f) (t : ℝ) :
    Tendsto (fun s => loss (shrink f s) t) (𝓝[<] 1) (𝓝 (loss f t)) :=
  (continuous_entropy.tendsto _).comp (hf.pointwise (sphere_subset_closedBall (circle_sphere t)))

theorem Disk.offset_limit (hf : Disk f) (hr : band r) (hn : f r ≠ 0) :
    Tendsto (fun s => correction (shrink f s) r) (𝓝[<] 1) (𝓝 (correction f r)) := by
  have hh := hf.pointwise (ball_subset_closedBall hr.ball)
  have hc : ContinuousAt offset (f r) := by
    unfold offset
    fun_prop (disch:=exact norm_ne_zero_iff.mpr hn)
  exact ((hc.tendsto.comp hh).const_mul 2).div_const _

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
