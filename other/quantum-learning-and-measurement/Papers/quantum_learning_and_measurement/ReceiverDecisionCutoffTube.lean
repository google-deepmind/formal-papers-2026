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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffVerify

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent Euclidean uncertainty disks before applying the Simpson weights
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- Abbreviation for `Times fine`. -/
abbrev Grid := Times fine
/-- `size` is given by `unitAction * (fine.get i).w`. -/
def size (i : Grid) := unitAction * (fine.get i).w
/-- `sky` is given by `space m fine unitAction`. -/
def sky (m : Mask) := space m fine unitAction
/-- `tape` is given by `field m fine unitAction z`. -/
def tape (m : Mask) (z : Four ℂ) := field m fine unitAction z
/-- `tube` is given by `⋂ i : Grid, (PiLp.projₗ 1 (𝕜:=ℝ) (fun _ : Grid => ℂ) i) ⁻¹'
Metric.closedBall (finput i) (size i * (δ*mean))`. -/
def tube (δ : ℝ) : Set (Tape Grid) :=
  ⋂ i : Grid, (PiLp.projₗ 1 (𝕜:=ℝ) (fun _ : Grid => ℂ) i) ⁻¹'
    Metric.closedBall (finput i) (size i * (δ*mean))

theorem tube_mem (x : Tape Grid) (δ : ℝ) :
    x ∈ tube δ ↔ ∀ i, ‖x i-finput i‖ ≤ size i*(δ*mean) := by
  rw [tube,Set.mem_iInter]
  simp only [mem_preimage,Metric.mem_closedBall,dist_eq_norm]
  rfl

theorem disk_convex (δ : ℝ) : Convex ℝ (tube δ) :=
  convex_iInter fun _ => (convex_closedBall _ _).linear_preimage _

theorem durations : total fine = 1200 ∧ fine.all (fun a => 0 < a.w) = true := by
  decide +kernel

theorem weight (i : Grid) : unitAction ≤ size i := by
  have ha : 0 < (fine.get i).w :=
    of_decide_eq_true (List.all_eq_true.mp durations.2 _ (List.get_mem _ _))
  have hb : (1:ℝ) ≤ (fine.get i).w := by exact_mod_cast ha
  exact le_mul_of_one_le_right unit_pos.le hb

theorem disk_nonempty {δ : ℝ} (hd : 0 ≤ δ) : (tube δ).Nonempty := by
  refine ⟨finput,(tube_mem _ _).mpr (fun i => ?_)⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg (unit_pos.le.trans (weight _)) (mul_nonneg hd mean_pos.le)

theorem error (i : Grid) (m : Mask) (z : Four ℂ) :
    ‖finput i-tape m z i‖ = size i * ‖residual m (fine.get i) z‖ := by
  change ‖size i • coord (fine.get i).e - size i • eval (basis m (fine.get i)) z‖ = _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (unit_pos.le.trans (weight _))]
  rfl

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
