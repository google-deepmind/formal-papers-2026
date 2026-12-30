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

public import Papers.quantum_learning_and_measurement.LearnBridgeBoxMeans

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniformly small oscillation on a mesh after continuous approximation
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh
variable {m : ℕ} {r : Cells n m} {F G H : Times n → ℂ}

theorem compact_time (T : ℝ) (n : ℕ) : IsCompact (closedCube T n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem box_closed (hT : 0 < T) (r : Cells n m) : box T r ⊆ closedCube T n := by
  intro x hx i hi
  exact Set.Ico_subset_Icc_self (box_subset hT r hx i hi)

/-- `corner` is given by `((r i).val:ℝ) * step T m`. -/
def corner (T : ℝ) (r : Cells n m) (i : Fin n) := ((r i).val:ℝ) * step T m

theorem corner_mem (hT : 0 < T) (hm : 0 < m) (r : Cells n m) :
    corner T r ∈ box T r := by
  refine mem_box.mpr fun i => ⟨le_rfl,?_⟩
  exact mul_lt_mul_of_pos_right (lt_add_one _) (step_pos hT hm)

theorem step_limit (T : ℝ) : Tendsto (step T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- `QuietOn` is given by `∀ r : Cells n m, ∀ x ∈ box T r, ‖H x - H (corner T r)‖ ≤ ε`. -/
def QuietOn (T : ℝ) (m : ℕ) (H : Times n → ℂ) (ε : ℝ) :=
  ∀ r : Cells n m, ∀ x ∈ box T r, ‖H x - H (corner T r)‖ ≤ ε

theorem quiet_fine (hT : 0 < T) (hc : Continuous H) (he : 0 < ε) :
    ∀ᶠ m in atTop, QuietOn T m H ε := by
  have hu := (compact_time T n).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [eventually_gt_atTop 0, (step_limit T).eventually (gt_mem_nhds hd)] with m hm h
  intro r x hx
  have ht := corner_mem hT hm r
  rw [← dist_eq_norm]
  exact (hh _ (box_closed hT r hx) _ (box_closed hT r ht)
    ((box_diameter hT hm hx ht).trans_lt h)).le

theorem quiet_box (hT : 0 < T) (hm : 0 < m) (hf : IntegrableOn F (box T r))
    (hh : IntegrableOn H (box T r)) (hq : QuietOn T m H ε) :
    (∫ x in box T r, ‖F x - boxMean T r F‖) ≤
      2 * ∫ x in box T r, ‖F x - H x‖ + ε := by
  let z := H (corner T r)
  have hc : IntegrableOn (fun _ => ε) (box T r) :=
    integrableOn_const (by rw [box_volume]; finiteness)
  refine (oscillation hT hm hf z).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on (Integrable.sub hf (const_box z _ _)).norm
    (Integrable.add (Integrable.sub hf hh).norm hc) (box_measurable _ _) ?_
  intro x hx
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl (hq r x hx))


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
