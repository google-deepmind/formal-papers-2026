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

public import Papers.quantum_learning_and_measurement.LearnBridgeOrderedMeans

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Stability of microscopic averaging up to repeated-cell events
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh Probe Volterra
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {M : Bath E a} {r : Cells n m} {x : Times n}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {N : Bath F a}
variable {K : Letters q} {J : Letters p}

/-- `lost` is given by `residual (mass T (regionError (branchOrder q p) (M.amplitude (matrixOrder
K J)) (N.amplitude (matrixOrder K J))) m)`. -/
def lost (T : ℝ) (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) (m : ℕ) :=
  residual (mass T (regionError (branchOrder q p) (M.amplitude (matrixOrder K J))
    (N.amplitude (matrixOrder K J))) m)

theorem average_stability (ha : 0 < a) (hT : 0 < T) (hm : 0 < m) (M : Bath E a)
    (N : Bath F a) (K : Letters q) (J : Letters p) :
    gap T (M.averaged hT m) (N.averaged hT m) K J ≤ gap T M N K J +
      lost T (M.averaged hT m) (N.averaged hT m) K J m := by
  let I := matrixOrder K J
  have hM := M.amplitude_integrable ha T I
  have hN := N.amplitude_integrable ha T I
  have hU := (M.averaged hT m).amplitude_integrable ha T I
  have hV := (N.averaged hT m).amplitude_integrable ha T I
  rw [gap_overTime, gap_overTime, region_partition hT hm _ hM hN,
    region_partition hT hm _ hU hV, lost, ← sum_unresolved, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [unresolved]
  split
  · exact le_add_of_nonneg_left (mass_nonneg (region_nonneg _ _ _) _ _ _)
  next hr =>
    rw [mem_repeated, not_not] at hr
    rw [add_zero]
    exact ordered_means hT hm hr (hM.mono_set (box_subset hT _)) (hN.mono_set (box_subset hT _))
      (fun _ hx => M.averaged_amplitude hT hm I hx) (fun _ hx => N.averaged_amplitude hT hm I hx)

omit [CompleteSpace E] [CompleteSpace F] in
theorem lost_bound (ha : 0 ≤ a) (hT : 0 < T) (hm : 0 < m) (hn : 1 ≤ q + p)
    (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :
    lost T M N K J m ≤ ((q+p).choose 2 : ℝ) * (2*a^(q+p)) * T^(q+p) / m :=
  level_tail hn hT (region_nonneg _ _ _) (region_bound _
    (M.amplitude_bound ha _) (N.amplitude_bound ha _)) hm

theorem average_uniform_pair (ha : 0 < a) (hT : 0 < T) (hm : 0 < m) (hn : 1 ≤ q + p)
    (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :
    gap T M (M.averaged hT m) K J ≤ 2 * gap T M N K J +
      gap T N (N.averaged hT m) K J + ((q+p).choose 2 : ℝ) * (2*a^(q+p)) * T^(q+p) / m := by
  have hh := (average_stability ha hT hm M N K J).trans
    (add_le_add_right (lost_bound ha.le hT hm hn _ _ _ _) _)
  have ht := gap_triangle ha T M N (M.averaged hT m) K J
  have ht' := gap_triangle ha T N (N.averaged hT m) (M.averaged hT m) K J
  rw [gap_symm T (N.averaged hT m) (M.averaged hT m)] at ht'
  linarith


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
