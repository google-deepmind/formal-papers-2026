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

public import Papers.quantum_learning_and_measurement.LearnBridgeRelativeCompact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relative compactness of the actual complex moment family in L¹
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {M : X → Device.{u} a} {d : X → X → ℝ}
  {K : Letters q} {J : Letters p}

/-- Abbreviation for `volume.restrict (simplex T q ×ˢ simplex T p)`. -/
abbrev Domain (T : ℝ) (q p : ℕ) :=
  volume.restrict (simplex T q ×ˢ simplex T p)

/-- `momentPoint` is given by `Integrable.toL1 _ (Weight.moment_integrable ha U.bath K J T)`. -/
def momentPoint (ha : 0 < a) (T : ℝ) (K : Letters q) (J : Letters p) (U : Device a) :
    Lp ℂ 1 (Domain T q p) :=
  Integrable.toL1 _ (Weight.moment_integrable ha U.bath K J T)

/-- `CompactMoments` is given by `∀ q p, ∀ K : Letters q, ∀ J : Letters p, IsCompact (closure
(Set.range (fun x => momentPoint ha T K J (M x))))`. -/
def CompactMoments (ha : 0 < a) (T : ℝ) (M : X → Device a) :=
  ∀ q p, ∀ K : Letters q, ∀ J : Letters p,
    IsCompact (closure (Set.range (fun x => momentPoint ha T K J (M x))))

/-- `discrepancy` is given by `gap T (M x).bath (M y).bath K J`. -/
def discrepancy (T : ℝ) (M : X → Device a) (K : Letters q) (J : Letters p) (x y : X) :=
  gap T (M x).bath (M y).bath K J

theorem discrepancy_dist (ha : 0 < a) (T : ℝ) (M : X → Device a) (K : Letters q) (J : Letters p)
    (x y : X) :
    discrepancy T M K J x y = dist (momentPoint ha T K J (M x)) (momentPoint ha T K J (M y)) := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  have hx : Integrable ((M x).bath.moment K J) (Domain T q p) :=
    Weight.moment_integrable ha _ _ _ _
  have hy : Integrable ((M y).bath.moment K J) (Domain T q p) :=
    Weight.moment_integrable ha _ _ _ _
  filter_upwards [hx.coeFn_toL1, hy.coeFn_toL1] with t ht ht'
  change ‖_ - _‖ = dist (Integrable.toL1 _ hx t) (Integrable.toL1 _ hy t)
  rw [ht, ht', dist_eq_norm]

theorem compact_iff_covered (ha : 0 < a) (T : ℝ) (M : X → Device a) :
    CompactMoments ha T M ↔
      ∀ q p, ∀ K : Letters q, ∀ J : Letters p, Covered (discrepancy T M K J) := by
  unfold CompactMoments
  simp_rw [← covered_iff_compact]
  have he (q p) (K : Letters q) (J : Letters p) :
      discrepancy T M K J = fun x y =>
        dist (momentPoint ha T K J (M x)) (momentPoint ha T K J (M y)) :=
    funext fun x => funext fun y => discrepancy_dist ha _ _ _ _ x y
  simp_rw [he]

theorem CompactMoments.partitioned (ha : 0 < a) (h : CompactMoments ha T M)
    (K : Letters q) (J : Letters p) : Partitioned (discrepancy T M K J) := by
  apply (((compact_iff_covered ha T M).mp h) q p K J).partitioned
  · intro x y
    rw [discrepancy_dist ha, discrepancy_dist ha, dist_comm]
  intro x y z
  rw [discrepancy_dist ha, discrepancy_dist ha, discrepancy_dist ha]
  exact dist_triangle _ _ _


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
