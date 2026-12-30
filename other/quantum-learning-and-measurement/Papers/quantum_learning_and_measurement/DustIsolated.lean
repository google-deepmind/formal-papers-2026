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

public import Papers.quantum_learning_and_measurement.DustHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Only finitely many coincidences on a closed receiving interval
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

variable {B : ℝ → ℂ → ℂ → ℂ} {E F x v y u : ℝ → ℂ} {T t : ℝ}

/-- `coincidences` is given by `{s | s ∈ Icc 0 T ∧ x s = y s}`. -/
def coincidences (x y : ℝ → ℂ) (T : ℝ) := {s | s ∈ Icc 0 T ∧ x s = y s}

theorem finite_matches (h : Trajectory B E T x v) (g : Trajectory B F T y u)
    (hx : ∀ s ∈ Icc 0 T, x s ≠ 0) (he : ∀ s ∈ Icc 0 T, E s ≠ F s) :
    (coincidences x y T).Finite := by
  have hc : IsClosed (coincidences x y T) := isClosed_Icc.isClosed_eq
    (fun s hs => (h.position s hs).continuousAt.continuousWithinAt)
    (fun s hs => (g.position s hs).continuousAt.continuousWithinAt)
  have hk : IsCompact (coincidences x y T) :=
    isCompact_Icc.of_isClosed_subset hc (fun _ h0 => h0.1)
  apply hk.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro s hs
  obtain ⟨δ,hδ,hc'⟩ := isolated_match h g hs.1 (hx s hs.1) (he s hs.1)
  refine ⟨Metric.ball s δ,Metric.isOpen_ball,Subset.antisymm ?_ ?_⟩
  · intro r hr
    rw [mem_singleton_iff]
    by_contra hn
    exact hc' r hr.2.1 (by rw [← Real.dist_eq]; exact hr.1) hn (sub_eq_zero.mpr hr.2.2)
  · exact singleton_subset_iff.mpr ⟨Metric.mem_ball_self hδ,hs⟩

theorem differs_in_every_interval (h : Trajectory B E T x v) (g : Trajectory B F T y u)
    (hx : ∀ s ∈ Icc 0 T, x s ≠ 0) (he : ∀ s ∈ Icc 0 T, E s ≠ F s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) :
    ∃ t ∈ Ioo a b, x t ≠ y t := by
  by_contra! hc
  apply (Ioo_infinite hab).not_finite
  exact (finite_matches h g hx he).subset fun t ht =>
    ⟨⟨ha.trans ht.1.le,ht.2.le.trans hb⟩,hc t ht⟩

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
