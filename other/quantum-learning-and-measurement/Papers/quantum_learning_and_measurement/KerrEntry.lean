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

public import Papers.quantum_learning_and_measurement.KerrExterior

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The first visit to the horizon is a transverse inward crossing
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- Continuation of the radial equation is requested only in the exterior.
The upper endpoint is the time in the sufficient condition. -/
structure Flight (a R e l q : ℝ) (r v s : ℝ → ℝ) : Prop where
  /-- `Flight.start` has type `r 0 = R`. -/
  start : r 0 = R
  /-- `Flight.inward` has type `v 0 < 0`. -/
  inward : v 0 < 0
  /-- `Flight.regular` has type `ContinuousOn v (Icc 0 (limitTime a R))`. -/
  regular : ContinuousOn v (Icc 0 (limitTime a R))
  /-- `Flight.velocity` has type `∀ t ∈ Icc 0 (limitTime a R), HasDerivAt r (v t) t`. -/
  velocity : ∀ t ∈ Icc 0 (limitTime a R), HasDerivAt r (v t) t
  /-- `Flight.sigma` has type `∀ t ∈ Icc 0 (limitTime a R), horizon a ≤ r t → s t ∈ Icc 0 (2*(r
  t)^2)`. -/
  sigma : ∀ t ∈ Icc 0 (limitTime a R), horizon a ≤ r t → s t ∈ Icc 0 (2*(r t)^2)
  /-- `Flight.separated` in the first visit to the horizon is a transverse inward crossing. -/
  separated : ∀ t ∈ Icc 0 (limitTime a R), horizon a ≤ r t →
    s t ^ 2 * v t ^ 2 = radial a e l q (r t)

/-- Side conditions on the metric factor follow directly from the latitude. -/
theorem latitude_factor {r a z : ℝ} (ha : a ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1)
    (hr : horizon a ≤ r) :
    r^2 + a^2*z^2 ∈ Icc 0 (2*r^2) := by
  have hb := (horizon_bounds a).1.trans hr
  have h := mul_le_mul_of_nonneg_left hz (sq_nonneg a)
  constructor
  · positivity
  · nlinarith

variable {a R e l q : ℝ} {r v s : ℝ → ℝ}

theorem first_visit (h : Permit a R e l q) (f : Flight a R e l q r v s) :
    ∃ u ∈ Ioc 0 (limitTime a R), r u = horizon a ∧
      ∀ t ∈ Ico 0 u, horizon a < r t := by
  have hR := h.start
  have ht := time_pos hR a
  have hb := horizon_bounds a
  have hext := hb.2.trans_lt hR
  have hh : horizon a < r 0 := f.start.symm ▸ hext
  have hd : limitTime a (r 0) ≤ limitTime a R := by rw [f.start]
  obtain ⟨x,hx,hxe⟩ := reaches_by h.spin (by rw [f.start]; exact hR.le) ht hb.1 hh
    (by rw [f.start]; exact h.energy) h.carter h.angle f.sigma f.regular f.inward
    f.velocity f.separated hd
  have hc : ContinuousOn r (Icc 0 (limitTime a R)) :=
    continuousOn_of_forall_continuousAt fun y hy => (f.velocity y hy).continuousAt
  have hc' := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := horizon a))
  have hc'' := isCompact_Icc.of_isClosed_subset hc' inter_subset_left
  obtain ⟨u,hu,hmin⟩ := hc''.exists_isLeast ⟨x,hx,hxe.le⟩
  have u₀ : 0 < u := lt_of_le_of_ne hu.1.1 (by
    rintro rfl
    exact not_lt.mpr (show r 0 ≤ horizon a from hu.2) hh)
  have hy : ∀ y ∈ Ico 0 u, horizon a < r y := by
    intro y hy
    by_contra! hp
    exact (not_le.mpr hy.2) (hmin ⟨⟨hy.1,hy.2.le.trans hu.1.2⟩,hp⟩)
  have hu' : r u ≤ horizon a := hu.2
  have sub : Icc 0 u ⊆ Icc 0 (limitTime a R) := Icc_subset_Icc_right hu.1.2
  obtain ⟨y,hyt,hye⟩ := intermediate_value_Icc' u₀.le (hc.mono sub)
    (show horizon a ∈ Icc (r u) (r 0) from ⟨hu',hh.le⟩)
  have heq : y = u := hyt.2.antisymm (hmin ⟨sub hyt,hye.le⟩)
  exact ⟨u,⟨u₀,hu.1.2⟩,heq ▸ hye,hy⟩

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
