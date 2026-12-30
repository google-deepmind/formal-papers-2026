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

public import Papers.quantum_learning_and_measurement.KerrProperBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Any inward exterior arc has the same proper-time parametrization
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology

variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

/-- Fields of `Arc` for any inward exterior arc has the same proper-time parametrization:
`nonempty`, `start`, `inward`, `regular`, `velocity`, `outside`, `separated`. -/
structure Arc (a R e l q : ℝ) (z r v : ℝ → ℝ) (T : ℝ) : Prop where
  /-- `Arc.nonempty` has type `0 < T`. -/
  nonempty : 0 < T
  /-- `Arc.start` has type `r 0 = R`. -/
  start : r 0 = R
  /-- `Arc.inward` has type `v 0 < 0`. -/
  inward : v 0 < 0
  /-- `Arc.regular` has type `ContinuousOn v (Icc 0 T)`. -/
  regular : ContinuousOn v (Icc 0 T)
  /-- `Arc.velocity` has type `∀ y ∈ Icc 0 T, HasDerivAt r (v y) y`. -/
  velocity : ∀ y ∈ Icc 0 T, HasDerivAt r (v y) y
  /-- `Arc.outside` has type `∀ y ∈ Icc 0 T, horizon a ≤ r y`. -/
  outside : ∀ y ∈ Icc 0 T, horizon a ≤ r y
  /-- `Arc.separated` in any inward exterior arc has the same proper-time parametrization. -/
  separated : ∀ y ∈ Icc 0 T,
    weight a R z (R - r y) ^ 2 * (v y)^2 = radial a e l q (r y)

variable {r v : ℝ → ℝ} {T : ℝ}

theorem arc_orientation (p : Permit a R e l q) (f : Arc a R e l q z r v T)
    (ht : t ∈ Icc 0 T) : R - r t ∈ Icc 0 (length a R) ∧ v t < 0 := by
  have nz : ∀ y ∈ Icc 0 T, r y ≤ r 0 → v y ≠ 0 := by
    intro y hy b g
    rw [f.start] at b
    have h := no_zero p ⟨f.outside y hy,b⟩
    rw [← f.separated y hy,g] at h
    norm_num at h
  have ub := upper_bound f.nonempty f.velocity f.inward nz
  refine ⟨⟨sub_nonneg.mpr (by simpa [f.start] using ub t ht),
    sub_le_sub_left (f.outside t ht) R⟩,?_⟩
  by_contra! h
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc ht.1 (f.regular.mono sub)
    (show (0:ℝ) ∈ Icc (v 0) (v t) from ⟨f.inward.le,h⟩)
  exact nz u (sub hu) (ub u (sub hu)) e

theorem arc_velocity (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (f : Arc a R e l q z r v T) (ht : t ∈ Icc 0 T) :
    v t = -(lapse a R e l q z (R-r t))⁻¹ := by
  obtain ⟨hx,hn⟩ := arc_orientation p f ht
  have hy := d.cv.ordConnected.out d.zero d.last hx
  have e₀ := speed_identity d z hy
  unfold pot at e₀
  rw [sub_sub_cancel] at e₀
  have e₁ := mul_left_cancel₀ (pow_ne_zero 2 (weight_pos d z hy).ne')
    ((f.separated t ht).trans e₀.symm)
  have hv := inv_pos.mpr ((lapse_ok d c).pos _ hy)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e₁).resolve_right (by linarith)

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
