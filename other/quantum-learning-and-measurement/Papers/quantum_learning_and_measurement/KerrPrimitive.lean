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

public import Papers.quantum_learning_and_measurement.KerrInvert
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quadratures in a regular chart
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- `primitive` is given by `∫ t in (0:ℝ)..x, f t`. -/
def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t
/-- `solve` is given by `Function.invFunOn (primitive f) s`. -/
def solve (s : Set ℝ) (f : ℝ → ℝ) := Function.invFunOn (primitive f) s
/-- Fields of `Domain` for quadratures in a regular chart: `op`, `cv`, `zero`. -/
structure Domain (s : Set ℝ) : Prop where
  /-- `Domain.op` has type `IsOpen s`. -/
  op : IsOpen s
  /-- `Domain.cv` has type `Convex ℝ s`. -/
  cv : Convex ℝ s
  /-- `Domain.zero` has type `0 ∈ s`. -/
  zero : 0 ∈ s
/-- Fields of `Regular` for quadratures in a regular chart: `cont`, `pos`. -/
structure Regular (s : Set ℝ) (f : ℝ → ℝ) : Prop extends Domain s where
  /-- `Regular.cont` has type `ContinuousOn f s`. -/
  cont : ContinuousOn f s
  /-- `Regular.pos` has type `∀ x ∈ s, 0 < f x`. -/
  pos : ∀ x ∈ s, 0 < f x

variable {s : Set ℝ} {f : ℝ → ℝ} {x : ℝ}

theorem prim_zero (f : ℝ → ℝ) : primitive f 0 = 0 := by simp [primitive]

theorem primitive_rate (d : Domain s) (c : ContinuousOn f s) (hx : x ∈ s) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (c.mono (d.cv.ordConnected.uIcc_subset d.zero hx)).intervalIntegrable
    (c.stronglyMeasurableAtFilter d.op x hx) (c.continuousAt (d.op.mem_nhds hx))

theorem primitive_cont (d : Domain s) (c : ContinuousOn f s) :
    ContinuousOn (primitive f) s :=
  continuousOn_of_forall_continuousAt fun _ hx => (primitive_rate d c hx).continuousAt

theorem primitive_strict (h : Regular s f) : StrictMonoOn (primitive f) s := by
  apply strictMonoOn_of_deriv_pos h.cv (primitive_cont h.toDomain h.cont)
  intro t ht
  have h' := interior_subset ht
  rw [(primitive_rate h.toDomain h.cont h').deriv]
  exact h.pos t h'

theorem solve_at (h : Regular s f) (hx : x ∈ s) :
    solve s f (primitive f x) = x := invert_value (primitive_strict h) hx

theorem solve_zero (h : Regular s f) : solve s f 0 = 0 := by
  simpa only [prim_zero] using solve_at h h.zero

theorem solve_rate (h : Regular s f) (hx : x ∈ s) :
    HasDerivAt (solve s f) (f x)⁻¹ (primitive f x) :=
  invert_rate (primitive_cont h.toDomain h.cont) (primitive_strict h)
    (h.op.mem_nhds hx) (primitive_rate h.toDomain h.cont hx) (h.pos x hx).ne'

theorem solve_range (h : Regular s f) {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≤ y) (ht : t ∈ Icc (primitive f x) (primitive f y)) :
    solve s f t ∈ Icc x y ∧ solve s f t ∈ s ∧ primitive f (solve s f t) = t := by
  have sub := h.cv.ordConnected.out hx hy
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc hxy ((primitive_cont h.toDomain h.cont).mono sub) ht
  rw [← e,solve_at h (sub ha)]
  exact ⟨ha,sub ha,rfl⟩

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
