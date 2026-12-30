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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionInteraction
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A confined separation and an arbitrary auxiliary Hilbert space
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

open MeasureTheory
open scoped InnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Fields of `Geometry` for A confined separation and an arbitrary auxiliary Hilbert space: `μ`,
`b`, `x`, `mass_nonneg`, `radius_nonneg`, `measurable`, `support`. -/
structure Geometry (ν : Measure Ω) where
  /-- `Geometry.μ` has type `ℝ`. -/
  μ : ℝ
  /-- `Geometry.b` has type `ℝ`. -/
  b : ℝ
  /-- `Geometry.x` has type `Ω → ℂ`. -/
  x : Ω → ℂ
  /-- `Geometry.mass_nonneg` has type `0 ≤ μ`. -/
  mass_nonneg : 0 ≤ μ
  /-- `Geometry.radius_nonneg` has type `0 ≤ b`. -/
  radius_nonneg : 0 ≤ b
  /-- `Geometry.measurable` has type `Measurable x`. -/
  measurable : Measurable x
  /-- `Geometry.support` has type `∀ᵐ i ∂ν, ‖x i‖ ≤ b`. -/
  support : ∀ᵐ i ∂ν, ‖x i‖ ≤ b

variable (g : Geometry ν)

/-- `Geometry.price` is given by `(energy g.μ (g.x i) E:ℂ)`. -/
def Geometry.price (E : ℂ) (i : Ω) : ℂ := (energy g.μ (g.x i) E:ℂ)

/-- `Geometry.scale` is given by `g.μ * g.b^2 / 2 * ‖Y‖`. -/
def Geometry.scale (Y : ℂ) : ℝ := g.μ * g.b^2 / 2 * ‖Y‖

lemma Geometry.scalar_bound (E : ℂ) :
    ∀ᵐ i ∂ν, ‖g.price E i‖ ≤ g.scale E := by
  filter_upwards [g.support] with i hi
  have h := energy_limit g.mass_nonneg hi E 0
  have hz : energy g.μ (g.x i) 0 = 0 := by simp [energy,quadrupole,projection]
  simpa only [price,Complex.norm_real,Real.norm_eq_abs,scale,hz,sub_zero] using h

lemma Geometry.multiplier_mem (E : ℂ) (v : Lp H 2 ν) :
    MemLp (fun i => g.price E i • v i) 2 ν := by
  have hc : Continuous (fun z : ℂ => (energy g.μ z E:ℂ)) := by
    unfold energy quadrupole projection
    fun_prop
  have hp : Measurable (g.price E) := hc.measurable.comp g.measurable
  refine MemLp.of_le_mul (c := g.scale E) (Lp.memLp v)
    (hp.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)) ?_
  filter_upwards [g.scalar_bound E] with i hi
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

/-- `Geometry.act` is given by `(g.multiplier_mem E v).toLp (fun i => g.price E i • v i)`. -/
def Geometry.act (E : ℂ) (v : Lp H 2 ν) := (g.multiplier_mem E v).toLp (fun i => g.price E i • v i)

lemma Geometry.act_apply (E : ℂ) (v : Lp H 2 ν) :
    ∀ᵐ i ∂ν, g.act E v i = g.price E i • v i :=
  (g.multiplier_mem E v).coeFn_toLp


end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
