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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionOperator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From physical confinement and a common control to the cost of one pulse
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

open MeasureTheory
open scoped InnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A : Type*}
variable (g : Geometry ν)

/-- `Geometry.generator` is given by `C + ((hbar⁻¹:ℝ):ℂ) • g.observable (H:=H) E`. -/
def Geometry.generator (hbar : ℝ) (C : Lp H 2 ν →ₗ[ℂ] Lp H 2 ν) (E : ℂ) :=
  C + ((hbar⁻¹:ℝ):ℂ) • g.observable (H:=H) E

theorem Geometry.generator_symmetric (hbar : ℝ) {C : Lp H 2 ν →ₗ[ℂ] Lp H 2 ν}
    (hc : C.IsSymmetric) (E : ℂ) :
    (g.generator hbar C E).IsSymmetric := by
  intro u v
  simp only [Geometry.generator,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,hc u v,g.symmetric E u v]

theorem Geometry.generator_rate {hbar : ℝ} (hp : 0 < hbar)
    (C : Lp H 2 ν →ₗ[ℂ] Lp H 2 ν) (E F : ℂ) (v : Lp H 2 ν) (hv : ‖v‖ = 1) :
    ‖g.generator hbar C E v - g.generator hbar C F v‖ ≤ g.μ*g.b^2/(2*hbar)*‖E-F‖ := by
  rw [Geometry.generator,Geometry.generator,LinearMap.add_apply,LinearMap.add_apply,
    add_sub_add_left_eq_sub]
  exact g.frequency_bound E F hp v hv

/-- `Geometry.pulse` in from physical confinement and a common control to the cost of one pulse.
-/
def Geometry.pulse (E : A → ℂ) {T hbar : ℝ} (ht : 0 ≤ T) (hp : 0 < hbar)
    (C : ℝ → Lp H 2 ν →ₗ[ℂ] Lp H 2 ν) (hc : ∀ t ∈ Icc 0 T, (C t).IsSymmetric)
    (ψ : A → ℝ → Lp H 2 ν)
    (hψ : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (ψ x)
      (velocity (g.generator hbar (C t) (E x)) (ψ x t)) t) : Segment A (Lp H 2 ν) where
  time := T
  duration := ht
  energy x t := g.generator hbar (C t) (E x)
  symmetry x t h := g.generator_symmetric hbar (hc t h) (E x)
  state := ψ
  solution := hψ
  rate x y _ := g.μ*g.b^2/(2*hbar)*‖E x-E y‖
  smooth _ _ := continuous_const
  bound x y t _ := g.generator_rate hp (C t) (E x) (E y)

theorem Geometry.pulse_cost (E : A → ℂ) {T hbar : ℝ} (ht : 0 ≤ T) (hp : 0 < hbar)
    (C : ℝ → Lp H 2 ν →ₗ[ℂ] Lp H 2 ν) (hc : ∀ t ∈ Icc 0 T, (C t).IsSymmetric)
    (ψ : A → ℝ → Lp H 2 ν)
    (hψ : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (ψ x)
      (velocity (g.generator hbar (C t) (E x)) (ψ x t)) t) (x y : A) :
    cost (g.pulse E ht hp C hc ψ hψ) x y = g.μ*g.b^2/(2*hbar)*T*‖E x-E y‖ := by
  simp only [cost,Geometry.pulse,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
