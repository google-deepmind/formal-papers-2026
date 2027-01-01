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

public import Papers.quantum_learning_and_measurement.ReceiverSkyTwin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrated error for distinguishing a quarter-orbit change
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory

lemma twin_cont (p q : Uniform.Run) (a : Circle) :
    Continuous (twinExcess p q a) := by
  have h (s : Uniform.Run) := ((s.along_cont a).pow 2).inv₀
    (fun θ => pow_ne_zero _ (s.along_pos a θ).ne')
  exact ((h p).sub (h q)).max continuous_const

lemma twin_integral {p q : Uniform.Run} (ht : q.T = p.T) (hf : ∀ t, q.E t = -p.E t) :
    |(∫ θ in -π..π, twinExcess p q p.axis θ) - 8*p.magnitude| ≤ 28*p.ξ^2*(2*π) := by
  have hc : Continuous (fun θ => 2*p.linearExcess θ) := by
    unfold Uniform.Run.linearExcess
    fun_prop
  have hl : -π ≤ π := by linarith [Real.pi_pos]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -π) (b := π) (f := fun θ => twinExcess p q p.axis θ - 2*p.linearExcess θ)
    (C := 28*p.ξ^2) (fun θ _ => by rw [Real.norm_eq_abs]; exact twin_error ht hf θ)
  rw [intervalIntegral.integral_sub ((twin_cont p q p.axis).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const_mul,p.linear_integral,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)] at he
  rw [show 2*(4*p.magnitude) = 8*p.magnitude by ring,
    show π - -π = 2*π by ring] at he
  exact he
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
