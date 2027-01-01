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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionPauli

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Schrödinger solution for an arbitrary incoming phase and one exposure
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


theorem rotated_expansion (r : ℝ) : rotated r =
    Real.cos r • ket 1 0 + Real.sin r • ket 0 1 := by
  apply qubit_ext <;>
    simp only [rotated,ket_zero,ket_one,PiLp.add_apply,PiLp.smul_apply,Complex.real_smul,
      mul_zero,mul_one,add_zero,zero_add]

theorem pulse_derivative (a r t : ℝ) :
    HasDerivAt (fun s => rotated (a+r*s)) (velocity (generator r) (rotated (a+r*t))) t := by
  have h : HasDerivAt (fun s : ℝ => a+r*s) r t := by
    simpa using (((hasDerivAt_id' t).const_mul r).const_add a)
  have hd := (h.cos.smul_const (ket 1 0)).add (h.sin.smul_const (ket 0 1))
  have hv : velocity (generator r) (rotated (a+r*t)) =
      (-Real.sin (a+r*t)*r) • ket 1 0 + (Real.cos (a+r*t)*r) • ket 0 1 := by
    apply qubit_ext <;>
      simp only [velocity,gen_apply,rotated,ket_zero,ket_one,PiLp.smul_apply,
        PiLp.add_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg] <;>
      ring_nf <;> simp
  rw [hv]
  simp only [rotated_expansion]
  exact hd

variable {E : Type*}

/-- `pulse` in schrödinger solution for an arbitrary incoming phase and one exposure. -/
def pulse (a r : E → ℝ) : Segment E Qubit where
  time := 1
  duration := zero_le_one
  energy x _ := generator (r x)
  symmetry x _ _ := gen_symm _
  state x t := rotated (a x+r x*t)
  solution x t _ := pulse_derivative _ _ _
  rate x y _ := |r x - r y|
  smooth _ _ := continuous_const
  bound x y _ _ v hv := (by rw [gen_diff,hv,mul_one])

theorem add_pulse {a : E → ℝ} {c : E → E → ℝ}
    (h : Run E Qubit (fun x => rotated (a x)) c) (r : E → ℝ) :
    Run E Qubit (fun x => rotated (a x + r x)) (fun x y => c x y + |r x-r y|) := by
  have h0 : Run E Qubit (fun x => (pulse a r).state x 0) c := by simpa [pulse] using h
  simpa [pulse,cost,intervalIntegral.integral_const] using Run.expose (pulse a r) h0

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
