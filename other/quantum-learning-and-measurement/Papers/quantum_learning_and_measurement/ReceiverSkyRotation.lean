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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFisher
public import Papers.quantum_learning_and_measurement.DustUniformHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quarter turns of the incoming field preserve the total contact probability
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver.Grain.Uniform

variable {r : ℝ} {p q : Uniform.Run}

theorem turn_solution (ht : q.T = p.T) (hf : ∀ t, q.E t = -p.E t) (z : ℂ) :
    Trajectory vacuum q.E q.T (Complex.I • p.track z) (Complex.I • p.speed z) := by
  have h := (p.motion z).1
  rw [ht]
  refine ⟨fun t s => (h.position t s).const_smul Complex.I,fun t s => ?_⟩
  have he : Complex.I • (vacuum t (p.track z t) (p.speed z t) + pull (p.E t) (p.track z t)) =
      vacuum t ((Complex.I • p.track z) t) ((Complex.I • p.speed z) t) +
        pull (q.E t) ((Complex.I • p.track z) t) := by
    simp only [vacuum,pull,Pi.smul_apply,smul_eq_mul,zero_add,hf,map_mul,Complex.conj_I]
    ring
  rw [← he]
  exact (h.acceleration t s).const_smul Complex.I

theorem turn_endpoint (ht : q.T = p.T) (hf : ∀ t, q.E t = -p.E t) (z : ℂ) :
    q.endpoint (Complex.I*z) = Complex.I*p.endpoint z := by
  have a := q.agrees (z:=Complex.I*z) (turn_solution ht hf z)
    (by rw [Pi.smul_apply,(p.motion z).2.1,smul_eq_mul])
    (by rw [Pi.smul_apply,(p.motion z).2.2,smul_zero])
  change q.track (Complex.I*z) q.T = Complex.I*p.track z p.T
  rw [← a q.last_time,Pi.smul_apply,smul_eq_mul,ht]

theorem turn_determinant (ht : q.T = p.T) (hf : ∀ t, q.E t = -p.E t) :
    q.detJ = p.detJ := by
  have ha := turn_endpoint ht hf 1
  rw [mul_one] at ha
  have hb := turn_endpoint ht hf (-Complex.I)
  rw [mul_neg,Complex.I_mul_I,neg_neg,← p.transport_apply,map_neg,Uniform.Run.transport_apply] at hb
  rw [q.plane_formula,p.plane_formula,ha,hb]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im]
  ring

theorem turn_counts (ht : q.T = p.T) (hf : ∀ t, q.E t = -p.E t) (hr : 0 < r) :
    Grain.fraction r (q.meets r) = Grain.fraction r (p.meets r) := by
  rw [(q.net_fraction hr).2,(p.net_fraction hr).2,turn_determinant ht hf]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
