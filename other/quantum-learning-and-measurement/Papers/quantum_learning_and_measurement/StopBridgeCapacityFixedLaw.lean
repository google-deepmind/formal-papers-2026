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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityCycle

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {H : Type} [Fintype H] {m r h : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {M : Matrix (Fin h) (Direction p) ℝ}
omit [DecidableEq A] [Fintype Ω] in
theorem read_states (T : Matrix Ω A ℂ) (V : H → A → ℂ) (w : Ω) :
    rp (pureEffect T w) (∑ j, state (WithLp.toLp 2 (V j))) =
      ∑ j, ‖(T *ᵥ V j) w‖^2 := by
  rw [rp,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  exact sum_congr rfl fun j _ => pureEffect_eval T (V j) w

theorem fixed_law (hu : ∀ θ, (f θ)ᴴ * f θ = 1) (hw : Wᴴ * W = 1)
    (hm : Mᵀ * M = 1) (m : ℕ) :
    FixedRegister f m p (fun a θ => repeatedLaw (controlledGate W f) M m θ a) := by
  refine ⟨vacuum p,recycling (f 0) W,pureEffect (M.map Complex.ofReal),
    vacuum_psd p,vacuum_trace p,recycling_normal (hu 0) hw,
    ⟨pureEffect_positive _,by rw [pureEffect_sum,real_isometry hm]⟩,?_⟩
  intro a θ
  obtain ⟨H,hH,V,hs,hv⟩ := cycle hu hw m θ
  rw [hv,read_states]
  exact (hs (M.map Complex.ofReal) a).symm

theorem sensor_law {A : Option (Fin r) → Mat D} (hu : Sensor f A)
    (hw : Wᴴ * W = 1) (hm : Mᵀ * M = 1) (m : ℕ) :
    ∃ J : Fin h → Mat (Slots m D), JointTester J ∧
      FixedRegister f m p (fun a θ => outputLaw J f θ a) ∧
      outputLaw J f = repeatedLaw (controlledGate W f) M m := by
  obtain ⟨J,hj,hl⟩ := repeated_joint hu hw hm m
  refine ⟨J,hj,?_,hl⟩
  rw [hl]
  exact fixed_law hu.unitary hw hm m

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
