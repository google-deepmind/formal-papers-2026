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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityRestore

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
variable {H : Type} [Fintype H] {r t s : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {X : H → Params r → Direction t → ℂ}
omit [Fintype ι] in
theorem linked_success (U X : Mat D)
    (Q : Matrix (Direction p) (Direction t) ℝ)
    (P : ι → Matrix (Direction s) (Direction p) ℝ) (i : ι) :
    recoverStep W P (none,i) * (channelTail X * injectStep W U Q) =
      (P i).map Complex.ofReal * (gate W U X * Q.map Complex.ofReal) := by
  simp only [recoverStep,injectStep,channelDecoder,channelTail,gate,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X ⊗ₖ (1 : Mat R)),← Matrix.mul_kronecker_mul,Matrix.one_mul]

/-- `recoverProgram` is given by `one (link (injectStep W U Q) (recoverStep W P z))`. -/
def recoverProgram (W : Matrix (D × R) (Direction p) ℂ) (U : Mat D)
    (Q : Matrix (Direction p) (Direction t) ℝ)
    (P : ι → Matrix (Direction s) (Direction p) ℝ)
    (z : Option (D × R) × ι) : Operation (Entry D (Direction t)) (Direction s) :=
  one (link (injectStep W U Q) (recoverStep W P z))

theorem recover_normal (hw : Wᴴ * W = 1) {U : Mat D} (hu : Uᴴ * U = 1)
    {Q : Matrix (Direction p) (Direction t) ℝ}
    {P : ι → Matrix (Direction s) (Direction p) ℝ}
    (hq : Qᵀ * Q = 1) (hc : ∑ i, (P i)ᵀ * P i = 1) :
    Normalized (recoverProgram W U Q P) :=
  link_normal (inject_isometry hw hu hq) (recover_complete hw hc)

omit [Fintype ι] in
theorem recover_transfer (U X : Mat D)
    (Q : Matrix (Direction p) (Direction t) ℝ)
    (P : ι → Matrix (Direction s) (Direction p) ℝ)
    (i : ι) (x : Direction t → ℂ) :
    (recoverProgram W U Q P (none,i)).push (source X (state (WithLp.toLp 2 x))) =
      state (WithLp.toLp 2 ((P i).map Complex.ofReal *ᵥ
        (gate W U X *ᵥ (Q.map Complex.ofReal *ᵥ x)))) := by
  rw [recoverProgram,linked_state,linked_success]
  simp only [Matrix.mulVec_mulVec]

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
