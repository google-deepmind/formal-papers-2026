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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityTerminal
public import Papers.quantum_learning_and_measurement.StopBridgeSharp
public import Papers.quantum_learning_and_measurement.UnitaryPureCircuit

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
/-- `recoverStep` is given by `(P z.2).map Complex.ofReal * channelDecoder none Wᴴ (1 - W*Wᴴ)
z.1`. -/
def recoverStep (W : Matrix (D × R) (Direction p) ℂ)
    (P : ι → Matrix (Direction s) (Direction p) ℝ)
    (z : Option (D × R) × ι) : Matrix (Direction s) (D × R) ℂ :=
  (P z.2).map Complex.ofReal * channelDecoder none Wᴴ (1 - W*Wᴴ) z.1

theorem recover_complete (hw : Wᴴ * W = 1)
    {P : ι → Matrix (Direction s) (Direction p) ℝ}
    (hc : ∑ i, (P i)ᵀ * P i = 1) :
    ∑ z, (recoverStep W P z)ᴴ * (recoverStep W P z) = 1 := by
  rw [Fintype.sum_prod_type]
  let T := channelDecoder none Wᴴ (1 - W*Wᴴ)
  have h (a) : ∑ i, (recoverStep W P (a,i))ᴴ * recoverStep W P (a,i) =
      (T a)ᴴ * (1 : Mat (Direction p)) * T a := by
    let M (i : ι) := (P i).map Complex.ofReal
    change ∑ i, (M i * T a)ᴴ * (M i * T a) = _
    have hf : ∑ i, (M i)ᴴ * M i = 1 := real_complete hc
    rw [← hf,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [h]
  exact unpad_complete none hw

/-- `injectStep` is given by `(Uᴴ ⊗ₖ (1 : Mat R)) * (W * Q.map Complex.ofReal)`. -/
def injectStep (W : Matrix (D × R) (Direction p) ℂ) (U : Mat D)
    (Q : Matrix (Direction p) (Direction t) ℝ) : Matrix (D × R) (Direction t) ℂ :=
  (Uᴴ ⊗ₖ (1 : Mat R)) * (W * Q.map Complex.ofReal)

theorem inject_isometry (hw : Wᴴ * W = 1) {U : Mat D} (hu : Uᴴ * U = 1)
    {Q : Matrix (Direction p) (Direction t) ℝ} (hq : Qᵀ * Q = 1) :
    (injectStep W U Q)ᴴ * injectStep W U Q = 1 := by
  have hg : (Q.map Complex.ofReal)ᴴ * Q.map Complex.ofReal = 1 := by
    simpa only [Fintype.sum_unique] using
      real_complete (P:=fun _ : Unit => Q) (by rw [Fintype.sum_unique,hq])
  unfold injectStep
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (Uᴴ ⊗ₖ (1 : Mat R)),
    inverse_tensor_isometry hu,Matrix.mul_one,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ W,hw,Matrix.mul_one,hg]

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
