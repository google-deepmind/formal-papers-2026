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

public import Papers.quantum_learning_and_measurement.StopBridgeKetBra

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

theorem unit_input {X P : Mat D} (hp : P.PosSemidef) (ht : P.trace = 1)
    (hi : P * P = P) (hx : Xᴴ * X = P) :
    traceNorm (X ⊗ₖ P) = 1 := by
  have hh : CFC.abs (X ⊗ₖ P) = P ⊗ₖ P := by
    apply CFC.sqrt_unique
    · rw [Matrix.star_eq_conjTranspose,conjTranspose_kronecker,← mul_kronecker_mul,
        ← mul_kronecker_mul,hp.isHermitian.eq,hx,hi]
    exact (hp.kronecker hp).nonneg
  rw [traceNorm,hh,trace_kronecker,ht,mul_one,Complex.one_re]

/-- A non-Hermitian input of trace norm one and a contractive output
observable give a lower bound on the stabilized induced norm. -/
theorem diamond_test (C B : Mat (D × D)) {X P M : Mat D}
    (hp : P.PosSemidef) (ht : P.trace = 1) (hi : P * P = P)
    (hx : Xᴴ * X = P) (hm : Mᴴ * M ≤ 1) :
    ‖(M * unitAmpApply C X).trace - (M * unitAmpApply B X).trace‖ / 2 ≤
      echoHalfDiamond C B := by
  have h := echoHalfDiamond_bound C B (unit_input hp ht hi hx).le
  rw [unitAmpApply_reference,unitAmpApply_reference] at h
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hM : ‖channelTail (r:=D) M‖ ≤ 1 :=
    (channelTail_norm D _).trans (norm_contraction hm)
  have hw := witness_trace (unitAmpApply C X ⊗ₖ P - unitAmpApply B X ⊗ₖ P) hM
  rwa [channelTail,Matrix.mul_sub,Matrix.trace_sub,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,
    Matrix.trace_kronecker,ht,mul_one,mul_one] at hw

omit [DecidableEq D] in
theorem tensor_input {X : Fin n → Mat D} {r : Ket D}
    (h : ∀ i, (X i)ᴴ * X i = outerKet r) :
    (tensor X)ᴴ * tensor X = copies n (outerKet r) := by
  have he : (tensor X)ᴴ = tensor (fun i => (X i)ᴴ) := by
    ext i j : 1
    simp [tensor]
  rw [he,echoTensor_mul]
  simp only [h,copies]

theorem tensor_test (C B : Mat (D × D)) {X M : Fin n → Mat D} {r : Ket D}
    (hr : ‖r‖ = 1) (hx : ∀ i, (X i)ᴴ * X i = outerKet r) (hm : ∀ i, (M i)ᴴ * M i ≤ 1) :
    ‖(∏ i, (M i * unitAmpApply C (X i)).trace) -
      (∏ i, (M i * unitAmpApply B (X i)).trace)‖ / 2 ≤
      echoHalfDiamond (echoChannelCopies n C) (echoChannelCopies n B) := by
  have ht : (copies n (outerKet r)).trace = 1 := by simp [copies_trace,outer_normal,hr]
  have hi : copies n (outerKet r) * copies n (outerKet r) = copies n (outerKet r) := by
    rw [copies_multiply,outer_projector hr]
  have h := diamond_test (echoChannelCopies n C) (echoChannelCopies n B)
    (copies_psd n (outer_positive _)) ht hi (tensor_input hx) (echoTensor_contract _ hm)
  rwa [unitAmpApply_tensor,unitAmpApply_tensor,echoTensor_mul,echoTensor_mul,
    echoTensor_trace,echoTensor_trace] at h

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
