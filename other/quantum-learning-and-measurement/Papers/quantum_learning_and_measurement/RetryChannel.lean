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

public import Papers.quantum_learning_and_measurement.RetryComparison
public import Papers.quantum_learning_and_measurement.PaperAuditPooledSeparation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # The same Choi matrices for the two experiments

Take the square root of each qutrit replacement channel, unvectorize
its columns, and leave the reference qutrit untouched.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

open scoped MatrixOrder ComplexOrder
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.Reset.Ports QuantumLearning.PaperAudit.Rotations
    QuantumLearning.PaperAudit.Quota

/-- `kraus` is given by `Matrix.of fun i k => CFC.sqrt X (i,k) j`. -/
def kraus (X : Op) (j : Port) : Matrix D D ℂ :=
  Matrix.of fun i k => CFC.sqrt X (i,k) j

theorem represents {X : Op} (h : Channel X) :
    (∑ j, choiOp (kraus X j)) = X := by
  have hX : CFC.sqrt X * (CFC.sqrt X)ᴴ = X := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ h.1.nonneg
  refine Eq.trans ?_ hX
  ext ⟨i,k⟩ ⟨l,r⟩
  simp only [Matrix.sum_apply,choiOp,vecMulVec_apply,choiKet,kraus,of_apply,
    Pi.star_apply,Matrix.mul_apply,conjTranspose_apply]

lemma kraus_sum {X : Op} (h : Channel X) :
    (∑ j, (kraus X j)ᴴ * kraus X j) = 1 := by
  have ht := h.2
  rw [← represents h] at ht
  ext i k
  have he := congrArg (fun Z : Matrix D D ℂ => Z k i) ht
  simp only [traceOut,of_apply,Matrix.sum_apply,choiOp,vecMulVec_apply,Pi.star_apply,
    choiKet,Matrix.one_apply] at he
  rw [Finset.sum_comm] at he
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply]
  simpa only [mul_comm,eq_comm] using he

/-- `onFirst` is given by `kraus X j ⊗ₖ (1 : Matrix D D ℂ)`. -/
def onFirst (X : Op) (j : Port) : Op := kraus X j ⊗ₖ (1 : Matrix D D ℂ)

theorem onFirst_valid {X : Op} (h : Channel X) : valid (onFirst X) := by
  have eq (j : Port) : (onFirst X j)ᴴ * onFirst X j =
      ((kraus X j)ᴴ * kraus X j) ⊗ₖ (1 : Matrix D D ℂ) := by
    rw [onFirst,conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.mul_one]
  unfold valid
  simp_rw [eq]
  calc
    _ = (∑ j, (kraus X j)ᴴ * kraus X j) ⊗ₖ (1 : Matrix D D ℂ) := by
      ext ⟨i,k⟩ ⟨l,r⟩
      simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
    _ = _ := by rw [kraus_sum h,one_kronecker_one]

/-- Fields of `FailedCalls` for the companion construction: `ch`, `channel`. -/
structure FailedCalls where
  /-- `FailedCalls.ch` has type `Fin 3 → Label → Op`. -/
  ch : Fin 3 → Label → Op
  /-- `FailedCalls.channel` has type `∀ t g, Channel (ch t g)`. -/
  channel : ∀ t g, Channel (ch t g)

/-- `model` has type `Substitution n Port` in the companion construction. -/
def model (F : FailedCalls) (n : ℕ) : Substitution n Port where
  op := fun _ t g => onFirst (F.ch t g)
  ok := fun _ t g => onFirst_valid (F.channel t g)

lemma rate_noise (A : Label → Op) (g : Label) :
    atRate A (fun _ => noise) g = (1-noise) • choiOp (gate g) + noise • A g := by
  rw [atRate,QuantumLearning.GateTetra.mixed]
  congr 2
  ring

/-- `pair` is given by `atRate (F.ch 0) (fun _ => noise) g ⊗ₖ atRate (F.ch 1) (fun _ => noise) g`.
-/
def pair (F : FailedCalls) (g : Label) : Matrix Space Space ℂ :=
  atRate (F.ch 0) (fun _ => noise) g ⊗ₖ atRate (F.ch 1) (fun _ => noise) g

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
