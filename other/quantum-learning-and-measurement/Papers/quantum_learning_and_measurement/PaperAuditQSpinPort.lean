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

public import Papers.quantum_learning_and_measurement.GuardedPhaseSharp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A spin experiment with a fixed visibility

I take the eigenvectors of Pauli Y proportional to (1,i) and (i,1).
With these phases X interchanges them. Each Choi index is (output,input).
The two vector normalizations and the scaled Choi convention contribute
a factor of one eighth at each site.
-/

open Matrix Phase QuantumLearning.GuardedPhase QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

/-- `sign` is given by `if x then -1 else 1`. -/
def sign (x : Bool) : ℝ := if x then -1 else 1

/-- `wave` is given by `if x then ![Complex.I,1] else ![1,Complex.I]`. -/
def wave (x : Bool) : Q → ℂ :=
  if x then ![Complex.I,1] else ![1,Complex.I]

/-- `arm` is given by `wave y w.1 * conj (wave x w.2)`. -/
def arm (x y : Bool) (w : Wire) := wave y w.1 * conj (wave x w.2)

/-- `pair` is given by `(1/8 : ℝ) • vecMulVec (arm x y) (star (arm z y))`. -/
def pair (x z y : Bool) : Mat Wire :=
  (1/8 : ℝ) • vecMulVec (arm x y) (star (arm z y))

/-- `kernel` is given by `(1 + sign x * sign y * v)/2`. -/
def kernel (v : ℝ) (x y : Bool) : ℝ := (1 + sign x * sign y * v)/2

theorem completeness (x z : Bool) :
    ∑ y, pair x z y =
      carry Q ((1/4 : ℝ) • vecMulVec (star (wave x)) (wave z)) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [pair,arm,wave,carry,vecMulVec,
      Matrix.kroneckerMap_apply] <;> ring

theorem normalized_pair {X : Mat Wire} (h : proc channelSpace X) (x z : Bool) :
    ∑ y, (pair x z y * X).trace = if x = z then 1 else 0 := by
  have ht := h.2
  change traceOut (X - 1) = 0 at ht
  rw [foldSub,sub_eq_zero,traceOut_one] at ht
  rw [← trace_sum,← Matrix.sum_mul,completeness,trace_carry_mul,ht]
  cases x <;> cases z <;> apply Complex.ext <;>
    simp [wave,vecMulVec,trace,Q,Fin.sum_univ_two] <;> norm_num

theorem reduce_pair (M : Mat Q) (x z y : Bool) :
    (pair x z y * scaled M).trace =
      ∑ i : Q, ∑ j : Q,
        (arm x y (i,i) * conj (arm z y (j,j)) * M j i) / 4 := by
  simp [trace,Matrix.mul_apply,Fintype.sum_prod_type,pair,GuardedPhase.scaled,GuardedPhase.embed,
    vecMulVec,Complex.real_smul]
  ring

theorem nominal_pair (v : ℝ) (x z y : Bool) :
    (pair x z y * channel v).trace = if x = z then (kernel v x y : ℂ) else 0 := by
  rw [channel,reduce_pair]
  cases x <;> cases z <;> cases y <;> apply Complex.ext <;>
    simp [Q,Fin.sum_univ_two,arm,wave,GuardedPhase.correlation,kernel,sign] <;> ring

theorem derivative_pair (v : ℝ) (x z y : Bool) :
    (pair x z y * phaseDerivative v).trace =
      if x = z then 0 else ((sign y*v/2:ℝ) : ℂ) := by
  rw [phaseDerivative,reduce_pair]
  cases x <;> cases z <;> cases y <;> apply Complex.ext <;>
    simp [Q,Fin.sum_univ_two,arm,wave,GuardedPhase.direction,sign] <;> ring


end QuantumLearning.PaperAuditQ.Spin
end

end Papers.quantum_learning_and_measurement
