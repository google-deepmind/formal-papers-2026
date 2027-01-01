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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewDevice
public import Papers.quantum_learning_and_measurement.ResetBridgeRepeatedPhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}

/-- Abbreviation for `Bool × Bool`. -/
abbrev Bit := Bool × Bool

/-- `extract` has type `Operation A Bit` in the companion construction. -/
def extract (S : Bool → Matrix D A ℂ) : Operation A Bit where
  aux := D
  finite := inferInstance
  op r := Matrix.of (fun i j => if i.1 = i.2 then S i.1 r j else 0)

omit [DecidableEq A] in
theorem extract_entry (S : Bool → Matrix D A ℂ) (X : Mat A) (i j : Bit) :
    (extract S).push X i j =
      if i.1 = i.2 ∧ j.1 = j.2 then (X * ((S j.1)ᴴ * S i.1)).trace else 0 := by
  classical
  by_cases hi : i.1 = i.2
  · by_cases hj : j.1 = j.2
    · rw [ite_eq_left ⟨hi,hj⟩,Matrix.trace_mul_cycle',← Matrix.mul_assoc]
      simp only [Operation.push,extract,Matrix.sum_apply,Matrix.mul_apply,of_apply,
        conjTranspose_apply,ite_eq_left hi,ite_eq_left hj,Matrix.trace,diag_apply]
      rfl
    simp [Operation.push,extract,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,hj]
  simp [Operation.push,extract,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,hi]

theorem extract_channel (S : Bool → Matrix D A ℂ)
    (h : ∀ i, tester V ((S i)ᴴ * S i)) (hx : proc V X) :
    Channel ((extract S).push X) := by
  refine ⟨(extract S).push_psd hx.1,?_⟩
  ext i j
  cases i <;> cases j <;>
    simp only [traceOut, Fintype.univ_bool, extract_entry, (h _).2 X hx, Finset.sum_boole,
      of_apply, and_self, one_apply_eq, Nat.cast_eq_one, Bool.eq_false_and_eq_true_self,
      Finset.filter_false, Finset.card_empty, CharP.cast_eq_zero, ne_eq, Bool.false_eq_true,
      not_false_eq_true, one_apply_ne, Bool.eq_true_and_eq_false_self, Bool.true_eq_false] <;>
          decide

/-- `twist` is given by `diagonal (fun i => if i then Complex.exp ((t:ℂ)*Complex.I) else 1)`. -/
def twist (t : ℝ) : Mat Bool :=
  diagonal (fun i => if i then Complex.exp ((t:ℂ)*Complex.I) else 1)

omit [DecidableEq A] in
theorem extract_phase (S : Bool → Matrix D A ℂ) (hx : X.PosSemidef)
    (h0 : ∀ i, (X * ((S i)ᴴ * S i)).trace = 1) (t : ℝ)
    (h1 : (X * ((S false)ᴴ * S true)).trace = Complex.exp ((t : ℂ) * Complex.I)) :
    (extract S).push X = choiOp (twist t) := by
  have h2 : (X * ((S true)ᴴ * S false)).trace = star (Complex.exp ((t:ℂ)*Complex.I)) := by
    rw [← h1,← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hx.isHermitian.eq,trace_mul_comm]
  have h3 : Complex.exp ((t:ℂ) * Complex.I) * star (Complex.exp ((t:ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [extract_entry, and_self, ↓reduceIte, h0, choiOp, twist, vecMulVec_apply, choiKet,
      diagonal_apply_eq, Bool.false_eq_true, Pi.star_apply, star_one, mul_one, and_false,
      ne_eq, not_false_eq_true, diagonal_apply_ne, star_zero, mul_zero, Bool.true_eq_false,
      h2, RCLike.star_def, one_mul, and_true, zero_mul, h1]
  exact h3.symm

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
