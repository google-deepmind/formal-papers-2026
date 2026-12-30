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

public import Papers.quantum_learning_and_measurement.StopBridgeArms

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Single-call contractions in scaled Choi units

The linear form on the diagonal is normalized on every channel.
On a unitary slot the off-diagonal form evaluates the actual output
overlap of the corresponding two controlled arms.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

open CombFactor UnitaryMemory

namespace Gate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (a : Gate E)

/-- Abbreviation for `a.space × a.space`. -/
abbrev Site := a.space × a.space

/-- `prepare` is given by `Matrix.of fun i z => if z.1 = i then u.val z.2 else 0`. -/
def prepare (u : a.Probe) : Matrix a.space a.Site ℂ :=
  Matrix.of fun i z => if z.1 = i then u.val z.2 else 0

/-- `transfer` is given by `a.undo u * a.prepare u`. -/
def transfer (u : a.Probe) := a.undo u * a.prepare u

theorem prepare_action (u : a.Probe) (V : Mat a.space) :
    (a.prepare u) *ᵥ choiKet V = V *ᵥ u.val.ofLp := by
  funext i
  simp [prepare,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,choiKet,
    sum_ite_irrel,mul_comm]

theorem transfer_action (u : a.Probe) (V : Mat a.space) :
    act (a.transfer u) (WithLp.toLp 2 (choiKet V)) = a.arm u V := by
  rw [transfer,act_mul,arm]
  simp only [act,WithLp.ofLp_toLp,prepare_action]

theorem transfer_gram (u : a.Probe) :
    (a.transfer u)ᴴ * a.transfer u =
      carry a.space (vecMulVec (star u.val.ofLp) u.val.ofLp) := by
  rw [transfer,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (a.undo u)ᴴ,
    a.undo_iso u,Matrix.one_mul]
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases he : i = k
  · subst k
    simp [Matrix.mul_apply,prepare,carry,vecMulVec,apply_ite (star : ℂ → ℂ),ite_mul]
  simp [Matrix.mul_apply,prepare,carry,vecMulVec,apply_ite (star : ℂ → ℂ),ite_mul,
    he]

/-- `contrast` is given by `(Fintype.card a.space : ℂ)⁻¹ * ((a.transfer w)ᴴ * a.transfer u *
Y).trace`. -/
def contrast (u w : a.Probe) (Y : Mat a.Site) : ℂ :=
  (Fintype.card a.space : ℂ)⁻¹ * ((a.transfer w)ᴴ * a.transfer u * Y).trace

theorem contrast_total (u : a.Probe) {Y : Mat a.Site} (hy : proc a.slice Y) :
    a.contrast u u Y = 1 := by
  have ht : traceOut (Y - 1) = 0 := hy.2
  rw [foldSub,traceOut_one,sub_eq_zero] at ht
  rw [contrast,transfer_gram,trace_carry_mul,ht,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,trace_vecMulVec,a.probe_unit,smul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem contrast_unitary (u w : a.Probe) (V : Mat a.space) :
    a.contrast u w (StopHull.Unitary.matrix V) =
      inner ℂ (a.arm w V) (a.arm u V) := by
  rw [contrast,StopHull.Unitary.matrix,Matrix.mul_smul,trace_smul,smul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),choiOp,trace_outer,
    ← transfer_action,← transfer_action,act_inner]

end Gate


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
