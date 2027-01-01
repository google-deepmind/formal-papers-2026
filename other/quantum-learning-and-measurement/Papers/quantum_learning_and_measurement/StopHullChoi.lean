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

public import Papers.quantum_learning_and_measurement.StopHullTesterStage
public import Papers.quantum_learning_and_measurement.UnitaryChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completing a unitary velocity to a deterministic majorant

We use the project convention in which the channel Choi matrix is
scaled by the output dimension. A centered velocity W with W* W at
most c times the identity has a deterministic Choi majorant of weight
c, obtained by adding a positive product matrix. The case c = 0 is
included without ever dividing by a zero weight.
-/

open Matrix Phase Phase.UnitaryMemory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.StopHull.Unitary
open CombFactor

variable {d : Type} [Fintype d] [DecidableEq d] {V W : Mat d} {c s : ℝ}

/-- `matrix` is given by `(Fintype.card d : ℂ) • choiOp V`. -/
def matrix (V : Mat d) := (Fintype.card d : ℂ) • choiOp V

/-- Placing the same ket on every diagonal column accounts for the
Choi scale and gives a square factor. -/
def columns (V : Mat d) : Mat (d × d) :=
  Matrix.of fun a b => if b.1 = b.2 then choiKet V a else 0

/-- `tangent` is given by `columns W * (columns V)ᴴ + columns V * (columns W)ᴴ`. -/
def tangent (V W : Mat d) :=
  columns W * (columns V)ᴴ + columns V * (columns W)ᴴ

theorem columns_mul (V W : Mat d) :
    columns V * (columns W)ᴴ =
      (Fintype.card d : ℂ) • vecMulVec (choiKet V) (star (choiKet W)) := by
  ext a b
  simp [Matrix.mul_apply,columns,Fintype.sum_prod_type,vecMulVec,
    apply_ite (star : ℂ → ℂ),ite_mul,mul_ite]

theorem columns_factor (V : Mat d) : matrix V = columns V * (columns V)ᴴ :=
  (columns_mul V V).symm

theorem physical (hu : Vᴴ * V = 1) : proc (outputKernel d) (matrix V) := by
  obtain ⟨hp,he⟩ := unitary_channel V hu
  refine ⟨hp.smul (by positivity), ?_⟩
  change traceOut (matrix V - 1) = 0
  rw [matrix,foldSub,traceOut_smul,he,traceOut_one,sub_self]

omit [DecidableEq d] in
private theorem real_traceOut (a : ℝ) (X : Mat (d × d)) :
    traceOut (a • X) = a • traceOut X := by
  rw [← Complex.coe_smul,traceOut_smul,Complex.coe_smul]

omit [DecidableEq d] in
private theorem add_traceOut (X Y : Mat (d × d)) :
    traceOut (X + Y) = traceOut X + traceOut Y := by
  ext
  simp [traceOut,Finset.sum_add_distrib]

theorem diagonal_completion {Z : Mat (d × d)} (hc : 0 ≤ c) (hz : Z.PosSemidef)
    (he : traceOut Z = c • traceOut (1 : Mat (d × d))) :
    ∃ Y, proc (outputKernel d) Y ∧ c • Y = Z := by
  rcases hc.eq_or_lt with h0 | hp
  · have ht : Z.trace.re = 0 := by
      rw [← foldTrace Z,he,← h0,zero_smul,trace_zero,Complex.zero_re]
    exact ⟨1,proc_one _,by rw [← h0,zero_smul,trace_re_zero hz ht]⟩
  · refine ⟨c⁻¹ • Z,⟨hz.smul (inv_nonneg.mpr hp.le),?_⟩,smul_inv_smul₀ hp.ne' Z⟩
    change traceOut (c⁻¹ • Z - 1) = 0
    rw [foldSub,real_traceOut,he,inv_smul_smul₀ hp.ne',sub_self]

theorem majorant (hc : 0 ≤ c) (hw : (c • (1 : Mat d) - Wᴴ * W).PosSemidef) :
    ∃ Y, proc (outputKernel d) Y ∧ (c • Y - columns W * (columns W)ᴴ).PosSemidef := by
  let R := (c • (1 : Mat d) - Wᴴ * W)ᵀ
  have hr : (carry d R).PosSemidef := liftPSD hw.transpose
  have hm : (matrix W).PosSemidef := by
    rw [columns_factor]
    exact posSemidef_self_mul_conjTranspose _
  have he : traceOut (matrix W + carry d R) = c • traceOut (1 : Mat (d × d)) := by
    rw [add_traceOut,matrix,traceOut_smul,choiOp,fold_kets,foldCarry,← smul_add,
      traceOut_one,smul_comm c]
    unfold R
    rw [transpose_sub,transpose_smul,transpose_one,add_sub_cancel]
  obtain ⟨Y,hy,he'⟩ := diagonal_completion hc (hm.add hr) he
  exact ⟨Y,hy,by rw [he',← columns_factor,add_sub_cancel_left]; exact hr⟩

theorem lift_exists (hu : Vᴴ * V = 1) (hs : 0 ≤ s)
    (hw : ((s ^ 2 / 4) • (1 : Mat d) - Wᴴ * W).PosSemidef) :
    Nonempty (Tester.Lift (outputKernel d) (matrix V) (tangent V W) s) := by
  obtain ⟨Y,hy,hb⟩ := majorant (by positivity) hw
  exact ⟨⟨columns V,columns W,Y,hs,physical hu,hy,columns_factor V,rfl,hb⟩⟩


end QuantumLearning.StopHull.Unitary
end

end Papers.quantum_learning_and_measurement
