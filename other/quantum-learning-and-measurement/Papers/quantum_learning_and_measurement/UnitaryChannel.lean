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

public import Papers.quantum_learning_and_measurement.UnitaryLaw
public import Papers.quantum_learning_and_measurement.PhasePorts
public import Papers.quantum_learning_and_measurement.PhaseTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One-channel normalization in unscaled Choi coordinates

The output index comes first. For a positive one-slot effect F normalized
on every channel, the traceless variations are precisely the kernel of
the output partial trace. The resulting effect is the output identity
tensored with a transposed input density matrix.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Ordinary, unscaled Choi matrices of trace-preserving channels. -/
def Channel (X : Mat (n × n)) : Prop := X.PosSemidef ∧ traceOut X = 1

/-- `choiKet` is given by `fun a => X a.1 a.2`. -/
def choiKet (X : Mat n) : n × n → ℂ := fun a => X a.1 a.2

/-- `choiOp` is given by `vecMulVec (choiKet X) (star (choiKet X))`. -/
def choiOp (X : Mat n) : Mat (n × n) := vecMulVec (choiKet X) (star (choiKet X))

omit [DecidableEq n] in
lemma fold_kets (X Y : Mat n) :
    traceOut (vecMulVec (choiKet Y) (star (choiKet X))) = (Xᴴ * Y)ᵀ := by
  ext i j
  simp [traceOut, choiKet, vecMulVec, Matrix.mul_apply, mul_comm]

theorem unitary_channel (U : Mat n) (hU : Uᴴ * U = 1) : Channel (choiOp U) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  rw [choiOp, fold_kets, hU, transpose_one]

lemma trace_outer {α : Type} [Fintype α] (F : Mat α) (x y : α → ℂ) :
    (F * vecMulVec y (star x)).trace = star x ⬝ᵥ (F *ᵥ y) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem density_pairing (ρ X Y : Mat n) :
    star (choiKet X) ⬝ᵥ (carry n ρᵀ *ᵥ choiKet Y) = (ρ * Xᴴ * Y).trace := by
  rw [← trace_outer, trace_carry_mul, fold_kets, ← transpose_mul, trace_transpose,
    trace_mul_comm, Matrix.mul_assoc]

/-- `outputKernel` has type `Submodule ℝ (Mat (n × n))` in one-channel normalization in unscaled
Choi coordinates. -/
def outputKernel (n : Type) [Fintype n] : Submodule ℝ (Mat (n × n)) where
  carrier := {X | traceOut X = 0}
  zero_mem' := by ext; simp [traceOut]
  add_mem' := by
    intro X Y hx hy
    change traceOut (X + Y) = 0
    have ha : traceOut (X + Y) = traceOut X + traceOut Y := by
      ext; simp [traceOut, Finset.sum_add_distrib]
    exact ha.trans ((congrArg₂ (· + ·) hx hy).trans (zero_add _))
  smul_mem' := by
    intro c X hx
    change traceOut (c • X) = 0
    change traceOut X = 0 at hx
    rw [← Complex.coe_smul, traceOut_smul, hx, smul_zero]

variable [Nonempty n]

lemma scaled_normalization {F : Mat (n × n)} (hf : F.PosSemidef)
    (hn : ∀ X, Channel X → (F * X).trace = 1) :
    Phase.tester (outputKernel n) ((Fintype.card n : ℂ)⁻¹ • F) := by
  have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp : 0 ≤ (Fintype.card n : ℂ)⁻¹ := by positivity
  refine ⟨hf.smul hp, fun X hx => ?_⟩
  have he : traceOut (X - 1) = 0 := hx.2
  rw [foldSub, traceOut_one, sub_eq_zero] at he
  have hX : Channel ((Fintype.card n : ℂ)⁻¹ • X) := by
    refine ⟨hx.1.smul hp, ?_⟩
    rw [traceOut_smul, he, inv_smul_smul₀ hc]
  rw [trace_mul_comm, Matrix.smul_mul, ← Matrix.mul_smul]
  exact hn _ hX

/-- The conditional effect fixes a single input state for every complex
matrix inserted into this slot. -/
theorem single_slot_density {F : Mat (n × n)} (hf : F.PosSemidef)
    (hn : ∀ X, Channel X → (F * X).trace = 1) :
    ∃ ρ : Mat n, ρ.PosSemidef ∧ ρ.trace = 1 ∧ F = carry n ρᵀ := by
  let c := (Fintype.card n : ℂ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht := scaled_normalization hf hn
  let K := traceOut (c⁻¹ • F)
  have hk : K.PosSemidef := foldPSD ht.1
  have hk' : K.trace = 1 := (foldTrace _).trans ht.trace
  let D := F - carry n K
  have hd : traceOut D = 0 := by
    rw [show D = F - carry n K from rfl, foldSub, foldCarry]
    change traceOut F - c • traceOut (c⁻¹ • F) = 0
    rw [traceOut_smul, smul_inv_smul₀ hc, sub_self]
  have hh : D.IsHermitian := hf.isHermitian.sub (liftPSD hk).isHermitian
  have hz := tester_annihilates ht hh hd
  rw [Matrix.mul_smul, trace_smul] at hz
  have h0 : (D * F).trace = 0 := (smul_eq_zero.mp hz).resolve_left (inv_ne_zero hc)
  refine ⟨Kᵀ, hk.transpose, (trace_transpose _).trans hk', ?_⟩
  rw [transpose_transpose]
  apply sub_eq_zero.mp
  change D = 0
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [hh.eq, show D * D = D * F - D * carry n K from Matrix.mul_sub _ _ _,
    trace_sub, h0, trace_mul_comm, trace_carry_mul, hd, Matrix.mul_zero, trace_zero, sub_zero]

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
