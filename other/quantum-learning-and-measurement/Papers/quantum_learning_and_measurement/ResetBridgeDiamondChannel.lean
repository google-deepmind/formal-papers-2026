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

public import Papers.quantum_learning_and_measurement.ResetBridgeDiamondTensor
public import Papers.quantum_learning_and_measurement.UnitaryChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rectangular channel sections and a reference-independent upper bound
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

namespace Diamond

open QuantumLearning.Block.Lower

universe u v w

open QuantumLearning.Block.Last (channel channel_tp)
open scoped Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
  {R : Type u} {e : Type v} [Fintype e] {f : Type w} [Fintype f]
  {P X Q : Mat (B × A)} {U Z W : Mat (A × R)}

open QuantumLearning.CombFactor


/-- `space` has type `Submodule ℝ (Mat (B × A))` in rectangular channel sections and a
reference-independent upper bound. -/
def space (B A : Type) [Fintype B] : Submodule ℝ (Mat (B × A)) where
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

lemma square (A : Type) [Fintype A] : space A A =
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory.outputKernel A := by
  ext X
  rfl

theorem proper (B A : Type) [Fintype B] [Fintype A] : traceless (space B A) := by
  classical
  intro X h
  change traceOut X = 0 at h
  rw [← foldTrace, h, trace_zero, Complex.zero_re]

variable [DecidableEq B] [DecidableEq A]

omit [Fintype A] in
theorem device : proc (space B A) X ↔ Block.Last.Device X := by
  change X.PosSemidef ∧ traceOut (X - 1) = 0 ↔
    0 ≤ X ∧ traceOut X = (Fintype.card B : ℂ) • (1 : Mat A)
  rw [nonneg_iff_posSemidef, foldSub, traceOut_one, sub_eq_zero]

variable [Nonempty B]

theorem normalization {F : Mat (B × A)} (hf : tester (space B A) F) :
    F = carry B ((Fintype.card B : ℂ)⁻¹ • traceOut F) := by
  let K := (Fintype.card B : ℂ)⁻¹ • traceOut F
  let H := F - carry B K
  have hn : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk : K.PosSemidef :=
    (foldPSD hf.1).smul (show 0 ≤ (Fintype.card B : ℂ)⁻¹ by positivity)
  have hh : H.IsHermitian := hf.1.isHermitian.sub (liftPSD hk).isHermitian
  have he : traceOut H = 0 := by
    unfold H K
    rw [foldSub,foldCarry,smul_inv_smul₀ hn,sub_self]
  have h1 := tester_annihilates hf hh he
  suffices H = 0 from sub_eq_zero.mp this
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [hh.eq, show H * H = H * F - H * carry B K from Matrix.mul_sub _ _ _,
    trace_sub, h1, trace_mul_comm, trace_carry_mul, he, Matrix.mul_zero, trace_zero, sub_zero]

variable [Nonempty A] [Fintype R] [DecidableEq R]

theorem induced (X : Mat (B × A)) (Z : Mat (A × R)) :
    traceNorm (channel X Z) ≤ support (space B A) X * traceNorm Z := by
  obtain ⟨a,b,P,Q,_,_,hp,hq,hx,he⟩ := (support_duality (proper B A) X).2.1
  obtain ⟨U,W,hz,hu,hw⟩ := input_block Z
  have h := off_diagonal (linked hx hz)
  rw [scale,scale,trace_smul,trace_smul,channel_tp P (device.mp hp),
    channel_tp Q (device.mp hq),Complex.smul_re,Complex.smul_re,smul_eq_mul,
    smul_eq_mul,hu,hw] at h
  rw [← he]
  exact h.trans_eq (by ring)

end Diamond
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
