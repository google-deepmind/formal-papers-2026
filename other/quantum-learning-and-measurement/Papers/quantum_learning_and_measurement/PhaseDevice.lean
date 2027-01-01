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

public import Papers.quantum_learning_and_measurement.PhasePorts
public import Papers.quantum_learning_and_measurement.CombFactorCompact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Deterministic finite processes on the affine slice

A matrix lies on the scaled positive slice precisely when an ordinary
sequence of isometries realizes it. No invertibility of the prefix
matrices, purification oracle or device-controlled operation is needed.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker


variable {A B H : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype H] [DecidableEq H]

omit [DecidableEq B] [DecidableEq H] [Fintype H] in
theorem gramIsoEmbedding [Finite H] (X : Matrix A H ℂ) (Y : Matrix B H ℂ)
    (R : Matrix B A ℂ) (hr : Isometric R) (he : Xᴴ * X = Yᴴ * Y) :
    ∃ U : Matrix B A ℂ, Isometric U ∧ U * X = Y := by
  classical
  let _ := Fintype.ofFinite H
  have h : (R * X)ᴴ * (R * X) = Yᴴ * Y := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, hr, Matrix.one_mul, he]
  obtain ⟨U,hu,heq⟩ := equal_gram_extension _ _ h
  exact ⟨U * R, hu.compose hr, by rw [Matrix.mul_assoc, heq]⟩

omit [DecidableEq B] in
/-- An incoming singular prefix can still be extended by an isometry. -/
theorem portExtension (W : Phase.Mat H) (C : Phase.Mat (B × A × H))
    (hb : Fintype.card B ≠ 0)
    (he : traceOut (C * Cᴴ) = carry A (W * Wᴴ)) :
    ∃ U : Matrix (B × B × A × H) (A × H) ℂ, Isometric U ∧ assemble W U = C := by
  classical
  have h : (carry A W)ᴴᴴ * (carry A W)ᴴ = (regroup C)ᴴᴴ * (regroup C)ᴴ := by
    rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, carry_adjoint, carry_mul,
      regroup_gram, he]
  obtain ⟨R,hr,heq⟩ := gramIsoEmbedding _ _ (bell B (A × H)) (bell_isometric _ _ hb) h
  refine ⟨Rᴴᵀ, (isometric_transpose _).mpr ?_, ?_⟩
  · rw [conjTranspose_conjTranspose]
    exact hr
  · have hq := congrArg conjTranspose heq
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose] at hq
    rw [assemble, transpose_transpose, hq, ungroup_regroup]

variable {P : List Port}

/-- `Circuit.ValidAt` in deterministic finite processes on the affine slice. -/
def Circuit.ValidAt (z : ℂ) : {P : List Port} → Circuit P → Prop
  | _, .start => True
  | _, .add _ pre U => pre.ValidAt z ∧ Isometric (U z)

/-- `Circuit.scaled` is given by `(outputDim P : ℂ) • (c.amplitude z * (c.amplitude z)ᴴ)`. -/
def Circuit.scaled (c : Circuit P) (z : ℂ) : Sq P ℂ :=
  (outputDim P : ℂ) • (c.amplitude z * (c.amplitude z)ᴴ)

theorem Circuit.physical (c : Circuit P) (z : ℂ) (hc : c.ValidAt z) :
    Phase.proc (portSpace P) (c.scaled z) := by
  induction c with
  | start =>
    simpa [scaled, outputDim, amplitude] using Phase.proc_one (portSpace [])
  | @add P p pre U ih =>
    have hg := (ih hc.1).2
    refine ⟨(posSemidef_self_mul_conjTranspose _).smul (by positivity),?_⟩
    refine ⟨(Fintype.card p.output : ℝ) • (pre.scaled z - 1),
      (portSpace P).smul_mem _ hg,?_⟩
    change traceOut (((Fintype.card p.output * outputDim P : ℕ) : ℂ) •
      (assemble (pre.amplitude z) (U z) * (assemble (pre.amplitude z) (U z))ᴴ) -
      (1 : Phase.Mat (p.output × p.input × history P))) = _
    rw [foldSub,traceOut_smul,assemble_causal _ _ hc.2,traceOut_one,Nat.cast_mul,mul_smul,
        ← Complex.coe_smul,Complex.ofReal_natCast,carry_smul,← smul_sub,← carry_smul]
    congr 1
    rw [← carry_one p.input (history P)]
    ext ⟨a,i⟩ ⟨b,j⟩
    exact (mul_sub ((1 : Phase.Mat p.input) a b) (pre.scaled z i j)
      ((1 : Phase.Mat (history P)) i j)).symm


theorem portPrefix {p : Port} {X : Phase.Mat (p.output × p.input × history P)}
    (ha : Fintype.card p.input ≠ 0) (hb : Fintype.card p.output ≠ 0)
    (hx : Phase.proc (portSpace (p :: P)) X) :
    ∃ Y : Sq P ℂ, Phase.proc (portSpace P) Y ∧
        traceOut X = (Fintype.card p.output : ℂ) • carry p.input Y := by
  obtain ⟨Z,hz,he⟩ := hx.2
  let r := Fintype.card p.output
  let Y := (r : ℂ)⁻¹ • Z + 1
  have hn : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hy : traceOut X = (r : ℂ) • carry p.input Y := by
    rw [foldSub, traceOut_one] at he
    rw [sub_eq_iff_eq_add.mp he]
    unfold Y
    rw [← carry_smul, smul_add, smul_inv_smul₀ hn, carry, carry, kronecker_add, kronecker_smul,
      one_kronecker_one]
  refine ⟨Y,⟨?_,?_⟩,hy⟩
  · have hk := (foldPSD hx.1).smul (show 0 ≤ (r : ℂ)⁻¹ by positivity)
    rw [hy,inv_smul_smul₀ hn] at hk
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero ha)
    rw [← principal_carry a Y]
    exact hk.submatrix _
  · unfold Y
    rw [add_sub_cancel_right, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul]
    exact (portSpace P).smul_mem _ hz

theorem portProcess_realized {X : Sq P ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hx : Phase.proc (portSpace P) X) :
    ∃ c : Circuit P, ∀ z, c.ValidAt z ∧ c.scaled z = X := by
  induction P with
  | nil =>
    have h := hx.2
    rw [portSpace, Submodule.mem_bot, sub_eq_zero] at h
    exact ⟨.start,fun z => ⟨trivial,by simp [Circuit.scaled, Circuit.amplitude, outputDim, h]⟩⟩
  | cons p P ih =>
    change Fintype.card p.input * inputDim P ≠ 0 at ha
    change Fintype.card p.output * outputDim P ≠ 0 at ho
    have hn : (outputDim (p :: P) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho
    obtain ⟨hi,hai⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨hb,hbo⟩ := mul_ne_zero_iff.mp ho
    obtain ⟨Y,hy,hxy⟩ := portPrefix hi hb hx
    obtain ⟨pre,hpre⟩ := ih hai hbo hy
    obtain ⟨C,hc⟩ := constant_square
      (hx.1.smul (show 0 ≤ (outputDim (p :: P) : ℂ)⁻¹ by positivity))
    have hs : (outputDim (p :: P) : ℂ) • (C * Cᴴ) = X := by
      rw [hc, smul_inv_smul₀ hn]
    have he (z : ℂ) : traceOut (B := p.output) (I := p.input × history P) (C * Cᴴ) =
        carry p.input (pre.amplitude z * (pre.amplitude z)ᴴ) := by
      apply (smul_right_injective _ hn)
      dsimp only
      rw [← traceOut_smul, hs, hxy, ← (hpre z).2, Circuit.scaled, carry_smul, smul_smul]
      simp [outputDim]
    choose U hu hu' using fun z => portExtension (pre.amplitude z) C hb (he z)
    refine ⟨.add p pre U,fun z => ⟨⟨(hpre z).1,hu z⟩,?_⟩⟩
    simpa only [Circuit.scaled, Circuit.amplitude, hu' z] using hs

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
