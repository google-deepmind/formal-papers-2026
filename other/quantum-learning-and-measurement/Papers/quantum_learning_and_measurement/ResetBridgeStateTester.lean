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

public import Papers.quantum_learning_and_measurement.ResetBridgeTesterNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# State tomography normalizations in process coordinates
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]
namespace State
open QuantumLearning.Block.Lower


/-- `space` in state tomography normalizations in process coordinates. -/
def space (n : Type u) [Fintype n] : Submodule ℝ (Mat n) where
  carrier := {X | X.trace = 0}
  zero_mem' := trace_zero n ℂ
  add_mem' := by
    intro X Y hx hy
    change (X+Y).trace = 0
    change X.trace = 0 at hx
    change Y.trace = 0 at hy
    rw [trace_add,hx,hy,zero_add]
  smul_mem' := by
    intro c X hx
    change (c • X).trace = 0
    change X.trace = 0 at hx
    rw [trace_smul,hx,smul_zero]

theorem proper (n : Type u) [Fintype n] : traceless (space n) := by
  intro X hx
  change X.trace = 0 at hx
  rw [hx,Complex.zero_re]

omit [Nonempty n] in
theorem normalized : proc (space n) X ↔ X.PosSemidef ∧ X.trace = Fintype.card n := by
  change X.PosSemidef ∧ (X - 1).trace = 0 ↔ _
  rw [trace_sub,trace_one,sub_eq_zero]

/-- `process` is given by `(Fintype.card n : ℂ) • ρ`. -/
def process (ρ : Mat n) : Mat n := (Fintype.card n : ℂ) • ρ

omit [Nonempty n] in
theorem process_valid (hx : X.PosSemidef) (ht : X.trace = 1) :
    proc (space n) (process X) := by
  rw [normalized,process,trace_smul,ht,smul_eq_mul,mul_one]
  exact ⟨hx.smul (by positivity),rfl⟩

/-- `flat` is given by `(Fintype.card n : ℂ)⁻¹ • (1 : Mat n)`. -/
def flat (n : Type u) [Fintype n] [DecidableEq n] : Mat n :=
  (Fintype.card n : ℂ)⁻¹ • (1 : Mat n)

theorem flat_valid (n : Type u) [Fintype n] [DecidableEq n] [Nonempty n] :
    tester (space n) (flat n) := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨PosSemidef.one.smul (show 0 ≤ (Fintype.card n : ℂ)⁻¹ by positivity),?_⟩
  intro X hx
  rw [flat,Matrix.mul_smul,Matrix.mul_one,trace_smul,(normalized.mp hx).2,
    smul_eq_mul,inv_mul_cancel₀ hn]

theorem tester_eq : tester (space n) F ↔ F = flat n := by
  refine ⟨fun hf => ?_,fun h => h.symm ▸ flat_valid n⟩
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : (F - flat n).trace = 0 := by
    rw [trace_sub,hf.trace,(flat_valid n).trace,sub_self]
  have h := hf.2 _ (process_valid hf.1 hf.trace)
  rw [process,Matrix.smul_mul,trace_smul,smul_eq_mul] at h
  have he : (F * F).trace = (Fintype.card n : ℂ)⁻¹ := by
    rw [← inv_mul_cancel_left₀ hn (F * F).trace,h,mul_one]
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [(hf.1.isHermitian.sub (flat_valid n).1.isHermitian).eq,
    Matrix.mul_sub,trace_sub]
  rw [Matrix.sub_mul,trace_sub,he,flat,Matrix.smul_mul,Matrix.one_mul,trace_smul,hf.trace,
    smul_eq_mul,mul_one,sub_self,Matrix.mul_smul,Matrix.mul_one,trace_smul]
  unfold flat at ht
  rw [ht,smul_zero,sub_zero]

end State
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
