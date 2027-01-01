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

public import Papers.quantum_learning_and_measurement.FisherPrivateLift
public import Papers.quantum_learning_and_measurement.PhaseBranches

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Turning a private coupling into two tester amplitudes

Equal column Gram matrices suffice even if the deterministic device or
the selected tester has a kernel. The final cross product acts on the
ordinary process space. The private coupling is used only in the proof.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology


open QuantumLearning.CombFactor

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {P Q : Mat k} {F G : Mat n} {d : ℝ} {V : Submodule ℝ (Mat n)}

/-- Abbreviation for `n ⊕ (k ⊕ k)`. -/
abbrev CommonOut (n k : Type) := n ⊕ (k ⊕ k)

/-- `rightPad` is given by `fromRows 0 B`. -/
def rightPad (n : Type) (B : Matrix (k ⊕ k) k ℂ) : Matrix (CommonOut n k) k ℂ :=
  fromRows 0 B

omit [DecidableEq n] [DecidableEq k] in
theorem rightPad_gram (B C : Matrix (k ⊕ k) k ℂ) :
    (rightPad n B)ᴴ * rightPad n C = Bᴴ * C := by
  classical
  simp [rightPad,conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

omit [DecidableEq k] [DecidableEq n] in
theorem match_one {U : Matrix n k ℂ} (hf : F.PosSemidef)
    (X : Matrix (k ⊕ k) k ℂ) (hx : Xᴴ * X = Uᴴ * F * U) :
    ∃ A : Matrix (CommonOut n k) n ℂ, Aᴴ * A = F ∧ A * U = rightPad n X := by
  classical
  obtain ⟨C,rfl⟩ := constant_square hf
  let B : Matrix (CommonOut n k) n ℂ := fromRows Cᴴ 0
  have hb : Bᴴ * B = C * Cᴴ := by
    simp [B,conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have he : (B*U)ᴴ * (B*U) = (rightPad n X)ᴴ * rightPad n X := by
    rw [rightPad_gram,hx,conjTranspose_mul,←hb]
    simp only [Matrix.mul_assoc]
  obtain ⟨T,ht,htx⟩ := equal_gram_extension _ _ he
  refine ⟨T * B,?_,by rw [Matrix.mul_assoc,htx]⟩
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, ht, Matrix.one_mul,hb]

omit [DecidableEq n] in
theorem match_pair {U : Matrix n k ℂ} (hf : F.PosSemidef) (hg : G.PosSemidef)
    (hp : privateClose (Uᴴ * F * U) (Uᴴ * G * U) d) :
    ∃ A B : Matrix (CommonOut n k) n ℂ, Aᴴ*A = F ∧ Bᴴ*B = G ∧
      ((A*U)ᴴ * (B*U)).trace.re = 1-d/2 := by
  classical
  obtain ⟨Z,hz,he⟩ := hp.lift
  obtain ⟨X,Y,hx,hy,heq⟩ := twinGram hz 1
  simp only [Nat.cast_one,one_smul] at hx hy heq
  obtain ⟨A,ha,hax⟩ := match_one hf X hx
  obtain ⟨B,hb,hby⟩ := match_one hg Y hy
  exact ⟨A,B,ha,hb,by rw [hax,hby,rightPad_gram,heq,he]⟩

variable {e : Type} [Fintype e]

omit [Fintype n] [DecidableEq n] in
theorem join_gram (A B : Matrix e n ℂ) :
    (fromBlocks (Aᴴ*A) (Aᴴ*B) (Aᴴ*B)ᴴ (Bᴴ*B)).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (fromCols A B)
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul_fromCols] at h
  rw [conjTranspose_mul,conjTranspose_conjTranspose]
  exact h

omit [DecidableEq n] [DecidableEq k] in
theorem history_pairing (A B : Matrix e n ℂ) (U W : Matrix n k ℂ) :
    ((A*U)ᴴ * (B*W)).trace = (W*Uᴴ * (Aᴴ*B)).trace := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.mul_assoc]

omit [DecidableEq k] in
theorem arm_mass {A : Matrix e n ℂ} {U : Matrix n k ℂ} (hf : tester V (Aᴴ * A))
    (hx : proc V (U * Uᴴ)) : ((A*U)ᴴ*(A*U)).trace = 1 := by
  rw [history_pairing, hf.2 _ hx]

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
