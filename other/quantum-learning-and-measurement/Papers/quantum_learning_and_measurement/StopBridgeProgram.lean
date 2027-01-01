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

public import Papers.quantum_learning_and_measurement.StopBridgeMarginal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}

/-- Abbreviation for `Option (Fin p)`. -/
abbrev Axis (p : ℕ) := Option (Fin p)
/-- Abbreviation for `Axis p → Matrix h a ℂ`. -/
abbrev Images (p : ℕ) (a h : Type) := Axis p → Matrix h a ℂ

/-- `bundle` is given by `Matrix.of fun z i => Y i.1 z i.2`. -/
def bundle (Y : Images p a h) : Matrix h (Axis p × a) ℂ :=
  Matrix.of fun z i => Y i.1 z i.2

omit [Fintype a] [DecidableEq a] [Fintype h] [DecidableEq h] in
theorem bundle_injective : Function.Injective (bundle (p:=p) (a:=a) (h:=h)) := by
  intro Y Z he
  funext i
  ext x y
  exact Matrix.ext_iff.mpr he x (i,y)

omit [Fintype a] [DecidableEq a] [DecidableEq h] [Fintype k] [DecidableEq k] in
theorem bundle_mul (C : Matrix k h ℂ) (Y : Images p a h) :
    C * bundle Y = bundle (fun i => C * Y i) := rfl

omit [Fintype a] [DecidableEq a] [DecidableEq h] in
theorem bundle_gram (Y : Images p a h) (i j : Axis p) (x y : a) :
    ((bundle Y)ᴴ * bundle Y) (i,x) (j,y) = ((Y i)ᴴ * Y j) x y := rfl

/-- `pullGram` is given by `Matrix.of fun i j => Φ ((A i.1)ᴴ * A j.1) i.2 j.2`. -/
def pullGram (Φ : Operation n a) (A : Axis p → Mat n) : Mat (Axis p × a) :=
  Matrix.of fun i j => Φ ((A i.1)ᴴ * A j.1) i.2 j.2

/-- `samples` is given by `fun i => channelProbe L (A i)`. -/
def samples (L : Matrix (n × n × a) a ℂ) (A : Axis p → Mat n) : Images p a (n × n × a) :=
  fun i => channelProbe L (A i)

theorem pullGram_compress (L : Matrix (n × n × a) a ℂ) (A : Axis p → Mat n) :
    pullGram (compress L) A = (bundle (samples L A))ᴴ * bundle (samples L A) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [pullGram,Matrix.of_apply,bundle_gram,samples,compress_apply,channelProbe]
  rw [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_assoc,
    Matrix.mul_assoc Lᴴ ((A i)ᴴ ⊗ₖ _),← Matrix.mul_kronecker_mul,Matrix.one_mul]

/-- `changeMap` is given by `(m:ℂ) • (cross Z Y + cross Y Z)`. -/
def changeMap (m : ℕ) (Z Y : Matrix (b × e) a ℂ) : Operation a b :=
  (m:ℂ) • (cross Z Y + cross Y Z)

/-- Linear equality of derivatives and the two positive Choi and Gram tests. -/
structure Program (m : ℕ) (A : Axis p → Mat n) (N : Matrix (b × e) a ℂ)
    (D : Fin p → Operation a b) (Φ : Operation n a) (Y : Images p a (b × e)) : Prop where
  /-- `Program.ucp` has type `UCP Φ`. -/
  ucp : UCP Φ
  /-- `Program.nominal` has type `Y none = N`. -/
  nominal : Y none = N
  /-- `Program.changes` has type `∀ i, D i = changeMap m (Y (some i)) N`. -/
  changes : ∀ i, D i = changeMap m (Y (some i)) N
  /-- `Program.gram` has type `(Matrix.fromBlocks (pullGram Φ A) (bundle Y)ᴴ (bundle Y)
  1).PosSemidef`. -/
  gram : (Matrix.fromBlocks (pullGram Φ A) (bundle Y)ᴴ (bundle Y) 1).PosSemidef

/-- `Admissible` is given by `∃ Φ Y, Program m A N D Φ Y`. -/
def Admissible (m : ℕ) (A : Axis p → Mat n) (N : Matrix (b × e) a ℂ)
    (D : Fin p → Operation a b) :=
  ∃ Φ Y, Program m A N D Φ Y

omit [Fintype k] [DecidableEq k] in
theorem schur (G : Mat k) (Y : Matrix h k ℂ) :
    (Matrix.fromBlocks G Yᴴ Y 1).PosSemidef ↔ (G - Yᴴ * Y).PosSemidef := by
  let _ : Invertible (1 : Mat h) := ⟨1,Matrix.one_mul _,Matrix.one_mul _⟩
  have he := Matrix.PosDef.fromBlocks₂₂ G Yᴴ (Matrix.PosDef.one (n:=h) (R:=ℂ))
  simpa only [conjTranspose_conjTranspose,inv_one,Matrix.mul_one] using he

theorem gram_test (L : Matrix (n × n × a) a ℂ) (A : Axis p → Mat n)
    (Y : Images p a h) :
    (Matrix.fromBlocks (pullGram (compress L) A) (bundle Y)ᴴ (bundle Y) 1).PosSemidef ↔
      ((bundle (samples L A))ᴴ * bundle (samples L A) - (bundle Y)ᴴ * bundle Y).PosSemidef := by
  rw [schur,pullGram_compress]

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
