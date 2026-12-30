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

public import Papers.quantum_learning_and_measurement.StopBridgeStackChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Prepare
variable [DecidableEq I] {R₀ : I → Matrix (D × E) B ℂ}


/-- `pad` is given by `Sum.elim M (fun _ => 0)`. -/
def pad (M : I → Matrix C B ℂ) : I ⊕ B → Matrix C B ℂ := Sum.elim M (fun _ => 0)

omit [DecidableEq C] [DecidableEq B] [DecidableEq I] in
theorem effect_pad (M : I → Matrix C B ℂ) : effect (pad M) = effect M := by
  simp [effect,pad,Fintype.sum_sum_type]

omit [DecidableEq C] [DecidableEq B] [DecidableEq I] [Fintype C] in
theorem pass_pad (M : I → Matrix C B ℂ) (P : Mat B) : pass (pad M) P = pass M P := by
  simp [pass,pad,push,Fintype.sum_sum_type]

/-- `includeAt` is given by `Matrix.of fun y b => if y = (x.1,x.2,Sum.inr b) then 1 else 0`. -/
def includeAt (I B : Type) [DecidableEq I] [DecidableEq B] (x : D × E) :
    Matrix (D × E × (I ⊕ B)) B ℂ :=
  Matrix.of fun y b => if y = (x.1,x.2,Sum.inr b) then 1 else 0

theorem inclusion_iso (x : D × E) : Isometric (includeAt I B x) := by
  ext a b : 1
  simp [Matrix.mul_apply,includeAt,Matrix.one_apply,eq_comm]

/-- `root` is given by `CFC.sqrt (effect M)`. -/
def root (M : I → Matrix C B ℂ) : Mat B := CFC.sqrt (effect M)

omit [DecidableEq I] [DecidableEq C] in
theorem root_pos (M : I → Matrix C B ℂ) : (root M).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

omit [DecidableEq I] [DecidableEq C] in
theorem root_gram (M : I → Matrix C B ℂ) : (root M)ᴴ * root M = effect M := by
  rw [(root_pos M).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (effect_pos M).nonneg

omit [DecidableEq D] [DecidableEq E] [DecidableEq I] in
theorem polar (M : I → Matrix (D × E) B ℂ) (hn : Nonempty (D × E)) :
    ∃ W : Matrix (D × E × (I ⊕ B)) B ℂ, Isometric W ∧ W * root M = stack (pad M) := by
  classical
  obtain ⟨x⟩ := hn
  let V := includeAt I B x
  have hv : Vᴴ * V = 1 := inclusion_iso x
  have he : (V * root M)ᴴ * (V * root M) = (stack (pad M))ᴴ * stack (pad M) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,
      hv,Matrix.one_mul,root_gram,gram,effect_pad]
  obtain ⟨U,hu,h⟩ := equal_gram_extension _ _ he
  exact ⟨U * V,hu.compose hv,by rw [Matrix.mul_assoc,h]⟩

end Prepare
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
