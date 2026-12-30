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

public import Papers.quantum_learning_and_measurement.StopBridgeReplyMeas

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


theorem Reply.Recorded.sample [IsFiniteMeasure μ] (hm : Recorded μ N₀ G₀)
    (hg : ∀ᵐ x ∂μ, good x) (hi : Integrable (fun x => effect (N₀ x)) μ)
    (he : (∫ x, effect (N₀ x) ∂μ) = 1)
    (hf : ∀ x, good x → Reduced cap S fresh s (G₀ x)) :
    ∃ (I : Type) (_ : Fintype I) (b : I → Ω) (w : I → ℝ), (∀ i, good (b i)) ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i • effect (N₀ (b i)) = 1) ∧
      ∀ P, P.PosSemidef → ∀ K, (∀ i, Channel (K i)) →
        (∑ i, w i • G₀ (b i) (pass (N₀ (b i)) P) K) = average μ N₀ G₀ P K := by
  let U := {P : Mat B // P.PosSemidef} × {K : Fin n → Mat (D × D) // ∀ i, Channel (K i)}
  let A : U → Mat B := fun t => t.1.val
  let C : U → Fin n → Mat (D × D) := fun t => t.2.val
  let G : U → Ω → ℝ × ℝ := fun t x => G₀ x (pass (N₀ x) (A t)) (C t)
  have hG (t : U) : Integrable (G t) μ :=
    hm.integrable hg hi hf t.1.property t.2.property
  have h (x : Ω) (hx : good x) : ∃ F : Reply D B n, Form F ∧ ∀ t, F (A t) (C t) = G t x := by
    obtain ⟨R,hr,ha⟩ := hf x hx
    exact ⟨_,precompose hr.form (N₀ x),fun t => (ha _
      (pass_pos (N₀ x) t.1.property) _ t.2.property).symm⟩
  obtain ⟨I,ii,b,w,hb,hw,h₁,h₂⟩ := cubature (input := A) (slots := C) hg hi hG h
  exact ⟨I,ii,b,w,hb,hw,h₁.trans he,fun P hp K hk => h₂ (⟨P,hp⟩,⟨K,hk⟩)⟩

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
