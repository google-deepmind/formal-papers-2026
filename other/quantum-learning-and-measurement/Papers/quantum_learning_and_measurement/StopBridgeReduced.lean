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

public import Papers.quantum_learning_and_measurement.StopBridgeReplyBound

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


/-- `Reduced` is given by `∃ U, Finitary D cap S fresh s U ∧ Reply.Agree R U`. -/
def Reduced (cap : ℕ) (S : ℝ) (fresh : Bool) (s : ℝ) (R : Reply D B n) : Prop :=
  ∃ U, Finitary D cap S fresh s U ∧ Reply.Agree R U

namespace Reduced

theorem bound (h : Reduced cap S fresh s R₁) (hp : P.PosSemidef)
    (hk : ∀ i, Channel (K i)) : ‖R₁ P K‖ ≤ (n+1:ℝ) * P.trace.re := by
  obtain ⟨_,h₁,h₂⟩ := h
  rw [h₂ _ hp _ hk]
  exact h₁.bound hp hk

theorem reset (hs : 0 ≤ s) {G : Reply D C n} (ha : weight a = 1)
    (h : Reduced cap S true S G) :
    Reduced cap S fresh s (Reply.reset (B := B) a G) := by
  obtain ⟨U,hu,he⟩ := h
  refine ⟨_,.reset hs ha hu,fun _ _ _ hk => ?_⟩
  rw [Reply.reset,Reply.reset,he _ (Finite.outer_pos a) _ hk]

theorem call {G : Reply D (D × E) n} (hn : Nonempty (D × E))
    (hc : fresh = true ∨ 2 ≤ Fintype.card B) (hk : edge B D fresh ≤ cap)
    (hw : Wᴴ * W = 1) (hg : Reduced cap S false (s - edge B D fresh) G) :
    Reduced cap S fresh s (Reply.next W G) := by
  obtain ⟨U,hu,he⟩ := hg
  refine ⟨_,.call hn hc hk hw hu,fun _ hp K hj => ?_⟩
  rw [Reply.next,Reply.next,he _ (send_psd (hj 0).1 (push_psd W hp)) (Fin.tail K) ?_]
  exact fun i => hj i.succ

theorem realized (h : Reduced cap S true S R₁) (hS : 0 ≤ S) {a : Col B} (ha : weight a = 1) :
    Realized cap S n (fun J => (R₁ (project a) (fun _ => J)).1)
      (fun J => (R₁ (project a) (fun _ => J)).2) := by
  obtain ⟨U,hu,he⟩ := h
  obtain ⟨Y,iy,L,T,hl,ht,hn,hf⟩ := hu.realized hS ha
  refine ⟨Y,iy,L,T,hl,ht,hn,fun J hj => ?_⟩
  dsimp only
  rw [he _ (Finite.outer_pos a) _ (fun _ => hj)]
  exact hf J hj

end Reduced
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
