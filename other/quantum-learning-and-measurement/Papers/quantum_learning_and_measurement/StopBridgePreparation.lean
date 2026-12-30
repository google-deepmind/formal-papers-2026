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

public import Papers.quantum_learning_and_measurement.StopBridgePrepareRecover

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


theorem Finitary.nonnegative (h : Finitary D cap S fresh s R₁) : 0 ≤ s := by
  induction h with
  | finish hs _ => exact hs
  | reset hs _ _ _ => exact hs
  | split hs _ _ _ => exact hs
  | call _ _ _ _ _ ih => exact le_trans (by positivity) (sub_nonneg.mp ih)

namespace Prepare

/-- `Works` is given by `∃ F : Reply D B n, Finitary D cap S fresh s F ∧ ∀ P, P.PosSemidef → ∀ K,
(∀ i, Channel (K i)) → F (push (root M) P) K = G (pass M P) K`. -/
def Works (cap : ℕ) (S : ℝ) (fresh : Bool) (s : ℝ)
    (M : I → Matrix C B ℂ) (G : Reply D C n) :=
  ∃ F : Reply D B n, Finitary D cap S fresh s F ∧
    ∀ P, P.PosSemidef → ∀ K, (∀ i, Channel (K i)) → F (push (root M) P) K = G (pass M P) K

omit [DecidableEq C] in
theorem Works.finish (hs : 0 ≤ s) (hp : p ∈ Set.Icc (0 : ℝ) 1) (M : I → Matrix C B ℂ) :
    Works cap S fresh s M (Reply.finish (D := D) (n := n) p) := by
  refine ⟨_,.finish hs hp,fun P _ K _ => ?_⟩
  rw [Reply.finish,Reply.finish,root_trace]

omit [DecidableEq C] in
theorem Works.reset (hs : 0 ≤ s) (M : I → Matrix C B ℂ) {a : Col E} (ha : weight a = 1)
    {G : Reply D E n} (h : Reduced cap S true S G) :
    Works cap S fresh s M (Reply.reset a G) := by
  obtain ⟨U,hu,he⟩ := h
  refine ⟨_,.reset hs ha hu,fun P _ K hk => ?_⟩
  rw [Reply.reset,Reply.reset,root_trace,he _ (Finite.outer_pos a) _ hk]

theorem Works.call [Nonempty B] (M : I → Matrix (D × E) B ℂ)
    {G : Reply D (D × E) n} (hn : Nonempty (D × E))
    (hc : fresh = true ∨ 2 ≤ Fintype.card B) (hk : edge B D fresh ≤ cap)
    (hg : Reduced cap S false (s - edge B D fresh) G) :
    Works cap S fresh s M (Reply.next 1 G) := by
  classical
  obtain ⟨U,hu,he⟩ := hg
  obtain ⟨W,hw,hc',hr⟩ := purify M hn
  obtain ⟨⟨d,e⟩⟩ := hn
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨_,.call (W := W) ⟨d,e,Sum.inr b⟩ hc hk hw
    (.split hu.nonnegative hc' (fun _ => hu)),fun P hp K hj => ?_⟩
  rw [Reply.next,Reply.next,collect hu.form,hr,root_trace,
    show push (1 : Mat (D × E)) (pass M P) = pass M P by simp [push]]
  rw [he _ (send_psd (hj 0).1 (pass_pos M hp)) (Fin.tail K) (fun i => hj i.succ)]

end Prepare
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
