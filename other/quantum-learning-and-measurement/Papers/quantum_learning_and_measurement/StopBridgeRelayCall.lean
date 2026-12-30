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

public import Papers.quantum_learning_and_measurement.StopBridgeRelaySplit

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


theorem Tree.nonempty (h : Tree D cap fresh s F) (hn : Nonempty B) : Nonempty Y := by
  by_contra! he
  have ht := h.valid.trace _ (unitary_channel (1:Mat D) (by simp)) 1
  simp [eq_comm,Fintype.card_ne_zero] at ht

theorem Relay.call {G : Reply D (D × E) n} (hn : Nonempty (D × E))
    (hc : fresh = true ∨ 2 ≤ Fintype.card B) (hk : edge B D fresh ≤ cap)
    (hw : Wᴴ * W = 1) (hg : Relay cap S false (s - edge B D fresh) G) :
    Relay cap S fresh s (Reply.next W G) := by
  obtain ⟨Y,iY,F,Z,iZ,H,T,hf,hh,ht,hb,he⟩ := hg
  refine ⟨Y,iY,Flow.next W F,Z,iZ,H,T,.call (hf.nonempty hn) hc hk hw hf,hh,ht,?_,?_⟩
  · intro y i
    change F.length y + 1 + (H y).length i ≤ n + 1
    rw [Nat.add_right_comm]
    exact Nat.succ_le_succ (hb _ _)
  intro J hj P
  let Q := send J (push W P)
  have hmass : ∑ y, F.output J Q y = P.trace.re := by
    unfold Q
    rw [hf.valid.trace _ hj,send_trace hj,push_trace hw]
  constructor
  · change (G Q (fun _ => J)).1 + P.trace.re * 0 = _
    rw [mul_zero,add_zero]
    exact (he J hj _).1
  · change (G Q (fun _ => J)).2 + P.trace.re * 1 =
      ∑ y, F.output J Q y * ((↑(F.length y + 1) : ℝ) + costOn (H y) J)
    rw [mul_one,(he J hj Q).2,← hmass,← sum_add_distrib]
    exact sum_congr rfl fun y _ => by push_cast;ring

theorem Finitary.relay (h : Finitary D cap S fresh s R₁) (hS : 0 ≤ S) :
    Relay cap S fresh s R₁ := by
  induction h with
  | finish hs hp => exact .finish hS hs hp
  | reset hs ha _ ih => exact .reset hs ha ih
  | split hs hv _ ih => exact .split hs hv ih
  | call hn hc hk hw _ ih => exact .call hn hc hk hw ih

theorem Finitary.realized (h : Finitary D cap S true S R₁) (hS : 0 ≤ S)
    {a : Col B} (ha : weight a = 1) :
    Realized cap S n (fun J => (R₁ (project a) (fun _ => J)).1)
      (fun J => (R₁ (project a) (fun _ => J)).2) := (h.relay hS).realized ha

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
