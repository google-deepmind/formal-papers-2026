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

public import Papers.quantum_learning_and_measurement.StopBridgeRelay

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


namespace Relay

theorem discard (hs : 0 ≤ s) {A C : Mat (D × D) → ℝ}
    (h : Realized cap S n A C)
    (he : ∀ J, Channel J → ∀ P, R₁ P (fun _ => J) = P.trace.re • (A J, C J)) :
    Relay cap S fresh s R₁ := by
  obtain ⟨Y,hY,L,T,hl,ht,hn,hh⟩ := h
  let F := Flow.read D (1:Mat B)
  have hf : Tree D cap fresh s F := .read hs (by simp)
  refine ⟨B,inferInstance,F,fun _ => Y,fun _ => hY,fun _ => L,fun _ => T,
    hf,fun _ => hl,fun _ => ht,fun _ i => by simpa [F,Flow.read] using hn i,?_⟩
  intro J hj P
  rw [he J hj P,← (hh J hj).1,← (hh J hj).2]
  have h₀ (y : B) : F.length y = 0 := rfl
  simp only [h₀,Nat.cast_zero,zero_add,← Finset.sum_mul,hf.valid.trace _ hj,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,and_self]

theorem reset (hs : 0 ≤ s) {G : Reply D C n} (ha : weight a = 1)
    (h : Relay cap S true S G) :
    Relay cap S fresh s (Reply.reset (B := B) a G) :=
  discard hs (h.realized ha) (fun _ _ _ => rfl)

theorem trivial_run (hS : 0 ≤ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Realized (D := D) cap S n (fun _ => p) (fun _ => 0) := by
  let F := Flow.read D (1 : Mat Unit)
  let a : Col Unit := 1
  have ha : weight a = 1 := by simp [weight,pair,a]
  have hl : Adaptive D cap S (Run.start F a) := .start (.read hS (by simp)) ha
  refine ⟨Unit,inferInstance,Run.start F a,fun _ => p,hl,fun _ => hp,fun _ => Nat.zero_le _,?_⟩
  intro J hj
  constructor
  · rw [accept,← Finset.sum_mul,(hl.valid.law _ hj).total,one_mul]
  · simp [costOn,Run.start,F,Flow.read]

theorem finish (hS : 0 ≤ S) (hs : 0 ≤ s) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Relay cap S fresh s (Reply.finish (D := D) (B := B) (n := n) p) :=
  discard hs (trivial_run hS hp) (fun _ _ _ => rfl)

end Relay
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
