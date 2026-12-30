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

public import Papers.quantum_learning_and_measurement.StopBridgeLinSend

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


/-- Abbreviation for `Mat B → (Fin n → Mat (D × D)) → ℝ × ℝ`. -/
abbrev Reply (D B : Type) (n : ℕ) := Mat B → (Fin n → Mat (D × D)) → ℝ × ℝ

namespace Reply

/-- `finish` is given by `fun P _ => P.trace.re • (p, (0 : ℝ))`. -/
def finish (p : ℝ) : Reply D B n := fun P _ => P.trace.re • (p, (0 : ℝ))

/-- `reset` is given by `fun P K => P.trace.re • G (project a) K`. -/
def reset (a : Col C) (G : Reply D C n) : Reply D B n :=
  fun P K => P.trace.re • G (project a) K

/-- `split` is given by `fun P K => ∑ i, G i (push (V i) P) K`. -/
def split (V : ∀ i, Matrix (L' i) B ℂ) (G : ∀ i, Reply D (L' i) n) : Reply D B n :=
  fun P K => ∑ i, G i (push (V i) P) K

/-- `next` is given by `fun P K => G (send (K 0) (push W P)) (Fin.tail K) + P.trace.re • ((0,1) :
ℝ × ℝ)`. -/
def next (W : Matrix (D × E) B ℂ) (G : Reply D (D × E) n) : Reply D B (n+1) :=
  fun P K => G (send (K 0) (push W P)) (Fin.tail K) + P.trace.re • ((0,1) : ℝ × ℝ)

/-- `Agree` is given by `∀ P, P.PosSemidef → ∀ K, (∀ i, Channel (K i)) → R₁ P K = R₂ P K`. -/
def Agree (R₁ R₂ : Reply D B n) :=
  ∀ P, P.PosSemidef → ∀ K, (∀ i, Channel (K i)) → R₁ P K = R₂ P K

omit [DecidableEq B] in
theorem linear_weight (v : ℝ × ℝ) : IsLinearMap ℝ (fun P : Mat B => P.trace.re • v) := by
  constructor
  · intro P Q
    simp [add_smul]
  · intro r P
    simp [mul_smul]

omit [DecidableEq B] [DecidableEq D] [Fintype D] in
theorem form_finish (p : ℝ) : Form (finish (D := D) (B := B) (n := n) p) :=
  ⟨fun _ => linear_weight _,fun _ => Multi.const _⟩

omit [DecidableEq B] [DecidableEq D] [Fintype D] [DecidableEq C] [Fintype C] in
theorem form_reset (a : Col C) {G : Reply D C n} (hg : Form G) :
    Form (reset (B := B) a G) := by
  refine ⟨fun _ => linear_weight _,fun P => (hg.multi (project a)).post
    (g := fun v => P.trace.re • v) ?_⟩
  exact ⟨fun _ _ => smul_add _ _ _,fun _ _ => smul_comm _ _ _⟩

omit [DecidableEq B] [DecidableEq D] [Fintype D]
    [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)] in
theorem form_split (V : ∀ i, Matrix (L' i) B ℂ) {G : ∀ i, Reply D (L' i) n}
    (hg : ∀ i, Form (G i)) : Form (split V G) :=
  ⟨fun K => total (F := fun i P => G i (push (V i) P) K)
    (fun i => compose ((hg i).linear K) (linear_push (V i))),
    fun P => Multi.sum (F := fun i => G i (push (V i) P))
      (fun i => (hg i).multi _)⟩

omit [DecidableEq B] [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem form_next (W : Matrix (D × E) B ℂ) {G : Reply D (D × E) n}
    (hg : Form G) : Form (next W G) := by
  refine ⟨fun K => combine (compose (hg.linear (Fin.tail K))
    (compose (linear_send (K 0)) (linear_push W))) (linear_weight _),fun P => ?_⟩
  apply Multi.add _ (Multi.const (P.trace.re • ((0,1) : ℝ × ℝ)))
  rw [Multi]
  simp only [Fin.cons_zero,Fin.tail_cons]
  exact ⟨fun K => Flat.ofLinear (compose (hg.linear K) (linear_choi _)),fun J => hg.multi _⟩

end Reply
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
