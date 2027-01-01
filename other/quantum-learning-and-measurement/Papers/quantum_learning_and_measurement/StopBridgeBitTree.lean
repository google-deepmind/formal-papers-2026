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

public import Papers.quantum_learning_and_measurement.StopBridgeBitFactor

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
variable {A' : Mat (D × D) → Prop} {p : ℝ}
namespace Bits
variable {b d L j : ℕ} {Q : ℝ}

/-- `fee` is given by `if fresh then 0 else bits (Fintype.card B)`. -/
def fee (B : Type) [Fintype B] (fresh : Bool) := if fresh then 0 else bits (Fintype.card B)

theorem split_budget (cap : ℕ) (Q c : ℝ) :
    budget cap (Q-c) = budget cap Q - budget cap c := by
  rw [budget,budget,budget,sub_div,mul_sub]

omit [DecidableEq B] [DecidableEq D] in
theorem edge_fee {fresh : Bool} (hk : 0 < cap) (hb : edge B D fresh ≤ cap) :
    (edge B D fresh : ℝ) ≤ budget cap (fee B fresh) := by
  cases fresh with
  | true => simp [fee,budget,edge]
  | false => exact one (d:=Fintype.card D) (b:=Fintype.card B) hk hb

/-- Paid in the companion construction. -/
inductive Paid (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) :
    {B Y : Type} → [Fintype B] → [DecidableEq B] → [Fintype Y] →
    Bool → ℝ → Flow D B Y → Prop
  | read {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y]
      {M : Matrix Y B ℂ} {fresh : Bool} {s : ℝ} (hs : 0 ≤ s) (hm : Mᴴ * M = 1) :
      Paid D cap fresh s (Flow.read D M)
  | branch {B I : Type} [Fintype B] [DecidableEq B] [Fintype I]
      {L Y : I → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] [∀ i, Fintype (Y i)]
      {R : ∀ i, Matrix (L i) B ℂ} {G : ∀ i, Flow D (L i) (Y i)}
      {fresh : Bool} {s : ℝ} (hs : 0 ≤ s) (hr : Complete R)
      (hg : ∀ i, Paid D cap fresh s (G i)) :
      Paid D cap fresh s (Flow.branch R G)
  | call {B E Y : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
      [Fintype Y] {W : Matrix (D × E) B ℂ} {G : Flow D (D × E) Y}
      {fresh : Bool} {s : ℝ} (hn : Nonempty Y)
      (hc : fresh = true ∨ 2 ≤ Fintype.card B) (hk : edge B D fresh ≤ cap)
      (hw : Wᴴ * W = 1) (hg : Paid D cap false (s - fee B fresh) G) :
      Paid D cap fresh s (Flow.next W G)

theorem Paid.tree {fresh : Bool} (h : Paid D cap fresh Q F) (hk : 0 < cap) :
    Tree D cap fresh (budget cap Q) F := by
  induction h with
  | read hs hm => exact .read (budget_nonneg _ hs) hm
  | branch hs hr _ ih => exact .branch (budget_nonneg _ hs) hr ih
  | call hn hc hb hw _ ih =>
    refine .call hn hc hb hw (ih.mono ?_)
    rw [split_budget]
    exact sub_le_sub_left (edge_fee hk hb) _

theorem Paid.bounded (h : Paid D cap true Q F) (hk : 0 < cap) (hl : ∀ y, F.length y ≤ L) :
    Tree D cap true (total cap L Q) F := by
  rw [total_eq]
  exact (h.tree hk).budget hl

end Bits
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
