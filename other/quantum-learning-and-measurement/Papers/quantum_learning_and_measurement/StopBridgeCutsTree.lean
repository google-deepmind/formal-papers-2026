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

public import Papers.quantum_learning_and_measurement.StopBridgeFlowRecursion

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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
variable {F : Flow D B Y} {S' : ℝ} {fresh : Bool} {cap : ℕ}

/-- `edge` is given by `if fresh then 0 else min (Fintype.card B - 1) (Fintype.card D)`. -/
def edge (B D : Type) [Fintype B] [Fintype D] (fresh : Bool) : ℕ :=
  if fresh then 0 else min (Fintype.card B - 1) (Fintype.card D)

/-- Tree in the companion construction. -/
inductive Tree (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) :
    {B Y : Type} → [Fintype B] → [DecidableEq B] → [Fintype Y] →
    Bool → ℝ → Flow D B Y → Prop
  | read {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y]
      {M : Matrix Y B ℂ} {fresh : Bool} {s : ℝ} (hs : 0 ≤ s) (hm : Mᴴ * M = 1) :
      Tree D cap fresh s (Flow.read D M)
  | branch {B I : Type} [Fintype B] [DecidableEq B] [Fintype I]
      {L Y : I → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] [∀ i, Fintype (Y i)]
      {R : ∀ i, Matrix (L i) B ℂ} {G : ∀ i, Flow D (L i) (Y i)}
      {fresh : Bool} {s : ℝ} (hs : 0 ≤ s) (hr : Complete R)
      (hg : ∀ i, Tree D cap fresh s (G i)) :
      Tree D cap fresh s (Flow.branch R G)
  | call {B E Y : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
      [Fintype Y] {W : Matrix (D × E) B ℂ} {G : Flow D (D × E) Y}
      {fresh : Bool} {s : ℝ} (hn : Nonempty Y)
      (hc : fresh = true ∨ 2 ≤ Fintype.card B) (hk : edge B D fresh ≤ cap)
      (hw : Wᴴ * W = 1) (hg : Tree D cap false (s - edge B D fresh) G) :
      Tree D cap fresh s (Flow.next W G)

namespace Tree

variable (h : Tree D cap fresh S F)
include h

theorem valid : F.Valid := by
  induction h with
  | read _ hm => exact Flow.valid_read D hm
  | branch _ hr _ ih => exact Flow.valid_branch hr ih
  | call _ _ _ hw _ ih => exact Flow.valid_next hw ih

theorem nonneg : 0 ≤ S := by
  induction h with
  | read hs _ => exact hs
  | branch hs _ _ _ => exact hs
  | call _ _ _ _ _ ih => exact le_trans (by positivity) (sub_nonneg.mp ih)

theorem mono (hs : S ≤ S') : Tree D cap fresh S' F := by
  induction h generalizing S' with
  | read h hm => exact .read (h.trans hs) hm
  | branch h hr _ ih => exact .branch (h.trans hs) hr (fun i => ih i hs)
  | call hn hc hk hw _ ih =>
    exact .call hn hc hk hw (ih (sub_le_sub hs le_rfl))

end Tree
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
