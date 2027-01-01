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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteClosed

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Machine
open Sequential
variable {X₁ : Type} [Fintype X₁] {B₁ : Register} {C₁ : X₁ → Register}
  {V₁ : ∀ x : X₁, Matrix (C₁ x).X B₁.X ℂ}

variable {H₀ H₁ : Type} {r₁ : Meter} {slots₀ : H₀ → Meter} {g₁ : Gate D H₀ r₁ slots₀}
  {M₀ : Graph D} {h₀ : M₀.H} {V₀ : Value D}


variable {U : Deck D B} {U₁ : Deck D (D × E)} {U₂ : ∀ i, Deck D (L' i)}
  {v₃ : ∀ i, Response D (L' i)} {P₃ : Response D (D × E)}
variable {k t : ℕ} {l : Loop.Limit} {G₁ : X₁ → Graph D}

namespace Rigid


/-- Fixed in the companion construction. -/
inductive Fixed (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) :
    {B Y : Type} → [Fintype B] → [DecidableEq B] → [Fintype Y] →
    Bool → ℝ → Flow D B Y → Prop
  | read {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y]
      {M : Matrix Y B ℂ} {fresh : Bool} {s : ℝ} (hs : 0 ≤ s) (hm : Mᴴ * M = 1) :
      Fixed D cap fresh s (Flow.read D M)
  | branch {B I : Type} [Fintype B] [DecidableEq B] [Fintype I]
      {L Y : I → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] [∀ i, Fintype (Y i)]
      {R : ∀ i, Matrix (L i) B ℂ} {G : ∀ i, Flow D (L i) (Y i)}
      {fresh : Bool} {s : ℝ} (hs : 0 ≤ s) (hr : Complete R)
      (hg : ∀ i, Fixed D cap fresh s (G i)) :
      Fixed D cap fresh s (Flow.branch R G)
  | call {B E Y : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
      [Fintype Y] {W : Matrix (D × E) B ℂ} {G : Flow D (D × E) Y}
      {fresh : Bool} {s : ℝ} (hn : Nonempty Y)
      (hc : fresh = true ∨ 2 ≤ Fintype.card B) (hk : edge B D fresh ≤ cap)
      (hp : fresh = true ∨ Fintype.card B = cap+1)
      (hw : Wᴴ * W = 1) (hg : Fixed D cap false (s - edge B D fresh) G) :
      Fixed D cap fresh s (Flow.next W G)

theorem Fixed.tree (h : Fixed D cap fresh S F) : Tree D cap fresh S F := by
  induction h with
  | read hs hm => exact .read hs hm
  | branch hs hv _ ih => exact .branch hs hv ih
  | call hn hc hk _ hw _ ih => exact .call hn hc hk hw ih

theorem Fixed.mono (h : Fixed D cap fresh S F) (hs : S ≤ s) : Fixed D cap fresh s F := by
  induction h generalizing s with
  | read h hm => exact .read (h.trans hs) hm
  | branch h hr _ ih => exact .branch (h.trans hs) hr (fun i => ih i hs)
  | call hn hc hk hp hw _ ih =>
    exact .call hn hc hk hp hw (ih (sub_le_sub hs le_rfl))

/-- Protocol in the companion construction. -/
inductive Protocol (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) :
    {Y : Type} → [Fintype Y] → Run D Y → Prop
  | start {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y]
      {F : Flow D B Y} {a : Col B} (hf : Fixed D cap true S F) (ha : weight a = 1) :
      Protocol D cap S (Run.start F a)
  | join {Y : Type} [Fintype Y] {Z : Y → Type} [∀ y, Fintype (Z y)]
      {L : Run D Y} {G : ∀ y, Run D (Z y)} (h : Protocol D cap S L)
      (hg : ∀ y, Protocol D cap S (G y)) :
      Protocol D cap S (L.thenDo G)

theorem Protocol.adaptive (h : Protocol D cap S L) : Adaptive D cap S L := by
  induction h with
  | start hf ha => exact .start hf.tree ha
  | join _ _ ih ig => exact .join ih ig

end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
