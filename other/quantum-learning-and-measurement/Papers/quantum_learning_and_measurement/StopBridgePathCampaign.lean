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

public import Papers.quantum_learning_and_measurement.StopBridgePathValue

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

variable {j : Fin (n + 1)}

namespace Graph


open Loop

theorem halt (M : Graph D) (hm : M.Good k S) (h : M.H)
    (P : Mat (M.slots h).cell.X) (hp : P.PosSemidef) (ht : P.trace = 1)
    (he : M.process.Ends h n) :
    Tendsto (done (M.process.logbook h P (choiOp 1))) atTop (𝓝 1) := by
  let J := choiOp (1:Mat D)
  have hc : Coherent (M.process.logbook h P J) :=
    (legal hm).coherent M.measured hp ht (unitary_channel _ (by simp))
  have hh : done (M.process.logbook h P J) n = 1 := by
    have ha := (hc.next n).2.2
    rw [← he.matching P J] at ha
    exact add_left_cancel ha
  exact tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hn =>
    (hc.stable hh hn).1.symm

/-- `bounded` in the companion construction. -/
def bounded (M : Graph D) (hm : M.Good k S) (h : M.H)
    (hf : (M.slots h).fresh = true) (hs : (M.slots h).credit ≤ S)
    (P : Mat (M.slots h).cell.X) (hp : P.PosSemidef) (ht : P.trace = 1)
    (n : ℕ) : Campaign D (M.timer n).H k S where
  loop := (M.timer n).process
  legal := legal (hm.timer n)
  measured := (M.timer n).measured
  root := (Fin.last n,h)
  fresh := hf
  credit := hs
  initial := P
  positive := hp
  unit := ht
  halt := (M.timer n).halt (hm.timer n) (Fin.last n,h) P hp ht (M.timer_ends (Fin.last n) h)

theorem bounded_path (M : Graph D) (hm : M.Good k S) (h : M.H)
    (hf : (M.slots h).fresh = true) (hs : (M.slots h).credit ≤ S)
    (P : Mat (M.slots h).cell.X) (hp : P.PosSemidef) (ht : P.trace = 1) (n : ℕ) :
    (M.bounded hm h hf hs P hp ht n).raw.By n :=
  M.timer_ends (Fin.last n) h

theorem bounded_value (M : Graph D) (hm : M.Good k S) (h : M.H)
    (hf : (M.slots h).fresh = true) (hs : (M.slots h).credit ≤ S)
    (P : Mat (M.slots h).cell.X) (hp : P.PosSemidef) (ht : P.trace = 1) (n : ℕ)
    (J : Mat (D × D)) :
    (M.bounded hm h hf hs P hp ht n).stream.book J n true = M.eval n h P J true :=
  M.timer_last n h P J

end Graph
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
