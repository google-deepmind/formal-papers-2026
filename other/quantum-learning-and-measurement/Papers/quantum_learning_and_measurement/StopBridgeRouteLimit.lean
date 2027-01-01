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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteConverse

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




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}


/-- Fields of `Limit` for the companion construction: `width`, `lifetime`, `logarithmic`,
`amount`. -/
structure Limit where
  /-- `Limit.width` has type `ℕ`. -/
  width : ℕ
  /-- `Limit.lifetime` has type `ℕ`. -/
  lifetime : ℕ
  /-- `Limit.logarithmic` has type `Bool`. -/
  logarithmic : Bool
  /-- `Limit.amount` has type `ℝ`. -/
  amount : ℝ

namespace Limit

/-- `Valid` is given by `0 < l.width ∧ 0 < l.lifetime ∧ 0 ≤ l.amount`. -/
def Valid (l : Limit) := 0 < l.width ∧ 0 < l.lifetime ∧ 0 ≤ l.amount

/-- `size` is given by `Build.capacity D l.width`. -/
def size (l : Limit) (D : Type) [Fintype D] := Build.capacity D l.width

/-- `room` is given by `if l.logarithmic then Bits.total (l.size D) l.lifetime l.amount else
Campaign.allowance D l.width l.lifetime l.amount`. -/
def room (l : Limit) (D : Type) [Fintype D] :=
  if l.logarithmic then Bits.total (l.size D) l.lifetime l.amount
  else Campaign.allowance D l.width l.lifetime l.amount

/-- `charge` is given by `if l.logarithmic then Bits.bits else level D`. -/
def charge (l : Limit) (D : Type) [Fintype D] :=
  if l.logarithmic then Bits.bits else level D

/-- `Fits` is given by `p.length ≤ l.lifetime ∧ (∀ i ∈ p, i ≤ l.width) ∧ spend (l.charge D) p ≤
l.amount`. -/
def Fits (l : Limit) (D : Type) [Fintype D] (p : List ℕ) :=
  p.length ≤ l.lifetime ∧ (∀ i ∈ p, i ≤ l.width) ∧ spend (l.charge D) p ≤ l.amount

variable {l : Limit}

omit [DecidableEq D] in
theorem capacity (l : Limit) (D : Type) [Fintype D] : l.size D ≤ Fintype.card D :=
  min_le_right _ _

theorem Valid.width (hv : l.Valid) (D : Type) [Fintype D] : l.size D + 1 ≤ l.width := by
  have hp := hv.1
  unfold size Build.capacity
  omega

theorem Valid.nonneg (hv : l.Valid) (D : Type) [Fintype D] : 0 ≤ l.room D := by
  unfold room Campaign.allowance
  split
  · exact Bits.total_nonneg _ _ hv.2.2
  exact le_min hv.2.2 (by positivity)

theorem room_le (l : Limit) (D : Type) [Fintype D] :
    l.room D ≤ ((l.lifetime-1:ℕ):ℝ) * l.size D := by
  unfold room
  split
  · exact Build.total_le _ _ _
  exact min_le_right _ _

omit [DecidableEq D] in
theorem Fits.limit (ha : l.Fits D cuts) (j : ℕ) (hj : j ∈ cuts) :
    Bits.levels (Fintype.card D) j ≤ l.size D := by
  have := ha.2.1 j hj
  unfold Bits.levels size Build.capacity
  omega

end Limit

/-- `Experiment.Respects` is given by `∀ h, U.loop.Live U.root h → U.loop.fresh h = true → ∀ cuts,
U.loop.Stretch h cuts → l.Fits D cuts`. -/
def Experiment.Respects (U : Experiment D H) (l : Limit) :=
  ∀ h, U.loop.Live U.root h → U.loop.fresh h = true →
    ∀ cuts, U.loop.Stretch h cuts → l.Fits D cuts

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
