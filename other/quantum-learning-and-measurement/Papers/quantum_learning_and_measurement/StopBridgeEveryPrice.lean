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

public import Papers.quantum_learning_and_measurement.StopBridgePlanRisk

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

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}


/-- `scale` is given by `Resources.score (dim D) (Risk.trimmed S n k) ε n`. -/
def scale (D : Type) [Fintype D] (n k : ℕ) (S ε : ℝ) :=
  Resources.score (dim D) (Risk.trimmed S n k) ε n

/-- `band` is given by `0 < sInf M ∧ v / 1752193 ≤ -log (sInf M) ∧ -log (sInf M) ≤ 5400 * exp 1 *
v`. -/
def band (v : ℝ) (M : Set ℝ) :=
  0 < sInf M ∧ v / 1752193 ≤ -log (sInf M) ∧ -log (sInf M) ≤ 5400 * exp 1 * v

theorem every_price (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (ha : ∀ J, A' J → ChannelFault D ε J) (hx : Standard A' ε)
    (hn : 0 < n) (hl : 0 < L) (hs : 0 ≤ S) (hh : S ≤ ((L - 1 : ℕ) : ℝ) * k)
    (hk : k ≤ Fintype.card D) (hb : k + 1 ≤ b)
    (hlo : levels A' b k L S n ⊆ M) (hhi : M ⊆ Risk.misses A' k n S) :
    band (scale D n k S ε) M := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  exact sandwich hhi (Risk.bound hx k n hs)
    (hlo (achievability ha (every_budget hn hl hs hh hk he he') hb))

theorem every_both (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (ha : ∀ J, A' J → ChannelFault D ε J) (hx : Standard A' ε)
    (hn : 0 < n) (hl : 0 < L) (hs : 0 ≤ S) (hh : S ≤ ((L - 1 : ℕ) : ℝ) * k)
    (hk : k ≤ Fintype.card D) (hb : k + 1 ≤ b) :
    band (scale D n k S ε) (levels A' b k L S n) ∧
    band (scale D n k S ε) (Risk.misses A' k n S) := by
  have hsub := subset (b := b) (k := k) (L := L) (n := n) (S := S)
    (show Physical A' from fun J h => (ha J h).1)
  exact ⟨every_price hd he he' ha hx hn hl hs hh hk hb (Set.Subset.refl _) hsub,
    every_price hd he he' ha hx hn hl hs hh hk hb hsub (Set.Subset.refl _)⟩

/-- `capacity` is given by `min (b-1) (Fintype.card D)`. -/
def capacity (D : Type) [Fintype D] (b : ℕ) := min (b-1) (Fintype.card D)

theorem every_channel (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : 0 < n) (hl : 0 < L) (hb : 0 < b) (hs : 0 ≤ S)
    (hh : S ≤ ((L - 1 : ℕ) : ℝ) * capacity D b) :
    band (scale D n (capacity D b) S ε) (levels (ChannelFault D ε) b (capacity D b) L S n) :=
  (every_both hd he he' (fun _ h => h) (Standard.channels hd he he') hn hl hs hh
    (min_le_right _ _) (by unfold capacity;omega)).1

theorem every_unitary (ho : ordinary D ε)
    (hn : 0 < n) (hl : 0 < L) (hb : 0 < b) (hs : 0 ≤ S)
    (hh : S ≤ ((L - 1 : ℕ) : ℝ) * capacity D b) :
    band (scale D n (capacity D b) S ε) (levels (UnitFault D ε) b (capacity D b) L S n) :=
  (every_both ho.1 ho.2.1 ho.2.2.1 unit_fault (Standard.gates ho) hn hl hs hh
    (min_le_right _ _) (by unfold capacity;omega)).1

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
