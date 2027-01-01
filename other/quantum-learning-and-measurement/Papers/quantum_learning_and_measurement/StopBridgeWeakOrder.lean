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

public import Papers.quantum_learning_and_measurement.StopBridgeWeakUpper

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

variable {perfect : Bool}

namespace Weak


/-- `counts` is given by `{c : ℝ | ∃ n b L S, width b ∧ 0 < b ∧ 0 < L ∧ miss (dim D) ∈ levels A b
(capacity D b) L S n ∧ (n:ℝ) ≤ c}`. -/
def counts (A : Mat (D × D) → Prop) (width : ℕ → Prop) :=
  {c : ℝ | ∃ n b L S, width b ∧ 0 < b ∧ 0 < L ∧
    miss (dim D) ∈ levels A b (capacity D b) L S n ∧ (n:ℝ) ≤ c}

/-- `broad` is given by `counts A (fun _ => True)`. -/
def broad (A : Mat (D × D) → Prop) := counts A (fun _ => True)

/-- `small` is given by `counts A (fun b => b ≤ 2)`. -/
def small (A : Mat (D × D) → Prop) := counts A (fun b => b ≤ 2)

/-- `range` is given by `M.Nonempty ∧ 1/x ≤ C * sInf M ∧ sInf M ≤ 1752194 / x`. -/
def range (x C : ℝ) (M : Set ℝ) :=
  M.Nonempty ∧ 1/x ≤ C * sInf M ∧ sInf M ≤ 1752194 / x

theorem range_of (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1)
    (hu : (amount ε : ℝ) ∈ M) (hl : ∀ x ∈ M, 1 / ε ≤ c * x) : range ε c M := by
  have hh : ∀ x ∈ M, (1/ε)/c ≤ x := fun x hx => (div_le_iff₀' hc).mpr (hl x hx)
  exact ⟨⟨_,hu⟩,(div_le_iff₀' hc).mp (le_csInf ⟨_,hu⟩ hh),
    (csInf_le ⟨_,fun _ => hh _⟩ hu).trans (bounds he he').2.2⟩

theorem broad_order (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J) :
    range ε Resources.constant (broad A') := by
  have hd := hs.size
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  apply range_of Resources.constant_pos hs.range hs.upper
  · refine ⟨amount ε,Fintype.card D+1,amount ε,Coin.full D (amount ε),trivial,by omega,
      (bounds hs.range hs.upper).1,?_,le_rfl⟩
    simpa only [capacity,Nat.add_sub_cancel,min_self] using unrestricted ha hs.range hs.upper
  rintro x ⟨n,b,L,S,_,_,_,h,hx⟩
  exact (necessary hs (subset (fun J hJ => (ha J hJ).1) h)).trans
    (mul_le_mul_of_nonneg_left hx Resources.constant_pos.le)

theorem qubit_order (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hd : 1 / ε ^ 2 ≤ dim D) : range (ε^2) (2*Resources.constant) (small A') := by
  have h₀ := hs.size
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hc : 0 < 2 * Resources.constant := mul_pos (by norm_num) Resources.constant_pos
  have he := hs.range
  have he' := hs.upper
  apply range_of hc (sq_pos_of_pos he) (by nlinarith)
  · refine ⟨amount (ε^2),2,1,0,le_rfl,by decide,Nat.one_pos,⟨0,?_⟩,le_rfl⟩
    rw [show capacity D 2 = 1 by unfold capacity;omega]
    exact qubit ha he he'
  rintro x ⟨n,b,L,S,hb,_,_,h,hx⟩
  have hk : capacity D b ≤ 1 := by unfold capacity; omega
  exact (qubit_necessary hs (subset (fun J hJ => (ha J hJ).1) h) hk hd).trans
    (mul_le_mul_of_nonneg_left hx hc.le)

theorem distinction (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hg : 1 / ε ^ 2 ≤ dim D) :
    range ε Resources.constant (broad (ChannelFault D ε)) ∧
      range (ε^2) (2*Resources.constant) (small (ChannelFault D ε)) :=
  ⟨broad_order (Standard.channels hd he he') (fun _ h => h),
    qubit_order (Standard.channels hd he he') (fun _ h => h) hg⟩

end Weak
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
