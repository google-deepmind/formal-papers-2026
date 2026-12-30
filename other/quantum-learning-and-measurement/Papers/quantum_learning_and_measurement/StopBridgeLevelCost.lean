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

public import Papers.quantum_learning_and_measurement.StopBridgeEveryBit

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


theorem possible (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hl : 0 < L) (hk : k ≤ Fintype.card D) (hb : k + 1 ≤ b)
    (hS : 0 ≤ S) (hL : S ≤ ((L - 1 : ℕ) : ℝ) * k) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 1752195 * (Resources.cost (dim D) S ε * log (1/η)) ∧
      η ∈ levels A' b k L S n := by
  have hd := hs.size
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨n,hn,hb',P,hP,hp,hh⟩ := lifetime_upper hd hs.range hs.upper hS hL hl hk hη hη'
  exact ⟨n,hn,hb',_,P,(compile hP).raise hb le_rfl le_rfl le_rfl le_rfl,hp,
    fun J hj => hh _ (ha J hj).1 (ha J hj).2⟩

theorem possible_bits (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hl : 0 < L) (hk : k ≤ Fintype.card D) (hb : k + 1 ≤ b)
    (hk₀ : 0 < k) (hq : 0 ≤ Q) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 1752195 * (Resources.cost (dim D) (total k L Q) ε * log (1/η)) ∧
      η ∈ prices A' b k L (total k L Q) Q n := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (hk₀.trans_le hk)
  obtain ⟨n,hn,hb',P,hP,hp,hh⟩ := lifetime_upper hs.size hs.range hs.upper
    (total_nonneg k L hq) (total_le _ _ _) hl hk hη hη'
  exact ⟨n,hn,hb',P,(compile_total hk₀ hq hP).raise hb le_rfl le_rfl le_rfl le_rfl,
    hp,fun J hj => hh _ (ha J hj).1 (ha J hj).2⟩

/-- `demand` is given by `if perfect then p = 1 else 1-η ≤ p`. -/
def demand (perfect : Bool) (p η : ℝ) := if perfect then p = 1 else 1-η ≤ p

/-- `allowed` is given by `0 < η ∧ η ≤ if perfect then 1/2 else 1/3`. -/
def allowed (perfect : Bool) (η : ℝ) := 0 < η ∧ η ≤ if perfect then 1/2 else 1/3

variable {perfect : Bool}

theorem allowed.complete (hr : allowed perfect η) : demand perfect 1 η := by
  cases perfect <;> simp [demand,hr.1.le]

theorem allowed.half (hr : allowed perfect η) : η ≤ 1/2 := by
  exact hr.2.trans (by cases perfect <;> norm_num)

theorem allowed.reliable (hr : allowed perfect η) (hp : demand perfect p η) : reliable p η := by
  cases perfect with
  | true => exact Or.inl ⟨hp,hr.1,lt_of_le_of_lt hr.half (by norm_num)⟩
  | false => exact Or.inr ⟨hp,hr.1,hr.2⟩

/-- `costs` is given by `{c : ℝ | ∃ (Y : Type) (_ : Fintype Y) (U : Run D Y) (T : Y → ℝ), Schedule
D b k L S Q U ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ demand perfect (accept U.target T) η ∧ Responds U T
A η ∧ U.cost ≤ c}`. -/
def costs (perfect : Bool) (A : Mat (D × D) → Prop) (b k L : ℕ) (S Q η : ℝ) :=
  {c : ℝ | ∃ (Y : Type) (_ : Fintype Y) (U : Run D Y) (T : Y → ℝ),
    Schedule D b k L S Q U ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧
      demand perfect (accept U.target T) η ∧ Responds U T A η ∧ U.cost ≤ c}

theorem mean_le (ha : Physical A') (hp : η ∈ prices A' b k L S Q n)
    (hr : allowed perfect η) : (n:ℝ) ∈ costs perfect A' b k L S Q η := by
  obtain ⟨P,⟨Y,_,U,T,hU,hn,ht,hf⟩,he,h⟩ := hp
  have hm : accept U.target T = 1 := (hf _ (unitary_channel _ (by simp))).trans he
  exact ⟨Y,_,U,T,hU,ht,hm ▸ hr.complete,fun J hj => (hf J (ha J hj)).trans_le (h J hj),
    hU.adaptive.valid.cost_le hn⟩

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
