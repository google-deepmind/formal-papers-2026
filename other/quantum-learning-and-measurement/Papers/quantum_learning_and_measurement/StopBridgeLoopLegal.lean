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

public import Papers.quantum_learning_and_measurement.StopBridgeLoop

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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}

variable {H : Type}

namespace Loop
variable {M : Loop D H} {h : H} {x : (M.choice h).X} {P : M.State h}


/-- `At` is given by `∀ h, Reduced cap S (M.fresh h) (M.credit h) (R h)`. -/
def At (cap : ℕ) (S : ℝ) (M : Loop D H) (R : M.Strategy n) :=
  ∀ h, Reduced cap S (M.fresh h) (M.credit h) (R h)

/-- Fields of `Legal` for the companion construction: `credit`, `before`, `reward`, `ready`,
`allowed`, `after`, `update`. -/
structure Legal (cap : ℕ) (S : ℝ) (M : Loop D H) : Prop where
  /-- `Legal.credit` has type `∀ h, 0 ≤ M.credit h`. -/
  credit : ∀ h, 0 ≤ M.credit h
  /-- `Legal.before` has type `∀ h, (M.before h).Valid`. -/
  before : ∀ h, (M.before h).Valid
  /-- `Legal.reward` in the companion construction. -/
  reward : ∀ h x, (M.choice h).good x → M.go h x = false →
    M.approve h x ∈ Set.Icc (0:ℝ) 1
  /-- `Legal.ready` in the companion construction. -/
  ready : ∀ h x, (M.choice h).good x → M.go h x = true →
    Nonempty (M.memory h).X ∧ Nonempty (M.Output h x)
  /-- `Legal.allowed` in the companion construction. -/
  allowed : ∀ h x, (M.choice h).good x → M.go h x = true →
    (M.fresh h = true ∨ 2 ≤ Fintype.card (M.memory h).X) ∧
    M.fee h ≤ cap ∧ 0 ≤ M.balance h
  /-- `Legal.after` has type `∀ h x, (M.choice h).good x → M.go h x = true → (M.after h
  x).Valid`. -/
  after : ∀ h x, (M.choice h).good x → M.go h x = true → (M.after h x).Valid
  /-- `Legal.update` in the companion construction. -/
  update : ∀ h x, (M.choice h).good x → M.go h x = true →
    ∀ y, (M.record h x).good y →
      let j := M.step h x y
      if M.fresh j then Fintype.card (M.memory j).X = 1 ∧ M.credit j ≤ S
      else M.credit j ≤ M.balance h

/-- Fields of `Measured` for the companion construction: `before`, `after`. -/
structure Measured (M : Loop D H) : Prop where
  /-- `Measured.before` has type `∀ b n h, (M.before h).Recorded (M.action b n h)`. -/
  before : ∀ b n h, (M.before h).Recorded (M.action b n h)
  /-- `Measured.after` in the companion construction. -/
  after : ∀ b n h x, (M.choice h).good x → M.go h x = true →
    (M.after h x).Recorded (fun y => M.truncated b n (M.step h x y))

theorem reward_valid (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : reward p b ∈ Set.Icc (0:ℝ) 1 := by
  cases b
  · exact ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  · exact hp

theorem Legal.propagate (l : Legal cap S M) {R : M.Strategy n} (hr : At cap S M R)
    (hx : (M.choice h).good x) (hg : M.go h x = true)
    (y : (M.record h x).X) (hy : (M.record h x).good y) :
    Reduced cap S false (M.balance h) (R (M.step h x y)) := by
  have h₀ := hr (M.step h x y)
  have h₁ := l.update h x hx hg y hy
  dsimp only at h₁
  split at h₁ <;> rename_i he
  · rw [he] at h₀
    exact (h₀.mono h₁.2).one_level h₁.1 (l.allowed h x hx hg).2.2
  · rw [Bool.eq_false_iff.mpr he] at h₀
    exact h₀.mono h₁

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
