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

public import Papers.quantum_learning_and_measurement.StopBridgeReducedRules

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


/-- Abbreviation for `Bool → ℝ × ℝ`. -/
abbrev Ledger := Bool → ℝ × ℝ

/-- `Adjacent` is given by `(∀ b, (L b).1 ≤ (R b).1) ∧ (L true).2 ≤ (R true).2 ∧ (R true).2 + ((L
true).1 + (L false).1) = (L true).2 + a`. -/
def Adjacent (a : ℝ) (L R : Ledger) :=
  (∀ b, (L b).1 ≤ (R b).1) ∧ (L true).2 ≤ (R true).2 ∧
    (R true).2 + ((L true).1 + (L false).1) = (L true).2 + a

/-- `reward` is given by `if b then p else 1-p`. -/
def reward (p : ℝ) (b : Bool) := if b then p else 1-p

/-- `ended` is given by `fun b => a • (reward p b,(0:ℝ))`. -/
def ended (a p : ℝ) : Ledger := fun b => a • (reward p b,(0:ℝ))

/-- `paid` is given by `fun b => L b + a • ((0,1) : ℝ × ℝ)`. -/
def paid (a : ℝ) (L : Ledger) : Ledger := fun b => L b + a • ((0,1) : ℝ × ℝ)

theorem Adjacent.stop : Adjacent a (ended a p) (ended a p) := by
  refine ⟨fun _ => le_rfl,le_rfl,?_⟩
  simp [ended,reward]
  ring

theorem Adjacent.start {L : Ledger} (ha : 0 ≤ a) (h : ∀ b, 0 ≤ (L b).1)
    (he : (L true).2 = 0) : Adjacent a 0 (paid a L) := by
  simpa [Adjacent,paid,he] using And.intro h ha

theorem Adjacent.call {L R : Ledger} (h : Adjacent a L R) :
    Adjacent a (paid a L) (paid a R) := by
  simp only [Adjacent,paid,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_zero,mul_one,add_zero]
  exact ⟨h.1,add_le_add_left h.2.1 _,by linarith only [h.2.2]⟩

theorem avg_first {f : Ω → ℝ × ℝ} (h : Integrable f μ) :
    (∫ x, f x ∂μ).1 = ∫ x, (f x).1 ∂μ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm h).symm

theorem avg_second {f : Ω → ℝ × ℝ} (h : Integrable f μ) :
    (∫ x, f x ∂μ).2 = ∫ x, (f x).2 ∂μ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm h).symm

theorem Adjacent.average {L R : Ω → Ledger} {w : Ω → ℝ}
    (hl : ∀ b, Integrable (fun x => L x b) μ) (hr : ∀ b, Integrable (fun x => R x b) μ)
    (hw : Integrable w μ) (h : ∀ᵐ x ∂μ, Adjacent (w x) (L x) (R x)) :
    Adjacent (∫ x, w x ∂μ) (fun b => ∫ x, L x b ∂μ) (fun b => ∫ x, R x b ∂μ) := by
  constructor
  · intro b
    rw [avg_first (hl b),avg_first (hr b)]
    exact integral_mono_ae (hl b).fst (hr b).fst (h.mono fun _ hx => hx.1 b)
  rw [avg_second (hl true),avg_second (hr true),avg_first (hl true),avg_first (hl false)]
  refine ⟨integral_mono_ae (hl true).snd (hr true).snd (h.mono fun _ hx => hx.2.1),?_⟩
  rw [← integral_add (hl true).fst (hl false).fst,
    ← integral_add (hr true).snd (show Integrable (fun x => (L x true).1 + (L x false).1) μ from
      (hl true).fst.add (hl false).fst),← integral_add (hl true).snd hw]
  exact integral_congr_ae (h.mono fun _ hx => hx.2.2)

end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
