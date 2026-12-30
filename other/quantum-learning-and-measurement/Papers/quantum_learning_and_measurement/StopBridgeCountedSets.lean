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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedCompile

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

open Operation

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

open Engine Engine.Machine Loop Loop.Known Build Phase.Certification.Finite Transfer Board
namespace Price
variable {A B : Mat (D × D) → Prop} {P₀ C₀ : Mat (D × D) → ℝ}
  {l : Limit} {T : Mat D} {k b : ℕ} {perfect : Bool} {M : Set ℝ} {w₀ : Option ℕ}

/-- `misses` is given by `{η | ∃ R : Trial T, R.Literal l ∧ R.By n ∧ R.Correct A 1 η}`. -/
def misses (T : Mat D) (A : Mat (D × D) → Prop) (l : Limit) (n : ℕ) : Set ℝ :=
  {η | ∃ R : Trial T, R.Literal l ∧ R.By n ∧ R.Correct A 1 η}

/-- `fixed` is given by `{c : ℝ | ∃ (R : Trial T) (n : ℕ) (p : ℝ), R.Literal l ∧ R.By n ∧
R.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}`. -/
def fixed (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit) (η : ℝ) :=
  {c : ℝ | ∃ (R : Trial T) (n : ℕ) (p : ℝ),
    R.Literal l ∧ R.By n ∧ R.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}

/-- `costs` is given by `{c : ℝ | 0 ≤ c ∧ ∃ (R : Trial T) (p : ℝ), R.Literal l ∧ R.Correct A p η ∧
demand perfect p η ∧ R.expected ≤ ENNReal.ofReal c}`. -/
def costs (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit) (η : ℝ) :=
  {c : ℝ | 0 ≤ c ∧ ∃ (R : Trial T) (p : ℝ),
    R.Literal l ∧ R.Correct A p η ∧ demand perfect p η ∧ R.expected ≤ ENNReal.ofReal c}

/-- `limited` is given by `∀ b, w = some b → R.Width b`. -/
def limited (R : Trial T) (w : Option ℕ) := ∀ b, w = some b → R.Width b

/-- `budgets` is given by `{c : ℝ | ∃ (R : Trial T) (n : ℕ) (p : ℝ), limited R w ∧ R.By n ∧
R.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}`. -/
def budgets (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ) (w : Option ℕ) :=
  {c : ℝ | ∃ (R : Trial T) (n : ℕ) (p : ℝ),
    limited R w ∧ R.By n ∧ R.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}

/-- `average` is given by `{c : ℝ | 0 ≤ c ∧ ∃ (R : Trial T) (p : ℝ), limited R w ∧ R.Correct A p η
∧ demand perfect p η ∧ R.expected ≤ ENNReal.ofReal c}`. -/
def average (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ) (w : Option ℕ) :=
  {c : ℝ | 0 ≤ c ∧ ∃ (R : Trial T) (p : ℝ),
    limited R w ∧ R.Correct A p η ∧ demand perfect p η ∧ R.expected ≤ ENNReal.ofReal c}

/-- `errors` is given by `{η | ∃ R : Trial T, limited R w ∧ R.By n ∧ R.Correct A 1 η}`. -/
def errors (T : Mat D) (A : Mat (D × D) → Prop) (n : ℕ) (w : Option ℕ) : Set ℝ :=
  {η | ∃ R : Trial T, limited R w ∧ R.By n ∧ R.Correct A 1 η}

theorem hard_le (ht : Tᴴ * T = 1) : fixed T perfect A l η ⊆ costs T perfect A l η := by
  rintro c ⟨R,n,p,hl,hn,hp,hq,hc⟩
  exact ⟨(Nat.cast_nonneg n).trans hc,R,p,hl,hp,hq,
    (hn.cost ht).2.trans (ENNReal.ofReal_le_ofReal hc)⟩

theorem budget_le (ht : Tᴴ * T = 1) :
    budgets T perfect A η w₀ ⊆ average T perfect A η w₀ := by
  rintro c ⟨R,n,p,hl,hn,hp,hq,hc⟩
  exact ⟨(Nat.cast_nonneg n).trans hc,R,p,hl,hp,hq,
    (hn.cost ht).2.trans (ENNReal.ofReal_le_ofReal hc)⟩

theorem width_le : budgets T perfect A η w₀ ⊆ budgets T perfect A η none := by
  rintro c ⟨R,n,p,_,hn,hp,hq,hc⟩
  exact ⟨R,n,p,(fun _ h => nomatch h),hn,hp,hq,hc⟩

theorem mean_le : average T perfect A η w₀ ⊆ average T perfect A η none := by
  rintro c ⟨hc,R,p,_,hp,hq,he⟩
  exact ⟨hc,R,p,(fun _ h => nomatch h),hp,hq,he⟩

theorem error_le : errors T A n w₀ ⊆ errors T A n none := by
  rintro η ⟨R,_,hn,he⟩
  exact ⟨R,(fun _ h => nomatch h),hn,he⟩

end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
