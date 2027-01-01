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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownCount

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

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}

open Build
variable {w₀ : Option ℕ}

variable {M : Set ℝ}

variable {U : Test T H} {R₀ : ℝ≥0∞}


/-- `mean` is given by `{c | 0 ≤ c ∧ ∃ (H : Type) (U : Test T H) (p : ℝ), P H U ∧ U.Correct A p η
∧ demand perfect p η ∧ U.expected ≤ ENNReal.ofReal c}`. -/
def mean (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ)
    (P : ∀ H, Test T H → Prop) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ (H : Type) (U : Test T H) (p : ℝ),
    P H U ∧ U.Correct A p η ∧ demand perfect p η ∧ U.expected ≤ ENNReal.ofReal c}

/-- `average` is given by `mean T perfect A η (fun _ U => U.Fits w)`. -/
def average (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ)
    (w : Option ℕ) := mean T perfect A η (fun _ U => U.Fits w)

theorem costs_iff (ht : Tᴴ * T = 1) (A : Mat (D × D) → Prop) (perfect : Bool)
    (η : ℝ) (l : Limit) :
    costs T perfect A l η = mean T perfect A η (fun _ U => U.Literal l) := by
  apply Set.Subset.antisymm
  · rintro c ⟨H,U,p,r,hL,hf,hp,he,hc⟩
    have hr := ge_of_tendsto he (Eventually.of_forall fun n => (Free.count_limit ht U n).1)
    exact ⟨hr.trans hc,H,U,p,hL,hf,hp,
      ((Free.limit_iff ht hr).mp he).trans_le (ENNReal.ofReal_le_ofReal hc)⟩
  rintro c ⟨hc,H,U,p,hL,hf,hp,he⟩
  have ht' := ne_of_lt (he.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨H,U,p,U.expected.toReal,hL,hf,hp,(Free.limit_iff ht ENNReal.toReal_nonneg).mpr
    (ENNReal.ofReal_toReal ht').symm,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hc)

theorem shorter (ht : Tᴴ * T = 1) :
    budgets T perfect A η w₀ ⊆ average T perfect A η w₀ := by
  rintro c ⟨H,U,n,p,hu,hn,he,hp,hc⟩
  exact ⟨(Nat.cast_nonneg n).trans hc,H,U,p,hu,he,hp,
    (Free.stopping ht hn).2.trans (ENNReal.ofReal_le_ofReal hc)⟩

theorem wider : average T perfect A η w₀ ⊆ average T perfect A η none := by
  rintro c ⟨hc,H,U,p,_,he,hp,hh⟩
  exact ⟨hc,H,U,p,(fun _ h => nomatch h),he,hp,hh⟩

end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
