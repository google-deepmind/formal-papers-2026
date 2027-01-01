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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownOptimal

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


/-- `Each` in the companion construction. -/
def Each (T : Mat D) (A : Mat (D × D) → Prop) (n : ℕ) (ε : ℝ) :=
  let x := Short.scale (Fintype.card D) n ε
  Product.range x (sInf (errors T A n (some (Fintype.card D + 1)))) ∧
  Product.range x (sInf (errors T A n none)) ∧
  Product.range x (sInf (risk T A n))

theorem channel_rate (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    Each T (noise T ε) n ε := by
  rw [Each,(noise_pair ht ε).errors_eq,(noise_pair ht ε).errors_eq,noise_risk ht]
  exact Experiment.Path.channel_scale hd hn he he'

theorem unitary_rate (ht : Tᴴ * T = 1) (ho : ordinary D ε) (hn : 0 < n) :
    Each T (gates T ε) n ε := by
  rw [Each,(gates_pair ht ε).errors_eq,(gates_pair ht ε).errors_eq,gates_risk ht]
  exact Experiment.Path.unitary_scale ho hn

/-- `Sharp` is given by `0 < sInf M ∧ n * Arc.rate ε ≤ -log (sInf M) ∧ -log (sInf M) ≤ 60 *
Arc.rate ε * n`. -/
def Sharp (n : ℕ) (ε : ℝ) (M : Set ℝ) :=
  0 < sInf M ∧ n * Arc.rate ε ≤ -log (sInf M) ∧ -log (sInf M) ≤ 60 * Arc.rate ε * n

theorem short_rate (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : Fintype.card D = 2)
    (he : 1 / 2 < ε) (he' : ε < 1) (n : ℕ) :
    Sharp n ε (misses T (gates T ε) l n) := by
  rw [(gates_pair ht ε).miss_eq]
  exact Experiment.Path.every_two hv hd he he' n

theorem exact (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : Fintype.card D = 2) (hn : 0 < n) :
    0 ∈ misses T (gates T 1) l n ∧ sInf (misses T (gates T 1) l n) = 0 := by
  rw [(gates_pair ht 1).miss_eq]
  exact Experiment.Path.every_one hv hd hn

end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
