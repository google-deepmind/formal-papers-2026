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

public import Papers.quantum_learning_and_measurement.StopBridgeProductWeak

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



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}


/-- Abbreviation for `Mat (D × D) → Bool → ℝ × ℝ`. -/
abbrev Value (D : Type) := Mat (D × D) → Bool → ℝ × ℝ

/-- Abbreviation for `Mat B → Value D`. -/
abbrev Response (D B : Type) := Mat B → Value D

/-- `tick` is given by `(0,n)`. -/
def tick (n : ℕ) : ℝ × ℝ := (0,n)

/-- `close` is given by `fun _ b => (Sequential.reward p b,0)`. -/
def close (D : Type) (p : ℝ) : Value D := fun _ b => (Sequential.reward p b,0)

/-- `follow` is given by `fun P J b => ∑ y, F.output J P y • (v y J b + tick (F.length y))`. -/
def follow (F : Flow D B Y) (v : Y → Value D) : Response D B :=
  fun P J b => ∑ y, F.output J P y • (v y J b + tick (F.length y))

/-- `play` is given by `fun J b => ∑ y, L.output J y • (v y J b + tick (L.length y))`. -/
def play (L : Run D Y) (v : Y → Value D) : Value D :=
  fun J b => ∑ y, L.output J y • (v y J b + tick (L.length y))

/-- `settle` is given by `play L (fun y => close D (T y))`. -/
def settle (L : Run D Y) (T : Y → ℝ) := play L (fun y => close D (T y))

theorem tick_add (n m : ℕ) : tick (n+m) = tick n + tick m := by simp [tick]

omit [Fintype D] [DecidableEq D] in
theorem settle_yes (L : Run D Y) (T : Y → ℝ) (J : Mat (D × D)) :
    settle L T J true = (accept (L.output J) T,costOn L J) := by
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,settle,play,tick,close,Sequential.reward,accept,costOn]

theorem settle_no (h : L.Valid) (T : Y → ℝ) (hj : Channel J) :
    settle L T J false = (1-accept (L.output J) T,costOn L J) := by
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,settle,play,tick,close,Sequential.reward,accept,costOn,
      mul_sub,
    sum_sub_distrib,(h.law J hj).total]

theorem chain (hg : ∀ y, (G y).Valid) (v : (Σ y, Z y) → Value D) (hj : Channel J)
    (b : Bool) :
    play (L.thenDo G) v J b = play L (fun y => play (G y) (fun z => v ⟨y,z⟩)) J b := by
  rw [play,play,Fintype.sum_sigma]
  refine sum_congr rfl fun y _ => ?_
  simp only [Run.thenDo,path,tick_add,mul_smul,play,← Finset.smul_sum]
  apply congrArg (L.output J y • ·)
  conv_lhs =>
    enter [2,z]
    rw [add_comm (tick (L.length y)),← add_assoc,smul_add]
  rw [sum_add_distrib,← Finset.sum_smul,((hg y).law _ hj).total,one_smul]

omit [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] in
theorem start (F : Flow D B Y) (a : Col B) (v : Y → Value D) :
    play (Run.start F a) v = follow F v (project a) := rfl

end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
