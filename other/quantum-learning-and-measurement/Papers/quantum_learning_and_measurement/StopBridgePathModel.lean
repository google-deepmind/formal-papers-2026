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

public import Papers.quantum_learning_and_measurement.StopBridgePathExact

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

namespace Experiment
open Build
variable {U : Experiment D H} {perfect : Bool} {R₀ : ℝ≥0∞}

variable {l : Limit} {M : Set ℝ}

open Phase.Certification.Finite
open Engine.Machine

namespace Path


/-- `Implements` is given by `∃ (H : Type) (U : Experiment D H), U.Literal l ∧ U.By n ∧ ∀ J,
Channel J → U.book J n true = (P J,C J)`. -/
def Implements (l : Limit) (n : ℕ) (P C : Mat (D × D) → ℝ) :=
  ∃ (H : Type) (U : Experiment D H), U.Literal l ∧ U.By n ∧
    ∀ J, Channel J → U.book J n true = (P J,C J)

/-- `misses` is given by `{η | ∃ (H : Type) (U : Experiment D H), U.Literal l ∧ U.By n ∧ U.Correct
A 1 η}`. -/
def misses (A : Mat (D × D) → Prop) (l : Limit) (n : ℕ) : Set ℝ :=
  {η | ∃ (H : Type) (U : Experiment D H), U.Literal l ∧ U.By n ∧ U.Correct A 1 η}

/-- `fixed` is given by `{c : ℝ | ∃ (H : Type) (U : Experiment D H) (n : ℕ) (p : ℝ), U.Literal l ∧
U.By n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}`. -/
def fixed (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit) (η : ℝ) :=
  {c : ℝ | ∃ (H : Type) (U : Experiment D H) (n : ℕ) (p : ℝ),
    U.Literal l ∧ U.By n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}

/-- `costs` is given by `{c : ℝ | ∃ (H : Type) (U : Experiment D H) (p r : ℝ), U.Literal l ∧
U.Correct A p η ∧ demand perfect p η ∧ Tendsto U.cost atTop (𝓝 r) ∧ r ≤ c}`. -/
def costs (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit) (η : ℝ) :=
  {c : ℝ | ∃ (H : Type) (U : Experiment D H) (p r : ℝ),
    U.Literal l ∧ U.Correct A p η ∧ demand perfect p η ∧ Tendsto U.cost atTop (𝓝 r) ∧ r ≤ c}

theorem subset : misses A' l n ⊆ Experiment.misses A' l n := by
  rintro η ⟨H,U,h,hn,hh⟩
  exact ⟨H,U,h.respects,hn.hard,hh⟩

theorem fixed_subset : fixed perfect A' l η ⊆ costs perfect A' l η := by
  rintro c ⟨H,U,n,p,h,hn,hh,hp,hc⟩
  exact ⟨H,U,p,U.cost n,h,hh,hp,hn.hard.cost,(h.respects.capped.cost_le n).trans hc⟩

theorem costs_subset : costs perfect A' l η ⊆ Experiment.costs perfect A' l η := by
  rintro c ⟨H,U,p,r,h,hh,hp,ht,hc⟩
  exact ⟨H,U,p,r,h.respects,hh,hp,ht,hc⟩

theorem fixed_of_misses (hm : η ∈ misses A' l n) (hr : allowed perfect η) :
    (n:ℝ) ∈ fixed perfect A' l η := by
  obtain ⟨H,U,h,hn,he⟩ := hm
  exact ⟨H,U,n,1,h,hn,he,hr.complete,le_rfl⟩

theorem of_closed (h : Rigid.Closed (l.size D) (l.room D) n (Engine.System.target P₀ C₀))
    (hv : l.Valid) : Implements l n P₀ C₀ := by
  obtain ⟨H,W,hf,hu,hn,he⟩ := h.exact
  exact ⟨H,W.raw,(hu.respects hv W).literal hf,hn,he⟩

end Path
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
