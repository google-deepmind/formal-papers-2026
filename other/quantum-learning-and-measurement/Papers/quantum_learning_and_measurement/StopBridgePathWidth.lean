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

public import Papers.quantum_learning_and_measurement.StopBridgePathException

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


/-- `Width` is given by `∀ h, U.loop.Hit U.root h → ∀ x, U.loop.go h x = true → U.loop.width h ≤
b`. -/
def Width (U : Experiment D H) (b : ℕ) :=
  ∀ h, U.loop.Hit U.root h → ∀ x, U.loop.go h x = true → U.loop.width h ≤ b

/-- `registers` is given by `fun _ U => Width U b`. -/
def registers (D : Type) [Fintype D] [DecidableEq D] (b : ℕ) : Family D :=
  fun _ U => Width U b

theorem Width.relax (h : Width U b) : U.Width b :=
  fun j hj x _ hg => h j hj.hit x hg

theorem width_of_literal (h : U.Literal l) : Width U l.width := by
  have hh (j : H) (hj : U.loop.Hit U.root j) (p : List ℕ) (hp : U.loop.Walk j p) :
      ∀ i ∈ p, i ≤ l.width := by
    induction hj generalizing p with
    | start => exact (h U.root .start U.fresh p hp).2.1
    | @step j x y hj hg ih =>
      cases hf : U.loop.fresh (U.loop.step j x y) with
      | true => exact (h _ (.step hj hg) hf p hp).2.1
      | false =>
        exact fun i hi => ih _ (.next (y:=y) hg hf hp) i (List.mem_cons_of_mem _ hi)
  exact fun j hj _ hg => hh j hj _ (.last hg) _ List.mem_cons_self

/-- `budgets` is given by `{c : ℝ | ∃ (H : Type) (U : Experiment D H) (n : ℕ) (p : ℝ), P H U ∧
U.By n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}`. -/
def budgets (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ) (P : Family D) :=
  {c : ℝ | ∃ (H : Type) (U : Experiment D H) (n : ℕ) (p : ℝ),
    P H U ∧ U.By n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}

variable {P : Family D}

theorem offers : fixed perfect A' l η ⊆ budgets perfect A' η (registers D l.width) := by
  rintro c ⟨H,U,n,p,h,hn,ha,hp,hc⟩
  exact ⟨H,U,n,p,width_of_literal h,hn,ha,hp,hc⟩

theorem relax : budgets perfect A' η P ⊆ budgets perfect A' η (all D) := by
  rintro c ⟨H,U,n,p,_,hn,ha,hp,hc⟩
  exact ⟨H,U,n,p,trivial,hn,ha,hp,hc⟩

theorem semantic : budgets perfect A' η P ⊆ Experiment.budgets perfect A' η P := by
  rintro c ⟨H,U,n,p,h,hn,ha,hp,hc⟩
  exact ⟨H,U,n,p,h,hn.hard,ha,hp,hc⟩

theorem joint [Nonempty D] (ha : Physical A') :
    budgets perfect A' η P ⊆ Build.Product.budgets perfect A' η :=
  semantic.trans (Experiment.subset_joint ha)

end Path
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
