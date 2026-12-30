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

public import Papers.quantum_learning_and_measurement.StopBridgePathShort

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

variable {P : Family D}


/-- `errors` is given by `{η | ∃ (H : Type) (U : Experiment D H), P H U ∧ U.By n ∧ U.Correct A 1
η}`. -/
def errors (A : Mat (D × D) → Prop) (n : ℕ) (P : Family D) : Set ℝ :=
  {η | ∃ (H : Type) (U : Experiment D H), P H U ∧ U.By n ∧ U.Correct A 1 η}

theorem errors_of_literal : misses A' l n ⊆ errors A' n (registers D l.width) := by
  rintro η ⟨H,U,h,hn,he⟩
  exact ⟨H,U,width_of_literal h,hn,he⟩

theorem errors_all : errors A' n P ⊆ errors A' n (all D) := by
  rintro η ⟨H,U,_,hn,he⟩
  exact ⟨H,U,trivial,hn,he⟩

theorem all_risk (ha : Physical A') :
    errors A' n P ⊆ Risk.misses A' (Fintype.card D) n (Bound.span (Fintype.card D) n) := by
  rintro η ⟨H,U,_,hn,he⟩
  exact hn.hard.risk U.any ha he

theorem width_risk (ha : Physical A') :
    errors A' n (registers D b) ⊆ Risk.misses A' (Build.capacity D b) n
      (Bound.span (Build.capacity D b) n) := by
  rintro η ⟨H,U,h,hn,he⟩
  exact hn.hard.risk (Width.relax h).bound ha he

theorem budgets_iff : c ∈ budgets true A' η P ↔ ∃ n : ℕ, η ∈ errors A' n P ∧ (n:ℝ) ≤ c := by
  constructor
  · rintro ⟨H,U,n,p,h,hn,he,hp,hc⟩
    have hh : p = 1 := hp
    exact ⟨n,⟨H,U,h,hn,hh ▸ he⟩,hc⟩
  rintro ⟨n,⟨H,U,h,hn,he⟩,hc⟩
  exact ⟨H,U,n,1,h,hn,he,rfl,hc⟩

theorem unrestricted [Nonempty D] (ha : ∀ J, A' J → ChannelFault D ε J)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    exp (-(Short.scale (Fintype.card D) n ε / 1752193)) ∈ errors A' n
      (registers D (Fintype.card D+1)) := by
  let l := configured (Fintype.card D) n (Build.Coin.full D n)
  have hv : l.Valid := ⟨Nat.succ_pos _,hn,by
    change 0 ≤ Build.Coin.full D n
    unfold Build.Coin.full dim
    positivity⟩
  refine errors_of_literal (l:=l) (possible hv ha ?_)
  rw [Short.scale,Short.linear,Short.quadratic,mul_pow]
  unfold l
  rw [configured_size le_rfl,configured_room le_rfl (show Build.Coin.full D n ≤ _ from le_rfl)]
  exact Finite.unconstrained hn he he'

end Path
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
