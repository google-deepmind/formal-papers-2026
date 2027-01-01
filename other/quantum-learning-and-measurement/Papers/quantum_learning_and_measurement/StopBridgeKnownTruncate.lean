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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownLower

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

namespace Free
variable {Z₀ : Experiment D H} {G₀ : Horizon}


/-- `FiniteAt` in the companion construction. -/
def FiniteAt (A : Mat (D × D) → Prop) (η : ℝ) (G : Horizon) (n : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Run D Y) (U : Y → ℝ),
    Adaptive D (Fintype.card D) (Bound.span (Fintype.card D) n) L ∧
    (∀ y, U y ∈ Set.Icc (0:ℝ) 1) ∧ accept L.target U = G.accepted n ∧
    L.cost ≤ G.consumed n ∧ Responds L U A η ∧ ∀ y, L.length y ≤ n

theorem approval (Z : Experiment D H) :
    Tendsto (Z.approval (choiOp 1)) atTop (𝓝 Z.stream.law.target.approval) :=
  Z.stream.law.target.accepted_limit.congr'
    (Eventually.of_forall fun n => Z.stream.approval n _)

theorem accept_eq (h : Z₀.Correct A p η) : Z₀.stream.law.target.approval = p :=
  tendsto_nhds_unique (approval Z₀) h.1

theorem truncate (hp : Physical A) (h : Z₀.Correct A p η) (n : ℕ) :
    FiniteAt A η Z₀.stream.law.target n := by
  obtain ⟨Y,_,L,W,hL,hW,hn,hc⟩ := Experiment.realized Z₀.any n
  have h₁ := hc _ (unitary_channel (1:Mat D) (by simp))
  have hr := Z₀.stream.reliable hp h.2
  refine ⟨Y,_,L,W,hL,hW,?_,?_,?_,hn⟩
  · exact h₁.1.trans (Z₀.stream.approval n _).symm
  · exact (h₁.2.trans ((Z₀.stream.charge n (unitary_channel (1:Mat D) (by simp))).symm.trans
      (Z₀.stream.law.target_charge n))).le
  intro J hj
  exact ((hc J (hp J hj)).1.trans (Z₀.stream.approval n _).symm).trans_le
    ((Z₀.stream.law.truncated (hp J hj) n).trans (by linarith [hr J hj]))

theorem paths (hp : Physical A) (h : Z₀.Correct A p η) (hi : IncludesLines A ε) :
    PathLimit D ε η Z₀.stream.law.target := by
  intro n
  obtain ⟨Y,_,L,W,hL,hW,ha,hc,hr,_⟩ := truncate hp h n
  exact hL.finite_path hi hW ha hr hc

end Free
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
