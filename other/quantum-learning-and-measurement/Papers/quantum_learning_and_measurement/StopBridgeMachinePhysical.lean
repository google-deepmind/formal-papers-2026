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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineHard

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

namespace Loop.Campaign
open Engine
variable {U : Campaign D H cap S}


/-- `Runs` is given by `∃ (H : Type) (U : Campaign D H cap S), U.Hard n ∧ ∀ J, Channel J →
U.stream.book J n true = (P J,C J)`. -/
def Runs (cap : ℕ) (S : ℝ) (n : ℕ) (P C : Mat (D × D) → ℝ) :=
  ∃ (H : Type) (U : Campaign D H cap S), U.Hard n ∧
    ∀ J, Channel J → U.stream.book J n true = (P J,C J)

theorem Runs.realized (h : Runs cap S n P₀ C₀) : Realized cap S n P₀ C₀ := by
  obtain ⟨H,U,_,he⟩ := h
  obtain ⟨Y,iY,L,T,hL,hT,hn,hf⟩ := U.truncates n
  refine ⟨Y,iY,L,T,hL,hT,hn,fun J hj => ?_⟩
  have ha := (U.stream.approval n J).trans (congrArg Prod.fst (he J hj))
  have hc := (U.stream.charge n hj).trans (congrArg Prod.snd (he J hj))
  exact ⟨(hf J hj).1.trans ha,(hf J hj).2.trans hc⟩

theorem of_ticket (h : Machine.Ticket cap S n (System.target P₀ C₀)) :
    Runs cap S n P₀ C₀ := by
  obtain ⟨M,g,hM,hg,he⟩ := h
  let N := M.attach g
  let Q := project (1:Col Unit)
  have hh (m : ℕ) (hm : n ≤ m) (J : Mat (D × D)) (hj : Channel J) :
      done (N.process.logbook none Q J) m = 1 := by
    change (N.eval m none Q J true).1 + (N.eval m none Q J false).1 = 1
    have h₁ : (N.eval m none Q J true).1 = P₀ J := congrArg Prod.fst (he m hm J hj true)
    have h₂ : (N.eval m none Q J false).1 = 1-P₀ J := congrArg Prod.fst (he m hm J hj false)
    rw [h₁,h₂,add_sub_cancel]
  have ht : Tendsto (done (N.process.logbook none Q (choiOp 1))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun m hm =>
      (hh m hm _ (unitary_channel 1 (by simp))).symm
  let U : Campaign D N.H cap S :=
    ⟨N.process,Machine.Graph.legal (hM.attach hg),N.measured,none,rfl,le_rfl,Q,
      Finite.outer_pos _,show Q.trace = 1 by simp [Q,project],ht⟩
  exact ⟨N.H,U,hh n le_rfl,fun J hj => he n le_rfl J hj true⟩

theorem runs_iff [Nonempty D] : Runs cap S n P₀ C₀ ↔ Realized cap S n P₀ C₀ :=
  ⟨Runs.realized,fun h => of_ticket (Machine.implement h)⟩

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
