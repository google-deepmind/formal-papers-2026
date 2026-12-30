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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineStart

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



theorem Coherent.stable (h : Coherent f) (hd : done f n = 1) (hm : n ≤ m) :
    done f m = 1 ∧ f m true = f n true ∧ (f m false).1 = (f n false).1 := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hd,rfl,rfl⟩
  | succ m _ ih =>
    obtain ⟨ht,hg,hr⟩ := ih
    have h₁ := h.incomplete (m+1)
    have h₂ := (h.next m).1 true
    have h₃ := (h.next m).1 false
    unfold done at ht h₁ ⊢
    refine ⟨by linarith only [h₁,h₂,h₃,ht],Eq.trans ?_ hg,Eq.trans ?_ hr⟩
    · exact Prod.ext (by linarith only [h₁,h₂,h₃,ht])
        (by linarith only [ht,(h.next m).2.2])
    linarith only [h₁,h₂,h₃,ht]

namespace Loop.Campaign
open Engine
variable {U : Campaign D H cap S}

/-- `Hard` is given by `∀ J, Channel J → done (U.stream.book J) n = 1`. -/
def Hard (U : Campaign D H cap S) (n : ℕ) :=
  ∀ J, Channel J → done (U.stream.book J) n = 1

theorem Hard.stable (h : U.Hard n) (hj : Channel J) (hm : n ≤ m) :
    done (U.stream.book J) m = 1 ∧ U.stream.book J m true = U.stream.book J n true ∧
      U.rejected J m = U.rejected J n :=
  (U.stream.valid _ hj).stable (h J hj) hm

theorem Hard.approval (h : U.Hard n) (hj : Channel J) :
    Tendsto (U.approval J) atTop (𝓝 (U.approval J n)) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hm =>
    congrArg Prod.fst (h.stable hj hm).2.1.symm

theorem Hard.rejected (h : U.Hard n) (hj : Channel J) :
    Tendsto (U.rejected J) atTop (𝓝 (1-U.approval J n)) := by
  refine tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun m hm => ?_
  have he : U.approval J n + U.rejected J n = 1 := h _ hj
  rw [(h.stable hj hm).2.2]
  linarith only [he]

theorem Hard.cost (h : U.Hard n) : Tendsto U.cost atTop (𝓝 (U.cost n)) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hm =>
    congrArg Prod.snd (h.stable (unitary_channel 1 (by simp)) hm).2.1.symm

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
