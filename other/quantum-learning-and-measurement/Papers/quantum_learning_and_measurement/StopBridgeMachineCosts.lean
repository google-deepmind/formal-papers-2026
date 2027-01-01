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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineClass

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

open Build
variable {b k L₀ : ℕ} {Q : ℝ} {perfect : Bool} {M : Set ℝ}


/-- `fixed` is given by `{c : ℝ | ∃ (H : Type) (U : Campaign D H cap S) (n : ℕ) (p : ℝ), U.Hard n
∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}`. -/
def fixed (perfect : Bool) (A : Mat (D × D) → Prop) (cap : ℕ) (S η : ℝ) :=
  {c : ℝ | ∃ (H : Type) (U : Campaign D H cap S) (n : ℕ) (p : ℝ),
    U.Hard n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}

/-- `costs` is given by `{c : ℝ | ∃ (H : Type) (U : Campaign D H cap S) (p r : ℝ), U.Correct A p η
∧ demand perfect p η ∧ Tendsto U.cost atTop (𝓝 r) ∧ r ≤ c}`. -/
def costs (perfect : Bool) (A : Mat (D × D) → Prop) (cap : ℕ) (S η : ℝ) :=
  {c : ℝ | ∃ (H : Type) (U : Campaign D H cap S) (p r : ℝ),
    U.Correct A p η ∧ demand perfect p η ∧ Tendsto U.cost atTop (𝓝 r) ∧ r ≤ c}

theorem cost_le (U : Campaign D H cap S) (n : ℕ) : U.cost n ≤ n := by
  obtain ⟨Y,iY,L,T,hL,_,hn,he⟩ := U.truncates n
  rw [cost_eq,← U.law.target_charge,← (he _ (unitary_channel _ (by simp))).2]
  exact hL.valid.cost_le hn

theorem fixed_subset : fixed perfect A' cap S η ⊆ costs perfect A' cap S η := by
  rintro c ⟨H,U,n,p,h,ha,hp,hc⟩
  exact ⟨H,U,p,U.cost n,ha,hp,h.cost,(U.cost_le n).trans hc⟩

theorem fixed_of_misses (hm : η ∈ misses A' cap n S) (hr : allowed perfect η) :
    (n:ℝ) ∈ fixed perfect A' cap S η := by
  obtain ⟨H,U,h,he⟩ := hm
  exact ⟨H,U,n,1,h,he,hr.complete,le_rfl⟩

theorem of_adaptive [Nonempty D] (ha : Physical A') (hL : Adaptive D cap S L)
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) (hp : demand perfect (accept L.target T) η)
    (hr : Responds L T A' η) (hn : ∀ y, L.length y ≤ n) :
    ∃ (H : Type) (U : Campaign D H cap S),
      U.Hard n ∧ U.Correct A' (accept L.target T) η ∧
      demand perfect (accept L.target T) η ∧ Tendsto U.cost atTop (𝓝 L.cost) := by
  have h : Realized cap S n (fun J => accept (L.output J) T) (costOn L) :=
    ⟨Y,inferInstance,L,T,hL,ht,hn,fun _ _ => ⟨rfl,rfl⟩⟩
  obtain ⟨H,U,hu,he⟩ := runs_iff.mpr h
  have h₀ := he _ (unitary_channel (1:Mat D) (by simp))
  have hc : U.cost n = L.cost := congrArg Prod.snd h₀
  refine ⟨H,U,hu,(hu.correct_iff ha).mpr ⟨congrArg Prod.fst h₀,fun J hj => ?_⟩,hp,?_⟩
  · exact (congrArg Prod.fst (he J (ha J hj))).trans_le (hr J hj)
  exact hc ▸ hu.cost

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
