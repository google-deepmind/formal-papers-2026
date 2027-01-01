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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineTwo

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
variable {b k L : ℕ} {Q : ℝ} {perfect : Bool} {M : Set ℝ}


open Build.Coin

theorem Runs.correct (hr : Runs cap S n P₀ C₀) (ha : Physical A') (ht : P₀ (choiOp 1) = p)
    (hf : ∀ J, A' J → P₀ J ≤ η) :
    ∃ (H : Type) (U : Campaign D H cap S), U.Hard n ∧ U.Correct A' p η ∧
      ∀ J, Channel J → Tendsto (fun m => (U.stream.book J m true).2) atTop (𝓝 (C₀ J)) := by
  obtain ⟨H,U,h,he⟩ := hr
  refine ⟨H,U,h,(h.correct_iff ha).mpr ⟨?_,?_⟩,?_⟩
  · exact (congrArg Prod.fst (he _ (unitary_channel _ (by simp)))).trans ht
  · exact fun J hj => (congrArg Prod.fst (he J (ha J hj))).trans_le (hf J hj)
  intro J hj
  exact tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hm =>
    congrArg Prod.snd ((h.stable hj hm).2.1.trans (he J hj)).symm

/-- `disproves` in the companion construction. -/
def disproves (D : Type) [Fintype D] [DecidableEq D] (ε c : ℝ) :=
  ∃ (H : Type) (U : Campaign D H (Fintype.card D) (full D (size ε))) (η μ : ℝ),
    U.Hard (size ε) ∧ U.Correct (ChannelFault D ε) 1 η ∧
    Tendsto U.cost atTop (𝓝 μ) ∧ 1 ≤ μ ∧ μ ≤ 2 ∧ 0 < η ∧ η < 1 ∧
    c * (μ^2 * ε^2 / dim D) < -log η

theorem physical_refutation [Nonempty D] (h : refutes D ε c) : disproves D ε c := by
  obtain ⟨P,η,μ,hP,ht,hf,hh⟩ := h
  obtain ⟨H,U,hU,he,hc⟩ := (runs_iff.mpr hP).correct physical_channels ht hf
  exact ⟨H,U,η,μ,hU,he,hc _ (unitary_channel _ (by simp)),hh⟩

theorem coin (hc : 0 ≤ c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (D : Type) [Fintype D] [DecidableEq D],
      2 ≤ Fintype.card D → disproves D ε c := by
  filter_upwards [eventual_refutation hc] with ε h D _ _ hd
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  exact physical_refutation (h D hd)

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
