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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteExperiment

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

namespace Capped
variable (hc : U.Capped k S)
include hc


theorem correct (ha : Physical A') (h : U.Correct A' p η) :
    hc.stream.law.target.approval = p ∧ hc.stream.law.Reliable A' η := by
  have ht : U.approval (choiOp 1) = hc.stream.law.target.accepted :=
    funext fun n => (hc.stream.approval n _).symm
  exact ⟨tendsto_nhds_unique (ht.symm ▸ hc.stream.law.target.accepted_limit) h.1,
    hc.stream.reliable ha h.2⟩

theorem cost_eq (n : ℕ) : U.cost n = hc.stream.law.target.consumed n :=
  (hc.stream.charge n (unitary_channel (1:Mat D) (by simp))).symm.trans
    (hc.stream.law.target_charge n)

theorem cost_limit :
    Tendsto (fun n => ENNReal.ofReal (U.cost n)) atTop (𝓝 hc.stream.law.target.expected) := by
  simp only [hc.cost_eq]
  exact charge_limit _

theorem cost_le (n : ℕ) : U.cost n ≤ n := by
  obtain ⟨Y,iY,L,T,hL,_,hn,he⟩ := hc.truncates n
  rw [hc.cost_eq,← hc.stream.law.target_charge,← (he _ (unitary_channel _ (by simp))).2]
  exact hL.valid.cost_le hn

theorem stable (hard : U.Hard n) (hj : Channel J) (hm : n ≤ m) :
    done (U.book J) m = 1 ∧ U.book J m true = U.book J n true ∧
      U.rejection J m = U.rejection J n :=
  (hc.valid hj).stable (hard J hj) hm

theorem fixed_cost (hard : U.Hard n) : Tendsto U.cost atTop (𝓝 (U.cost n)) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hm =>
    congrArg Prod.snd (hc.stable hard (unitary_channel 1 (by simp)) hm).2.1.symm

theorem hard_correct (hard : U.Hard n) (ha : Physical A') (h : U.Correct A' p η) :
    U.approval (choiOp 1) n = p ∧ ∀ J, A' J → U.approval J n ≤ η := by
  constructor
  · exact tendsto_nhds_unique (tendsto_const_nhds.congr' <|
      (eventually_ge_atTop n).mono fun _ hm =>
        congrArg Prod.fst (hc.stable hard (unitary_channel 1 (by simp)) hm).2.1.symm) h.1
  intro J hj
  obtain ⟨q,hq,hq'⟩ := h.2 J hj
  have ht : Tendsto (U.rejection J) atTop (𝓝 (U.rejection J n)) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hm =>
      (hc.stable hard (ha J hj) hm).2.2.symm
  have he : U.approval J n + U.rejection J n = 1 := hard _ (ha J hj)
  linarith only [he,hq,tendsto_nhds_unique ht hq']

end Capped
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
