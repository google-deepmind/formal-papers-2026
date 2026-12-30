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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownUnlimited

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


theorem cost_eq (Z : Experiment D H) (n : ℕ) :
    Z.cost n = Z.stream.law.target.consumed n :=
  (Z.stream.charge n (unitary_channel (1:Mat D) (by simp))).symm.trans
    (Z.stream.law.target_charge n)

theorem cost_limit (Z : Experiment D H) :
    Tendsto (fun n => ENNReal.ofReal (Z.cost n)) atTop (𝓝 Z.stream.law.target.expected) := by
  simp only [cost_eq]
  exact charge_limit _

theorem count (Z : Experiment D H) (n : ℕ) : 0 ≤ Z.cost n ∧ Z.cost n ≤ n := by
  obtain ⟨Y,_,L,W,hL,_,hn,he⟩ := Experiment.realized Z.any n
  have h₁ : L.cost = Z.cost n := (he _ (unitary_channel (1:Mat D) (by simp))).2
  rw [← h₁]
  exact ⟨hL.valid.cost_nonneg,hL.valid.cost_le hn⟩

theorem TestLimit (ht : Tᴴ * T = 1) (U : Test T H) :
    Tendsto (fun n => ENNReal.ofReal (U.cost n)) atTop (𝓝 U.expected) := by
  let q := (noise_pair ht 0).backward
  rw [← q.expected U,← q.cost U]
  exact cost_limit (experiment (q.pull U))

theorem count_limit (ht : Tᴴ * T = 1) (U : Test T H) (n : ℕ) :
    0 ≤ U.cost n ∧ U.cost n ≤ n := by
  let q := (noise_pair ht 0).backward
  rw [← q.cost U]
  exact count (experiment (q.pull U)) n

theorem stopping (ht : Tᴴ * T = 1) (h : U.By n) :
    U.expected = ENNReal.ofReal (U.cost n) ∧ U.expected ≤ ENNReal.ofReal n := by
  let q := (noise_pair ht 0).backward
  have hh : (experiment (q.pull U)).By n := q.ends h
  have hlim : Tendsto U.cost atTop (𝓝 (U.cost n)) := by
    rw [← q.cost U]
    exact hh.hard.cost
  have he := tendsto_nhds_unique (TestLimit ht U) (ENNReal.tendsto_ofReal hlim)
  exact ⟨he,he.trans_le (ENNReal.ofReal_le_ofReal (count_limit ht U n).2)⟩

theorem limit_iff (ht : Tᴴ * T = 1) (hc : 0 ≤ c) :
    Tendsto U.cost atTop (𝓝 c) ↔ U.expected = ENNReal.ofReal c := by
  refine ⟨fun h => tendsto_nhds_unique (TestLimit ht U) (ENNReal.tendsto_ofReal h),fun h => ?_⟩
  have hh := (ENNReal.tendsto_toReal (h.symm ▸ ENNReal.ofReal_ne_top)).comp (TestLimit ht U)
  rw [h,ENNReal.toReal_ofReal hc] at hh
  exact hh.congr' (Eventually.of_forall fun n => ENNReal.toReal_ofReal (count_limit ht U n).1)

end Free
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
