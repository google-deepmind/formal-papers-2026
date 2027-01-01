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

public import Papers.quantum_learning_and_measurement.StopBridgeObservablePrice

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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}

variable {H : Type}

namespace Loop
variable {M : Loop D H} {h : H} {x : (M.choice h).X} {P : M.State h}

namespace Campaign
variable (U : Campaign D H cap S)

variable {A' : Mat (D × D) → Prop} {C : ℝ≥0∞}

theorem entropy (hs : Standard A' ε) (hp : Physical A') (hr : reliable p η)
    (ha : U.Correct A' p η) (hc : Tendsto (fun n => ENNReal.ofReal (U.cost n)) atTop (𝓝 C)) :
    ENNReal.ofReal (Resources.cost (dim D) S ε * binary p η) ≤
      ENNReal.ofReal Resources.constant * C := by
  obtain ⟨ht,hq⟩ := U.correct hp ha
  rw [← tendsto_nhds_unique U.cost_limit hc,← ht]
  exact Stops.infinite_allowed U.truncates hs hp (ht ▸ hr) hq

theorem extended (hs : Standard A' ε) (hp : Physical A') (hr : reliable p η)
    (ha : U.Correct A' p η) (hc : Tendsto (fun n => ENNReal.ofReal (U.cost n)) atTop (𝓝 C)) :
    ENNReal.ofReal (Resources.cost (dim D) S ε * log (1/η)) ≤
      ENNReal.ofReal (6 * Resources.constant) * C := by
  have ht := U.entropy hs hp hr ha hc
  have hm := U.law.target.approval_mem
  rw [(U.correct hp ha).1] at hm
  have hc₀ : 0 ≤ Resources.cost (dim D) S ε := by
    have hD : 0 ≤ dim D := by unfold dim;positivity
    have hS := U.budget_nonneg
    have he := hs.range
    exact le_max_of_le_left (show 0 ≤ Resources.linear (dim D) ε from div_nonneg hD he.le)
  refine le_trans (ENNReal.ofReal_le_ofReal
    (show Resources.cost (dim D) S ε * log (1/η) ≤
      6 * (Resources.cost (dim D) S ε * binary p η) from ?_)) ?_
  · linarith only [mul_le_mul_of_nonneg_left (hr.log_loss hm) hc₀]
  · rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),mul_assoc]
    exact mul_le_mul' le_rfl ht

end Campaign
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
