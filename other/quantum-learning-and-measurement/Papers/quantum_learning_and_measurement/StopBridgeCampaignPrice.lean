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

public import Papers.quantum_learning_and_measurement.StopBridgeCampaignLimit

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

variable {A' : Mat (D × D) → Prop}

/-- `Correct` is given by `Tendsto (U.approval (choiOp 1)) atTop (𝓝 p) ∧ ∀ J, A J → ∃ q, 1-η ≤ q ∧
Tendsto (U.rejected J) atTop (𝓝 q)`. -/
def Correct (A : Mat (D × D) → Prop) (p η : ℝ) :=
  Tendsto (U.approval (choiOp 1)) atTop (𝓝 p) ∧
    ∀ J, A J → ∃ q, 1-η ≤ q ∧ Tendsto (U.rejected J) atTop (𝓝 q)

theorem correct (hp : Physical A') (hc : U.Correct A' p η) :
    U.law.target.approval = p ∧ U.law.Reliable A' η :=
  ⟨tendsto_nhds_unique U.acceptance_limit hc.1,U.stream.reliable hp hc.2⟩

theorem finite (hc : Tendsto U.cost atTop (𝓝 c)) :
    U.law.target.finite ∧ U.law.target.mean = c := by
  have he := tendsto_nhds_unique U.cost_limit (ENNReal.tendsto_ofReal hc)
  have ht := price_finite _ (he.symm ▸ ENNReal.ofReal_ne_top)
  have h₀ := ge_of_tendsto hc (Eventually.of_forall fun n => by
    rw [cost_eq];exact U.law.target.consumed_nonneg n)
  rw [U.law.target.expected_eq ht] at he
  exact ⟨ht,(ENNReal.ofReal_eq_ofReal_iff (U.law.target.mean_nonneg ht) h₀).mp he⟩

theorem lower (hs : Standard A' ε) (hp : Physical A') (hr : reliable p η)
    (ha : U.Correct A' p η) (hc : Tendsto U.cost atTop (𝓝 c)) :
    max (dim D / ε) (dim D / (ε^2 * (1 + S/dim D))) * log (1/η) ≤ 32400 * exp 1 * c := by
  obtain ⟨ht,he⟩ := U.finite hc
  obtain ⟨h₁,h₂⟩ := U.correct hp ha
  rw [← he,show 32400 * exp 1 = 6 * Resources.constant by rw [Resources.constant];ring]
  exact (Stops.horizon U.truncates hp h₂).confidence hs (h₁ ▸ hr) ht

theorem arbitrary (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : reliable p η) (ha : U.Correct (ChannelFault D ε) p η) (hc : Tendsto U.cost atTop (𝓝 c)) :
    max (dim D / ε) (dim D / (ε^2 * (1 + S/dim D))) * log (1/η) ≤ 32400 * exp 1 * c :=
  U.lower (Standard.channels hd he he') physical_channels hr ha hc

theorem unitary (ho : ordinary D ε) (hr : reliable p η)
    (ha : U.Correct (UnitFault D ε) p η) (hc : Tendsto U.cost atTop (𝓝 c)) :
    max (dim D / ε) (dim D / (ε^2 * (1 + S/dim D))) * log (1/η) ≤ 32400 * exp 1 * c :=
  U.lower (Standard.gates ho) physical_gates hr ha hc

theorem exceptional (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : Arc.errors p η) (ha : U.Correct (UnitFault D ε) p η) (hc : Tendsto U.cost atTop (𝓝 c)) :
    1 + log (1/η) / log (1/(1-ε^2)) ≤ 363 * c := by
  obtain ⟨ht,hm⟩ := U.finite hc
  obtain ⟨h₁,h₂⟩ := U.correct physical_gates ha
  rw [← hm]
  exact Stops.exceptional U.truncates hd he he' (h₁ ▸ hr) h₂ ht

end Campaign
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
