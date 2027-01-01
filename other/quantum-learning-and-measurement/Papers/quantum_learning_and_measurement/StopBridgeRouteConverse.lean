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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteHard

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


theorem finite (ht : Tendsto U.cost atTop (𝓝 c)) :
    hc.stream.law.target.finite ∧ hc.stream.law.target.mean = c := by
  have he := tendsto_nhds_unique hc.cost_limit (ENNReal.tendsto_ofReal ht)
  have hf := price_finite _ (he.symm ▸ ENNReal.ofReal_ne_top)
  have h₀ := ge_of_tendsto ht (Eventually.of_forall fun n => by
    rw [hc.cost_eq];exact hc.stream.law.target.consumed_nonneg n)
  rw [hc.stream.law.target.expected_eq hf] at he
  exact ⟨hf,(ENNReal.ofReal_eq_ofReal_iff (hc.stream.law.target.mean_nonneg hf) h₀).mp he⟩

theorem entropy (hs : Standard A' ε) (ha : Physical A') (hr : reliable p η)
    (h : U.Correct A' p η)
    (ht : Tendsto (fun n => ENNReal.ofReal (U.cost n)) atTop (𝓝 R₀)) :
    ENNReal.ofReal (Resources.cost (dim D) S ε * binary p η) ≤
      ENNReal.ofReal Resources.constant * R₀ := by
  obtain ⟨hp,hq⟩ := hc.correct ha h
  rw [← tendsto_nhds_unique hc.cost_limit ht,← hp]
  exact Stops.infinite_allowed hc.truncates hs ha (hp ▸ hr) hq

theorem lower (hs : Standard A' ε) (ha : Physical A') (hr : reliable p η)
    (h : U.Correct A' p η) (ht : Tendsto U.cost atTop (𝓝 c)) :
    Resources.cost (dim D) S ε * log (1/η) ≤ 6 * Resources.constant * c := by
  obtain ⟨hf,he⟩ := hc.finite ht
  obtain ⟨hp,hq⟩ := hc.correct ha h
  rw [← he]
  exact (Stops.horizon hc.truncates ha hq).confidence hs (hp ▸ hr) hf

theorem exceptional (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : Arc.errors p η) (h : U.Correct (UnitFault D ε) p η)
    (ht : Tendsto U.cost atTop (𝓝 c)) : Arc.cost ε η ≤ 363 * c := by
  obtain ⟨hf,hm⟩ := hc.finite ht
  obtain ⟨hp,hq⟩ := hc.correct physical_gates h
  rw [← hm]
  exact Stops.exceptional hc.truncates hd he he' (hp ▸ hr) hq hf

theorem misses (hard : U.Hard n) (ha : Physical A') (h : U.Correct A' 1 η) :
    η ∈ Risk.misses A' k n S := by
  obtain ⟨hp,hr⟩ := hc.hard_correct hard ha h
  exact (hc.truncates n).risk ha ((hc.stream.approval _ _).trans hp)
    (fun J hj => (hc.stream.approval _ _).trans_le (hr J hj))

end Capped
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
