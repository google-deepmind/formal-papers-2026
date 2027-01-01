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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownTruncate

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


theorem finite (hs : Standard A ε) (hp : Physical A) (hr : reliable p η)
    (h : Z₀.Correct A p η) (n : ℕ) (hn : η ≤ Z₀.stream.law.target.accepted n) :
    (dim D / ε) * binary (Z₀.stream.law.target.accepted n) η ≤
      12 * π * Z₀.stream.law.target.consumed n := by
  obtain ⟨Y,_,L,W,hL,hW,ha,hc,hu,_⟩ := truncate hp h n
  rw [← ha] at hn ⊢
  exact (hL.linear hs hW hr.interior hn hu).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))

theorem entropy (hs : Standard A ε) (hp : Physical A) (hr : reliable p η)
    (h : Z₀.Correct A p η) :
    ENNReal.ofReal ((dim D / ε) * binary p η) ≤
      ENNReal.ofReal (12 * π) * Z₀.stream.law.target.expected := by
  rw [← accept_eq h]
  exact Z₀.stream.law.target.entropy_limit ((accept_eq h).symm ▸ hr)
    (by positivity) (finite hs hp hr h)

theorem finite_mean (hc : 0 < c) (hf : G₀.finite → p ≤ c * G₀.mean) :
    ENNReal.ofReal p ≤ ENNReal.ofReal c * G₀.expected := by
  by_cases he : G₀.expected = ∞
  · rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top
  have ht := price_finite G₀ he
  rw [G₀.expected_eq ht,← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal (hf ht)

theorem linear (hs : Standard A ε) (hp : Physical A) (hr : reliable p η)
    (h : Z₀.Correct A p η) :
    ENNReal.ofReal ((dim D / ε) * log (1 / η)) ≤
      ENNReal.ofReal (72 * π) * Z₀.stream.law.target.expected := by
  rw [show 72 * π = 6 * (12 * π) by ring]
  have hd : 0 < dim D := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hs.size)
  apply finite_mean (by positivity)
  exact fun ht => Z₀.stream.law.target.log_real ((accept_eq h).symm ▸ hr) (by positivity)
    (div_nonneg hd.le hs.range.le) ht (finite hs hp hr h)

theorem special (hd : 2 ≤ Fintype.card D) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : Arc.errors p η) (h : Z₀.Correct (UnitFault D ε) p η) :
    ENNReal.ofReal (Arc.cost ε η) ≤ ENNReal.ofReal 363 * Z₀.stream.law.target.expected :=
  finite_mean (by norm_num) fun ht =>
    Arc.expected (paths physical_gates h unit_includes) hd he he' ((accept_eq h).symm ▸ hr) ht

end Free
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
