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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedPaths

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

open Loop

namespace Board
variable {M : Board D} {h : M.History} {x : M.Choice h} {y : M.Result h x}
  {P : M.State h} {Q : M.Output h x}

namespace Trial
open Known
variable {T : Mat D} {A : Mat (D × D) → Prop} {R : Trial T} {l : Limit}
  {perfect : Bool} {w : Option ℕ}


theorem channels (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : reliable p η)
    (hc : R.Correct (noise T ε) p η) :
    ENNReal.ofReal ((dim D / ε) * log (1 / η)) ≤ ENNReal.ofReal (72 * π) * R.expected ∧
    ∀ S, R.Charged S → ENNReal.ofReal (Resources.cost (dim D) S ε * log (1/η)) ≤
      ENNReal.ofReal (6 * Resources.constant) * R.expected := by
  rw [R.expected_eq ht]
  have hf := (R.correct_iff ht (A:=noise T ε) (fun _ h => h.1)).mp hc
  exact ⟨noise_free ht hd he he' hr hf,fun _ hs => channel_lower ht hd he he' hs hr hf⟩

theorem unitaries (ht : Tᴴ * T = 1) (ho : ordinary D ε)
    (hr : reliable p η) (hc : R.Correct (gates T ε) p η) :
    ENNReal.ofReal ((dim D / ε) * log (1 / η)) ≤ ENNReal.ofReal (72 * π) * R.expected ∧
    ∀ S, R.Charged S → ENNReal.ofReal (Resources.cost (dim D) S ε * log (1/η)) ≤
      ENNReal.ofReal (6 * Resources.constant) * R.expected := by
  rw [R.expected_eq ht]
  have hf := (R.correct_iff ht (A:=gates T ε) (fun _ h => (Minimax.gate_noise h).1)).mp hc
  exact ⟨gates_free ht ho hr hf,fun _ hs => unitary_lower ht ho hs hr hf⟩

theorem special (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (he : 1 / 2 < ε)
    (he' : ε ≤ 1) (hr : Arc.errors p η) (hc : R.Correct (gates T ε) p η) :
    ENNReal.ofReal (Arc.cost ε η) ≤ ENNReal.ofReal 363 * R.expected := by
  rw [R.expected_eq ht]
  exact special_free ht hd he he' hr
    ((R.correct_iff ht (A:=gates T ε) (fun _ h => (Minimax.gate_noise h).1)).mp hc)

end Trial
end Board
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
