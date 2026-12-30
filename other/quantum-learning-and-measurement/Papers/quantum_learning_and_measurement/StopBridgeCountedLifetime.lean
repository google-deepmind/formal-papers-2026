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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedRate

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

open Engine Engine.Machine Loop Loop.Known Build Phase.Certification.Finite Transfer Board
namespace Price
variable {A B : Mat (D × D) → Prop} {P₀ C₀ : Mat (D × D) → ℝ}
  {l : Limit} {T : Mat D} {k b : ℕ} {perfect : Bool} {M : Set ℝ} {w₀ : Option ℕ}

/-- `Law` in the companion construction. -/
def Law (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit)
    (k : ℕ) (S ε η : ℝ) :=
  let v := Resources.cost (dim D) S ε * log (1/η)
  costBand v (fixed T perfect A l η) ∧ costBand v (costs T perfect A l η) ∧
    ∀ n, 0 < n → Build.band (Build.scale D n k S ε) (misses T A l n)

theorem Target.lifetime (h₀ : Target T A B) (hv : l.Valid) (hs : Standard B ε)
    (ha : ∀ J, B J → ChannelFault D ε J) (hr : allowed perfect η) :
    Law T perfect A l (l.size D) (l.room D) ε η :=
  ⟨h₀.mean_between hv hs ha hr (Set.Subset.refl _) (hard_le h₀.unit),
    h₀.mean_between hv hs ha hr (hard_le h₀.unit) (Set.Subset.refl _),
    fun _ hn => h₀.every hv hs ha hn⟩

theorem channels (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    Law T perfect (noise T ε) l (l.size D) (l.room D) ε η :=
  (all_channels ht ε).lifetime hv (Standard.channels hd he he') (fun _ h => h) hr

theorem unitaries (ht : Tᴴ * T = 1) (hv : l.Valid) (ho : ordinary D ε)
    (hr : allowed perfect η) :
    Law T perfect (gates T ε) l (l.size D) (l.room D) ε η :=
  (all_unitaries ht ε).lifetime hv (Standard.gates ho) Build.unit_fault hr

theorem channel_budget (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hn : 0 < n) :
    Build.band (Build.scale D n (l.size D) (l.room D) ε) (misses T (noise T ε) l n) :=
  (all_channels ht ε).every hv (Standard.channels hd he he') (fun _ h => h) hn

theorem unitary_budget (ht : Tᴴ * T = 1) (hv : l.Valid) (ho : ordinary D ε) (hn : 0 < n) :
    Build.band (Build.scale D n (l.size D) (l.room D) ε) (misses T (gates T ε) l n) :=
  (all_unitaries ht ε).every hv (Standard.gates ho) Build.unit_fault hn

end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
