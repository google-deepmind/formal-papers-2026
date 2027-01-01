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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceTrial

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
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}

variable (ht : Tᴴ * T = 1) (b : Bool) (n : ℕ)

theorem preserves {k : ℕ} (hw : U.Width k) : (truncate ht U b n).Width k := by
  let W := design U b
  intro a ha u hg
  exact hw a.1.2 (W.live (a:=W.up (n,U.root)) (a':=a) ha).hit (W.choose a.1 u.1)
    (W.use_active (j:=a.1) (i:=u.1) hg)

theorem limited (hw : U.Fits w₀) : Price.limited (truncate ht U b n) w₀ :=
  fun _ h => preserves ht b n (hw _ h)

theorem paths (F : List ℕ → Prop)
    (hf : ∀ h, U.loop.Live U.root h → U.loop.fresh h = true →
      ∀ cuts, U.loop.Stretch h cuts → F cuts) :
    let R := truncate ht U b n
    ∀ a, R.board.loop.Hit R.root a → R.board.fresh a = true →
      ∀ cuts, R.board.loop.Walk a cuts → F cuts := by
  let W := design U b
  intro R a ha hfresh cuts hc
  exact hf a.1.2 (W.live (a:=W.up (n,U.root)) (a':=a) ha)
    hfresh cuts (W.stretch (a:=a) hc)

theorem literal (hl : U.Literal l) : (truncate ht U b n).Literal l :=
  paths ht b n (U:=U) (l.Fits D) fun j hj hf cuts hc => hl j hj.hit hf cuts hc.walk

theorem charged (hs : U.Charged S) : (truncate ht U b n).Charged S :=
  paths ht b n (U:=U) (fun cuts => spend (level D) cuts ≤ S)
    fun j hj hf cuts hc => hs j hj.hit hf cuts hc.walk

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
