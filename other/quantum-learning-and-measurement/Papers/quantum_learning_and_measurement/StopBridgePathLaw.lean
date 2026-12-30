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

public import Papers.quantum_learning_and_measurement.StopBridgePathRate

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

variable {l : Limit} {M : Set ℝ}

open Phase.Certification.Finite
open Engine.Machine

namespace Path


/-- `Law` in the companion construction. -/
def Law (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit) (k : ℕ) (S ε η : ℝ) :=
  let v := Resources.cost (dim D) S ε * log (1/η)
  costBand v (fixed perfect A l η) ∧ costBand v (costs perfect A l η) ∧
    ∀ n, 0 < n → Build.band (Build.scale D n k S ε) (misses A l n)

theorem lifetime (hv : l.Valid) (hs : Standard A' ε)
    (ha : ∀ J, A' J → ChannelFault D ε J) (hr : allowed perfect η) :
    Law perfect A' l (l.size D) (l.room D) ε η :=
  ⟨mean_between hv hs ha hr (Set.Subset.refl _) (fixed_subset.trans costs_subset),
    mean_between hv hs ha hr fixed_subset costs_subset,
    fun _ hn => every hv hs ha hn⟩

theorem variable_levels (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hb : 0 < b) (hl : 0 < L) (hR : 0 ≤ R) (hr : allowed perfect η) :
    let k := min (b-1) (Fintype.card D)
    Law perfect A' ⟨b,L,false,R⟩ k (min R (((L-1:ℕ):ℝ)*k)) ε η :=
  lifetime (l:=⟨b,L,false,R⟩) ⟨hb,hl,hR⟩ hs ha hr

theorem fixed_levels (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hb : 0 < b) (hl : 0 < L) (hr : allowed perfect η) :
    let k := min (b-1) (Fintype.card D)
    let S := ((L-1:ℕ):ℝ)*k
    Law perfect A' ⟨b,L,false,S⟩ k S ε η := by
  let k := min (b-1) (Fintype.card D)
  have hS : 0 ≤ ((L-1:ℕ):ℝ)*k := by positivity
  simpa only [k,min_self] using variable_levels hs ha hb hl hS hr

theorem bit_levels (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hb : 0 < b) (hl : 0 < L) (hq : 0 ≤ Q) (hr : allowed perfect η) :
    let k := min (b-1) (Fintype.card D)
    Law perfect A' ⟨b,L,true,Q⟩ k (k * min (((L-1:ℕ):ℝ)) (Q / Bits.bits (k+1))) ε η :=
  lifetime (l:=⟨b,L,true,Q⟩) ⟨hb,hl,hq⟩ hs ha hr

theorem channels (hv : l.Valid) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) {perfect : Bool} (hr : Build.allowed perfect η) :
    Law perfect (ChannelFault D ε) l (l.size D) (l.room D) ε η :=
  lifetime hv (Standard.channels hd he he') (fun _ h => h) hr

theorem gates (hv : l.Valid) (ho : ordinary D ε)
    {perfect : Bool} (hr : Build.allowed perfect η) :
    Law perfect (UnitFault D ε) l (l.size D) (l.room D) ε η :=
  lifetime hv (Standard.gates ho) Build.unit_fault hr

theorem literal_uncharged :
    U.Literal (uncharged D b L) ↔ ∀ h, U.loop.Hit U.root h → U.loop.fresh h = true →
      ∀ cuts, U.loop.Walk h cuts → cuts.length ≤ L ∧ ∀ j ∈ cuts, j ≤ b := by
  constructor
  · exact fun h j hj hf p hp => ⟨(h j hj hf p hp).1,(h j hj hf p hp).2.1⟩
  intro h j hj hf p hp
  refine no_extra_charge ?_ (h j hj hf p hp).1 (h j hj hf p hp).2
  cases hp with
  | nil => exact .inl rfl
  | last => exact .inr ⟨[],by simp [width,hf]⟩
  | next => exact .inr ⟨_,congrArg₂ List.cons (show U.loop.width j = 1 by simp [width,hf]) rfl⟩

end Path
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
