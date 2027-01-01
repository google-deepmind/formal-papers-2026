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

public import Papers.quantum_learning_and_measurement.StopBridgeDensityKernel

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

variable [MeasurableSpace (Entry M)] [MeasurableSpace (Packet M)]


namespace Observable

variable (obs : Observable M) (l : Legal cap S M) (hf : M.fresh h = true)
  (hb : M.credit h ≤ S) (hp : P.PosSemidef) (ht : P.trace = 1)
  (hs : Tendsto (done (M.logbook h P (choiOp 1))) atTop (𝓝 1))

/-- `campaign` is given by `⟨M,l,obs.measured,h,hf,hb,P,hp,ht,hs⟩`. -/
def campaign (obs : Observable M) (l : Legal cap S M) (hf : M.fresh h = true)
    (hb : M.credit h ≤ S) (hp : P.PosSemidef) (ht : P.trace = 1)
    (hs : Tendsto (done (M.logbook h P (choiOp 1))) atTop (𝓝 1)) :
    Campaign D H cap S :=
  ⟨M,l,obs.measured,h,hf,hb,P,hp,ht,hs⟩

include obs l hf hb hp ht hs

theorem truncates : (obs.campaign l hf hb hp ht hs).law.Truncates cap S :=
  Campaign.truncates _

theorem price {A : Mat (D × D) → Prop} (hA : Physical A) (hε : Standard A ε)
    (hr : reliable p η)
    (ha : Tendsto (fun n => (M.logbook h P (choiOp 1) n true).1) atTop (𝓝 p))
    (he : ∀ J, A J → ∃ q, 1 - η ≤ q ∧
      Tendsto (fun n => (M.logbook h P J n false).1) atTop (𝓝 q))
    (hc : Tendsto (fun n => (M.logbook h P (choiOp 1) n true).2) atTop (𝓝 c)) :
    max (dim D / ε) (dim D / (ε^2 * (1 + S/dim D))) * log (1/η) ≤ 32400 * exp 1 * c :=
  (obs.campaign l hf hb hp ht hs).lower hε hA hr ⟨ha,he⟩ hc

theorem exceptional (hd : Fintype.card D = 2) (hε : 1 / 2 < ε) (hε' : ε ≤ 1)
    (hr : Arc.errors p η)
    (ha : Tendsto (fun n => (M.logbook h P (choiOp 1) n true).1) atTop (𝓝 p))
    (he : ∀ J, UnitFault D ε J → ∃ q, 1 - η ≤ q ∧
      Tendsto (fun n => (M.logbook h P J n false).1) atTop (𝓝 q))
    (hc : Tendsto (fun n => (M.logbook h P (choiOp 1) n true).2) atTop (𝓝 c)) :
    1 + log (1/η) / log (1/(1-ε^2)) ≤ 363 * c :=
  (obs.campaign l hf hb hp ht hs).exceptional hd hε hε' hr ⟨ha,he⟩ hc

end Observable
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
