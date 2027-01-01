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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedEndpoints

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

variable {E₀ : Events} {B₀ : Register} {C₀ : E₀.X → Register}
  {N : Instrument B₀ E₀ C₀} {F₀ : ∀ x, Reply D (C₀ x).X n}

/-- Draw in the companion construction. -/
structure Draw {B : Register} {E : Events} {C : E.X → Register}
    (N : Instrument B E C) (F : ∀ x, Reply D (C x).X n) where
  /-- `Draw.Key` has type `Type`. -/
  Key : Type
  /-- `Draw.labels` has type `Fintype Key`. -/
  labels : Fintype Key
  /-- `Draw.slot` has type `Key → E.X`. -/
  slot : Key → E.X
  /-- `Draw.good` has type `∀ i, E.good (slot i)`. -/
  good : ∀ i, E.good (slot i)
  /-- `Draw.factor` has type `∀ i, N.rank (slot i)`. -/
  factor : ∀ i, N.rank (slot i)
  /-- `Draw.weight` has type `Key → ℝ`. -/
  weight : Key → ℝ
  /-- `Draw.positive` has type `∀ i, 0 < weight i`. -/
  positive : ∀ i, 0 < weight i
  /-- `Draw.complete` has type `Complete (fun i => √(weight i) • N.factors (slot i) (factor
  i))`. -/
  complete : Complete (fun i => √(weight i) • N.factors (slot i) (factor i))
  /-- `Draw.response` in the companion construction. -/
  response : ∀ P : Mat B.X, P.PosSemidef → ∀ K, (∀ j, Channel (K j)) →
    (∑ i, F (slot i) (push (√(weight i) • N.factors (slot i) (factor i)) P) K) = N.run F P K

attribute [instance] Draw.labels

/-- `Draw.op` is given by `√(U.weight i) • N.factors (U.slot i) (U.factor i)`. -/
def Draw.op (U : Draw N F₀) (i : U.Key) : Matrix (C₀ (U.slot i)).X B₀.X ℂ :=
  √(U.weight i) • N.factors (U.slot i) (U.factor i)

theorem select (hv : N.Valid) (hm : N.Recorded F₀)
    (hf : ∀ x, E₀.good x → Reduced cap S fresh s (F₀ x)) : Nonempty (Draw N F₀) := by
  obtain ⟨I,ii,b,w,hb,hw,h₁,h₂⟩ :=
    Reply.Recorded.sample hm E₀.full hv.integrable hv.total hf
  let X := Σ i, N.rank (b i)
  let V : ∀ z : X, Matrix (C₀ (b z.1)).X B₀.X ℂ := fun z => √(w z.1) • N.factors (b z.1) z.2
  have hu : Complete V := by
    unfold Complete X
    rw [Fintype.sum_sigma,← h₁]
    refine sum_congr rfl fun i _ => ?_
    change effect (fun j => √(w i) • N.factors (b i) j) = _
    exact weighted_effect (N.factors (b i)) (hw i).le
  refine ⟨⟨X,inferInstance,fun z => b z.1,fun z => hb z.1,fun z => z.2,
    fun z => w z.1,fun z => hw z.1,hu,?_⟩⟩
  intro P hp K hk
  refine Eq.trans ?_ (h₂ P hp K hk)
  unfold X
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨G,hG,he⟩ := hf (b i) (hb i)
  rw [he _ (pass_pos _ hp) K hk,← resolved (N.factors (b i)) P hG.form K (hw i).le]
  exact sum_congr rfl fun j _ => he _ (push_psd _ hp) _ hk

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
