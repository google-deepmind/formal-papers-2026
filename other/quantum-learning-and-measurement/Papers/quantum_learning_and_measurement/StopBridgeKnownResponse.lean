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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownWorst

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


namespace Test

theorem coherent (U : Test T H) (hj : Channel J) : Coherent (U.book J) := by
  have h : U.loop.Bound U.root (Fintype.card D) := by
    refine ⟨U.core,U.measured,fun j _ _ _ _ => ?_⟩
    rw [← level_fee]
    exact min_le_right _ _
  exact h.coherent U.fresh U.positive U.unit hj

theorem nonneg (U : Test T H) (hj : Channel J) (b : Bool) (n : ℕ) :
    0 ≤ (U.book J n b).1 := by
  induction n with
  | zero => exact (U.coherent hj).first b
  | succ n ih => exact ih.trans (((U.coherent hj).next n).1 b)

theorem range (U : Test T H) (hj : Channel J) (n : ℕ) :
    U.approval J n ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨U.nonneg hj true n,?_⟩
  obtain ⟨_,hl,he⟩ := (U.coherent hj).next n
  unfold approval
  linarith only [hl,he,U.nonneg hj false n]

theorem By.total (he : U.By n) (hj : Channel J) :
    U.approval J n + U.rejection J n = 1 := by
  have heq : U.book J n = U.book J (n+1) := Ends.matching he U.initial J
  have ht := ((U.coherent hj).next n).2.2
  rw [← heq] at ht
  exact add_left_cancel ht

theorem By.limits (he : U.By n) (hj : Channel J) :
    Tendsto (U.approval J) atTop (𝓝 (U.approval J n)) ∧
    Tendsto (U.rejection J) atTop (𝓝 (U.rejection J n)) := by
  have hs {m : ℕ} (hm : n ≤ m) := (U.coherent hj).stable (n:=n) (he.total hj) hm
  exact ⟨tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun _ hm =>
      congrArg Prod.fst (hs hm).2.1.symm),
    tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun _ hm => (hs hm).2.2.symm)⟩

theorem By.correct (he : U.By n) (ht : Tᴴ * T = 1) (ha : Physical A) :
    U.Correct A p η ↔ U.approval (choiOp T) n = p ∧ ∀ J, A J → U.approval J n ≤ η := by
  have hh := he.limits (unitary_channel T ht)
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨tendsto_nhds_unique hh.1 h₁,fun J hj => ?_⟩
    obtain ⟨q,hq,hu⟩ := h₂ J hj
    have hj' := ha J hj
    linarith only [hq,tendsto_nhds_unique (he.limits hj').2 hu,he.total hj']
  rintro ⟨rfl,h₁⟩
  exact ⟨hh.1,fun J hj =>
    ⟨_,by linarith only [h₁ J hj,he.total (ha J hj)],(he.limits (ha J hj)).2⟩⟩

end Test
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
