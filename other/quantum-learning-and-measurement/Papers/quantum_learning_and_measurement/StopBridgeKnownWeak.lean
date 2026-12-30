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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownAverage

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

open Weak Asymptotics
variable {ι : Type} {l₀ : Filter ι} {e : ι → ℝ}


theorem Pair.includes [Nonempty D] (h₀ : Pair T A B) (ha : Physical B) :
    budgets T perfect A η w₀ ⊆ joint T perfect A η := by
  rw [h₀.budgets_eq,h₀.joint_eq]
  exact Experiment.Path.joint ha

theorem Pair.joint_weak (h₀ : Pair T A B) (hs : Standard B ε)
    (ha : ∀ J, B J → ChannelFault D ε J) :
    Weak.range ε (12*π) (joint T true A (miss (dim D))) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  have hd : 0 < dim D := dim_pos
  have hp : Physical B := fun J hj => (ha J hj).1
  rw [h₀.joint_eq]
  apply Weak.range_of (by positivity) hs.range hs.upper
  · exact Experiment.Path.joint hp (Experiment.Path.budgets_iff.mpr
      ⟨_,Experiment.Path.wide ha hs.range hs.upper,le_rfl⟩)
  rintro c ⟨n,F,hF,hf,hj,hn⟩
  have hm := Weak.in_range hd
  have hu := Product.joint_first hs hF hj hm.1 hm.2.le hf
  rw [Weak.confidence,show dim D / ε * (1 / dim D) = 1 / ε by field_simp] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hn (by positivity))

theorem Pair.width_weak (h₀ : Pair T A B) (hs : Standard B ε)
    (ha : ∀ J, B J → ChannelFault D ε J) :
    Weak.range ε (12*π)
      (budgets T true A (miss (dim D)) (some (Fintype.card D+1))) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  have hp : Physical B := fun J hj => (ha J hj).1
  have hh := h₀.joint_weak hs ha
  apply Weak.range_of (by positivity) hs.range hs.upper
  · rw [h₀.budgets_eq]
    exact Experiment.Path.budgets_iff.mpr
      ⟨_,Experiment.Path.wide ha hs.range hs.upper,le_rfl⟩
  intro x hx
  exact hh.2.1.trans (mul_le_mul_of_nonneg_left (csInf_le
    (show BddBelow (joint T true A (miss (dim D))) by
      refine ⟨0,?_⟩
      rintro _ ⟨n,_,_,_,_,hn⟩
      exact (Nat.cast_nonneg n).trans hn) (h₀.includes hp hx)) (by positivity))

end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
