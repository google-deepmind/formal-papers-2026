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

public import Papers.quantum_learning_and_measurement.StopBridgePathEndpoints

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

variable {P : Family D}


open Build.Weak

theorem wide [Nonempty D] (ha : ∀ J, A' J → ChannelFault D ε J)
    (he : 0 < ε) (he' : ε ≤ 1) :
    miss (dim D) ∈ errors A' (amount ε) (registers D (Fintype.card D+1)) := by
  obtain ⟨hn,hl,_⟩ := bounds he he'
  obtain ⟨P,hP,hp,hh⟩ := Finite.unconstrained (D:=D) hn he he'
  refine errors_of_literal (consume ha hn le_rfl (by positivity)
    (le_refl _) ⟨P,hP,hp,?_⟩)
  exact fun J hj hf => (hh J hj hf).trans (exp_le_exp.mpr (neg_le_neg (gain dim_pos hl)))

theorem narrow [Nonempty D] (ha : ∀ J, A' J → ChannelFault D ε J)
    (he : 0 < ε) (he' : ε ≤ 1) :
    miss (dim D) ∈ errors A' (amount (ε^2)) (registers D 2) := by
  have hp := dim_pos (n:=D)
  obtain ⟨hn,hl,_⟩ := bounds (sq_pos_of_pos he) (show ε^2 ≤ 1 by nlinarith)
  obtain ⟨P,hP,hp₀,hh⟩ := every_budget (D:=D) (k:=1) (L:=1) hn Nat.one_pos
    (le_refl (0:ℝ)) (by simp) Fintype.card_pos he he'
  refine errors_of_literal (consume ha Nat.one_pos (show 1 ≤ Fintype.card D from Fintype.card_pos)
    (le_refl (0:ℝ)) (by simp) ⟨P,hP,hp₀,?_⟩)
  intro J hj hf
  apply (hh J hj hf).trans
  apply exp_le_exp.mpr
  apply neg_le_neg
  rw [Resources.score,le_div_iff₀ (by norm_num : (0:ℝ) < 1752193),
    div_mul_eq_mul_div,one_mul]
  have h₀ : Risk.trimmed 0 (amount (ε^2)) 1 = 0 := min_eq_left (by positivity)
  rw [h₀,zero_div,add_zero,mul_one]
  refine le_min ((div_le_div_iff_of_pos_right hp).mpr ?_) ((div_le_div_iff_of_pos_right hp).mpr hl)
  exact hl.trans (mul_le_mul_of_nonneg_left (by nlinarith : ε^2 ≤ ε) (Nat.cast_nonneg _))

end Path
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
