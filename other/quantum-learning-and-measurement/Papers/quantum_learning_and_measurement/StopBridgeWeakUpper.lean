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

public import Papers.quantum_learning_and_measurement.StopBridgeWeakCost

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

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}

variable {perfect : Bool}

namespace Weak


/-- `amount` is given by `⌈1752193 / x⌉₊`. -/
def amount (x : ℝ) := ⌈1752193 / x⌉₊

theorem bounds (he : 0 < ε) (he' : ε ≤ 1) :
    0 < amount ε ∧ 1752193 ≤ amount ε * ε ∧ (amount ε:ℝ) ≤ 1752194 / ε := by
  have hh : (0:ℝ) < 1752193 / ε := by positivity
  refine ⟨Nat.ceil_pos.mpr hh,(div_le_iff₀ he).mp (Nat.le_ceil _),?_⟩
  apply (Nat.ceil_lt_add_one hh.le).le.trans
  rw [le_div_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne',one_mul]
  linarith

theorem gain (hd : 0 < d) (hn : 1752193 ≤ n * ε) :
    1/d ≤ Coin.gain n d ε := by
  rw [Coin.gain,le_div_iff₀ (by norm_num : (0:ℝ) < 1752193),div_mul_eq_mul_div,one_mul]
  exact le_min ((div_le_div_iff_of_pos_right hd).mpr hn)
    ((div_le_div_iff_of_pos_right hd).mpr (by rw [← mul_pow];nlinarith))

theorem unrestricted [Nonempty D] (ha : ∀ J, A' J → ChannelFault D ε J)
    (he : 0 < ε) (he' : ε ≤ 1) :
    miss (dim D) ∈ levels A' (Fintype.card D+1) (Fintype.card D) (amount ε)
      (Coin.full D (amount ε)) (amount ε) := by
  obtain ⟨hn,hl,_⟩ := bounds he he'
  obtain ⟨P,hP,hp,hh⟩ := unconstrained (D:=D) hn he he'
  refine ⟨_,P,compile hP,hp,fun J hJ => ?_⟩
  exact (hh J (ha _ hJ).1 (ha _ hJ).2).trans
    (exp_le_exp.mpr (neg_le_neg (gain dim_pos hl)))

theorem qubit [Nonempty D] (ha : ∀ J, A' J → ChannelFault D ε J)
    (he : 0 < ε) (he' : ε ≤ 1) :
    miss (dim D) ∈ prices A' 2 1 1 0 0 (amount (ε^2)) := by
  have hp := dim_pos (n:=D)
  obtain ⟨hn,hl,_⟩ := bounds (sq_pos_of_pos he) (show ε^2 ≤ 1 by nlinarith)
  obtain ⟨P,hP,hp₀,hh⟩ := every_budget (D:=D) (k:=1) (L:=1) hn Nat.one_pos
    (le_refl (0:ℝ)) (by simp) Fintype.card_pos he he'
  have hf : bitCost 1 1 = 0 := by simp [bitCost]
  refine ⟨P,(compile hP).raise le_rfl le_rfl le_rfl hf.le le_rfl,hp₀,fun J hJ => ?_⟩
  apply (hh J (ha _ hJ).1 (ha _ hJ).2).trans
  apply exp_le_exp.mpr
  apply neg_le_neg
  rw [Resources.score,le_div_iff₀ (by norm_num : (0:ℝ) < 1752193),
    div_mul_eq_mul_div,one_mul]
  have h₀ : Risk.trimmed 0 (amount (ε^2)) 1 = 0 := min_eq_left (by positivity)
  rw [h₀,zero_div,add_zero,mul_one]
  refine le_min ((div_le_div_iff_of_pos_right hp).mpr ?_) ((div_le_div_iff_of_pos_right hp).mpr hl)
  exact hl.trans (mul_le_mul_of_nonneg_left (by nlinarith : ε^2 ≤ ε) (Nat.cast_nonneg _))

end Weak
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
