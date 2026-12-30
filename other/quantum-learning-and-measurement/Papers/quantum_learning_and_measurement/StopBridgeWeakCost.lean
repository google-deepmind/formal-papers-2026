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

public import Papers.quantum_learning_and_measurement.StopBridgeCoinGap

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


/-- `miss` is given by `exp (-(1/d))`. -/
def miss (d : ℝ) := exp (-(1/d))

theorem in_range (hd : 0 < d) : miss d ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (by apply neg_neg_of_pos;positivity)⟩

theorem confidence (d : ℝ) : log (1/miss d) = 1/d := by
  rw [one_div (miss d),log_inv,miss,log_exp,neg_neg]

theorem exponent (hs : Standard A' ε) (h : miss (dim D) ∈ Risk.misses A' k n S) :
    1 / dim D ≤ Resources.constant * scale D n k S ε := by
  have hd := hs.size
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨Y,_,U,T,hU,ht,hp,hf,hn⟩ := h
  rw [← confidence]
  exact hU.budget hs ht (in_range dim_pos) hp hf hn

theorem necessary (hs : Standard A' ε) (h : miss (dim D) ∈ Risk.misses A' k n S) :
    1/ε ≤ Resources.constant * n := by
  have hd := hs.size
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hh := (exponent hs h).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) Resources.constant_pos.le)
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right dim_pos,← mul_assoc] at hh
  exact (div_le_iff₀ hs.range).mpr hh

theorem trimmed_le (hk : k ≤ 1) : Risk.trimmed S n k ≤ n := by
  refine (min_le_right _ _).trans ?_
  exact_mod_cast (Nat.mul_le_mul_left (n-1) hk).trans
    ((Nat.mul_one _).trans_le (Nat.sub_le _ _))

theorem qubit_necessary (hs : Standard A' ε) (h : miss (dim D) ∈ Risk.misses A' k n S)
    (hk : k ≤ 1) (hd : 1 / ε ^ 2 ≤ dim D) :
    1/ε^2 ≤ 2 * Resources.constant * n := by
  have h₀ := hs.size
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have h₁ : 1 ≤ 2 * Resources.constant := by
    unfold Resources.constant
    linarith [one_le_exp (show (0:ℝ) ≤ 1 by norm_num)]
  rcases le_total (dim D) n with hn|hn
  · exact (hd.trans hn).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h₁)
  have hr : 1 + Risk.trimmed S n k / dim D ≤ 2 := by
    linarith only [(div_le_one dim_pos).mpr ((trimmed_le (S:=S) hk).trans hn)]
  have hv := (exponent hs h).trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hr
      (show (0:ℝ) ≤ n * ε^2 / dim D by unfold dim;positivity))) Resources.constant_pos.le)
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff_of_pos_right dim_pos] at hv
  exact (div_le_iff₀ (sq_pos_of_pos hs.range)).mpr (by linarith only [hv])

end Weak
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
