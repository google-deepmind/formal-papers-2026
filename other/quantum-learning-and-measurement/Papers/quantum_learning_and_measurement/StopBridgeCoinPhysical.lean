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

public import Papers.quantum_learning_and_measurement.StopBridgeCoinEstimate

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

namespace Coin
variable {R₀ : Run D X} {T₀ : X → ℝ}


/-- `full` is given by `((n-1:ℕ):ℝ) * dim D`. -/
def full (D : Type) [Fintype D] (n : ℕ) := ((n-1:ℕ):ℝ) * dim D

/-- `strategy` is given by `Lottery (Fintype.card D + 1) (Fintype.card D) (size ε) (full D (size
ε)) (bitCost (Fintype.card D) (size ε)) ε (size ε) P`. -/
def strategy (D : Type) [Fintype D] [DecidableEq D] (ε : ℝ) (P : Mat (D × D) → ℝ) :=
  Lottery (Fintype.card D + 1) (Fintype.card D) (size ε) (full D (size ε))
    (bitCost (Fintype.card D) (size ε)) ε (size ε) P

theorem physical_coin (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ P : Mat (D × D) → ℝ, strategy D ε P ∧ ε * size ε ≤ 2 ∧
      (1-ε)+ε*P (choiOp 1) = 1 ∧ ∀ J, ChannelFault D ε J →
        ε / (3504386*dim D) ≤ 1 - ((1-ε)+ε*P J) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hd₀ : 1 ≤ dim D := by unfold dim;exact_mod_cast (show 1 ≤ Fintype.card D by omega)
  have hn := ceil_bounds he he'
  obtain ⟨P,hP,hp,hh⟩ := unconstrained (D:=D) hn.1 he he'
  exact ⟨P,lottery hn.1 (by unfold full dim;positivity) (bitCost_nonneg _ _)
    ⟨he.le,he'⟩ (compile hP),hn.2.2,by rw [hp];ring,
    fun J hJ => gain_mix hd₀ he he' (hh J hJ.1 hJ.2)⟩

theorem strict_gap (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 ≤ c)
    (hx : ε * c < 1 / 14017544) :
    c * ((ε * size ε)^2 * ε^2 / d) < ε / (3504386*d) := by
  have h := (ceil_bounds he he').2.2
  have hh : (ε * size ε)^2 ≤ 4 := by nlinarith [show 0 ≤ ε * size ε by positivity]
  have hu := mul_le_mul_of_nonneg_right hh (show 0 ≤ c * ε^2 by positivity)
  have ht := mul_lt_mul_of_pos_right hx he
  rw [← mul_div_assoc,div_lt_div_iff₀ hd (by positivity)]
  apply lt_of_mul_lt_mul_right _ hd.le
  have hv : c * ((ε * size ε)^2 * ε^2) * 3504386 < ε := by
    linarith only [ht,hu]
  nlinarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hv hd) hd]

theorem no_mean_substitution (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hc : 0 ≤ c) (hx : ε * c < 1 / 14017544) :
    ∃ P : Mat (D × D) → ℝ, strategy D ε P ∧ ε * size ε ≤ 2 ∧
      (1-ε)+ε*P (choiOp 1) = 1 ∧ ∀ J, ChannelFault D ε J →
        c * ((ε * size ε)^2 * ε^2 / dim D) < 1 - ((1-ε)+ε*P J) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P,hP,hc₀,hp,hh⟩ := physical_coin hd he he'
  exact ⟨P,hP,hc₀,hp,fun J hJ => (strict_gap dim_pos he he' hc hx).trans_le (hh J hJ)⟩

end Coin
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
