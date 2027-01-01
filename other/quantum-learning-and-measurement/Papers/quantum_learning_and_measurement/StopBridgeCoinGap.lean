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

public import Papers.quantum_learning_and_measurement.StopBridgeCoinPhysical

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


/-- `refutes` in the companion construction. -/
def refutes (D : Type) [Fintype D] [DecidableEq D] (ε c : ℝ) :=
  ∃ (P : Mat (D × D) → ℝ) (η μ : ℝ),
    Realized (Fintype.card D) (full D (size ε)) (size ε) P (fun _ => μ) ∧
    P (choiOp 1) = 1 ∧ (∀ J, ChannelFault D ε J → P J ≤ η) ∧
    1 ≤ μ ∧ μ ≤ 2 ∧ 0 < η ∧ η < 1 ∧ c * (μ^2 * ε^2 / dim D) < -log η

theorem refutation (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hc : 0 ≤ c) (hx : ε * c < 1 / 14017544) : refutes D ε c := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hd₀ : 1 ≤ dim D := by unfold dim;exact_mod_cast (show 1 ≤ Fintype.card D by omega)
  have h₀ : 0 < dim D := dim_pos
  obtain ⟨P,hP,hu,hp,hh⟩ := physical_coin hd he he'
  have hη : 0 < 1 - ε/(3504386*dim D) :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  exact ⟨_,1 - ε/(3504386*dim D),ε * size ε,Lottery.realized hP,hp,
    fun J hJ => by linarith only [hh J hJ],by rw [mul_comm];exact (ceil_bounds he he').2.1,
    hu,hη,sub_lt_self _ (by positivity),(strict_gap h₀ he he' hc hx).trans_le
      (by linarith only [log_le_sub_one_of_pos hη])⟩

theorem eventual_refutation (hc : 0 ≤ c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (D : Type) [Fintype D] [DecidableEq D],
      2 ≤ Fintype.card D → refutes D ε c := by
  have hu : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * c < 1 / 14017544 :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const c).eventually_lt_const
      (by norm_num : (0:ℝ) * c < 1 / 14017544)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
    hu] with ε he he' h D _ _ hd
  exact refutation hd he he'.le hc h

end Coin
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
