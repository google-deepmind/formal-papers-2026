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

public import Papers.quantum_learning_and_measurement.StopBridgeLifetimeOrder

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

namespace Lifetime
open Asymptotics Resources
variable {ι : Type} {l : Filter ι} {e g s₁ : ι → ℝ}

variable {u₁ u₂ : ι → ℝ} {z z₀ : ι → Set ℝ}


theorem classical (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : 0 < L) (hr : allowed perfect η) :
    costBand (dim D / ε^2 * log (1/η))
      (hardLevels perfect (ChannelFault D ε) 1 0 L 0 η) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  rw [← baseline dim_pos he he']
  exact optimal_hard (Standard.channels hd he he') (fun _ a => a)
    hl (Nat.zero_le _) le_rfl le_rfl (by simp) hr

theorem unit_distance (hd : 2 ≤ Fintype.card D) (hr : allowed perfect η) :
    costBand (dim D * log (1/η))
      (hardLevels perfect (ChannelFault D 1) 1 0 1 0 η) := by
  simpa only [one_pow,div_one] using classical hd zero_lt_one le_rfl Nat.one_pos hr

/-- `uncharged` is given by `sInf (hardLevels perfect (ChannelFault D ε) (k+1) k L (((L-1:ℕ):ℝ) *
k) η)`. -/
def uncharged (perfect : Bool) (D : Type) [Fintype D] [DecidableEq D]
    (k L : ℕ) (ε η : ℝ) :=
  sInf (hardLevels perfect (ChannelFault D ε) (k+1) k L (((L-1:ℕ):ℝ) * k) η)

theorem duration (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (K M : ι → ℕ) (he : Tendsto e l (𝓝[>] 0)) (hd : ∀ᶠ x in l, 2 ≤ Fintype.card (D x))
    (hr : ∀ᶠ x in l, allowed perfect (u₁ x)) (hl : ∀ᶠ x in l, 0 < M x)
    (hk : ∀ᶠ x in l, 0 < K x ∧ K x ≤ Fintype.card (D x)) :
    (fun x => uncharged perfect (D x) (K x) (M x) (e x) (u₁ x)) =Θ[l]
      (fun x => dim (D x) / e x * log (1/u₁ x)) ↔
    (fun x => dim (D x) / e x / K x) =O[l] (fun x => ((M x - 1:ℕ):ℝ)) := by
  have hp : ∀ᶠ x in l, 0 < (K x:ℝ) := hk.mono fun _ h => Nat.cast_pos.mpr h.1
  have hh := (hard_order D (fun x => K x+1) K M he
    (show ∀ᶠ x in l, 0 ≤ ((M x - 1:ℕ):ℝ) * K x from
      Eventually.of_forall fun _ => by positivity) hd hr
    ((hl.and hk).mono fun _ h => ⟨h.1,h.2.2,le_rfl,le_rfl⟩)).2
  refine hh.trans ?_
  rw [← factor_big (u₁:=fun x => dim (D x) / e x / K x) hp]
  apply IsTheta.isBigO_congr_left
  exact EventuallyEq.isTheta (hp.mono fun _ h => (div_mul_cancel₀ _ h.ne').symm)

end Lifetime
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
