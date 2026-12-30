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

public import Papers.quantum_learning_and_measurement.StopBridgeLifetimeRate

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


theorem factor_compare (hp : ∀ᶠ x in l, 0 < g x) (c : ℝ) :
    (∀ᶠ x in l, ‖u₁ x * g x‖ ≤ c * ‖u₂ x * g x‖) ↔ (∀ᶠ x in l, ‖u₁ x‖ ≤ c * ‖u₂ x‖) := by
  apply Filter.eventually_congr
  filter_upwards [hp] with x h
  rw [norm_mul,norm_mul,← mul_assoc,mul_le_mul_iff_left₀ (norm_pos_iff.mpr h.ne')]

theorem factor_little (hp : ∀ᶠ x in l, 0 < g x) :
    (fun x => u₁ x * g x) =o[l] (fun x => u₂ x * g x) ↔ u₁ =o[l] u₂ := by
  rw [isLittleO_iff,isLittleO_iff]
  exact forall_congr' fun c => imp_congr_right fun _ => factor_compare hp c

theorem factor_big (hp : ∀ᶠ x in l, 0 < g x) :
    (fun x => u₁ x * g x) =O[l] (fun x => u₂ x * g x) ↔ u₁ =O[l] u₂ := by
  rw [isBigO_iff,isBigO_iff]
  exact exists_congr fun c => factor_compare hp c

theorem factor_theta (hp : ∀ᶠ x in l, 0 < g x) :
    (fun x => u₁ x * g x) =Θ[l] (fun x => u₂ x * g x) ↔ u₁ =Θ[l] u₂ :=
  and_congr (factor_big hp) (factor_big hp)

theorem cost_theta (hp : ∀ᶠ x in l, 0 < u₁ x) (h : ∀ᶠ x in l, costBand (u₁ x) (z x)) :
    (fun x => sInf (z x)) =Θ[l] u₁ := by
  have hc : 0 < 6 * Resources.constant := mul_pos (by norm_num) Resources.constant_pos
  have hf : ∀ᶠ x in l, 0 < sInf (z x) := by
    filter_upwards [hp,h] with x hp' h'
    exact pos_of_mul_pos_right (hp'.trans_le h'.2.1) hc.le
  constructor
  · apply IsBigO.of_bound 1752195
    filter_upwards [hp,hf,h] with x hp' hf' h'
    rw [Real.norm_of_nonneg hp'.le,Real.norm_of_nonneg hf'.le]
    exact h'.2.2
  apply IsBigO.of_bound (6 * Resources.constant)
  filter_upwards [hp,hf,h] with x hp' hf' h'
  rw [Real.norm_of_nonneg hp'.le,Real.norm_of_nonneg hf'.le]
  exact h'.2.1

end Lifetime
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
