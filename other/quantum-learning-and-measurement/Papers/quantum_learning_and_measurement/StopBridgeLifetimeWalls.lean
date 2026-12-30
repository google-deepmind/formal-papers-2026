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

public import Papers.quantum_learning_and_measurement.StopBridgeLifetimeCases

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


theorem offset (M : ι → ℕ) (he : Tendsto e l atTop) :
    e =O[l] (fun x => ((M x - 1:ℕ):ℝ)) ↔ e =O[l] (fun x => (M x:ℝ)) := by
  constructor
  · intro h
    apply h.trans
    apply IsBigO.of_bound 1
    filter_upwards with x
    rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sub_le (M x) 1
  intro h
  obtain ⟨c,hc,hb⟩ := isBigO_iff'.mp h
  apply IsBigO.of_bound (2*c)
  filter_upwards [hb,Filter.tendsto_atTop.mp he (2*c)] with x h' he'
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h' ⊢
  have hu : (2:ℝ) ≤ M x := by
    apply le_of_mul_le_mul_left _ hc
    rw [mul_comm]
    exact (he'.trans (le_abs_self _)).trans h'
  have hu' : 1 ≤ M x := by exact_mod_cast (show (1:ℝ) ≤ M x by linarith)
  rw [Nat.cast_sub hu',Nat.cast_one]
  nlinarith

theorem time_required (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (K M : ι → ℕ) (he : Tendsto e l (𝓝[>] 0)) (hd : ∀ᶠ x in l, 2 ≤ Fintype.card (D x))
    (hr : ∀ᶠ x in l, allowed perfect (u₁ x)) (hl : ∀ᶠ x in l, 0 < M x)
    (hk : ∀ᶠ x in l, 0 < K x ∧ K x ≤ Fintype.card (D x)) :
    (fun x => uncharged perfect (D x) (K x) (M x) (e x) (u₁ x)) =Θ[l]
      (fun x => dim (D x) / e x * log (1/u₁ x)) ↔
    (fun x => dim (D x) / e x / K x) =O[l] (fun x => (M x:ℝ)) := by
  refine (duration D K M he hd hr hl hk).trans (offset M ?_)
  apply tendsto_atTop_mono' l _ (tendsto_inv_nhdsGT_zero.comp he)
  filter_upwards [hk,(tendsto_nhdsWithin_iff.mp he).2] with x h hp
  have hk₀ : (0:ℝ) < K x := Nat.cast_pos.mpr h.1
  have hp₀ : 0 < e x := hp
  change (e x)⁻¹ ≤ dim (D x) / e x / K x
  rw [le_div_iff₀' hk₀]
  rw [← one_div,← mul_div_assoc,mul_one,div_le_div_iff_of_pos_right hp₀]
  unfold dim
  exact_mod_cast h.2

theorem qubit_time (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (M : ι → ℕ) (he : Tendsto e l (𝓝[>] 0)) (hd : ∀ᶠ x in l, 2 ≤ Fintype.card (D x))
    (hr : ∀ᶠ x in l, allowed perfect (u₁ x)) (hl : ∀ᶠ x in l, 0 < M x) :
    (fun x => uncharged perfect (D x) 1 (M x) (e x) (u₁ x)) =Θ[l]
      (fun x => dim (D x) / e x * log (1/u₁ x)) ↔
    (fun x => dim (D x) / e x) =O[l] (fun x => (M x:ℝ)) := by
  simpa only [Nat.cast_one,div_one] using time_required D (fun _ => 1) M he hd hr hl
    (hd.mono fun _ h => ⟨Nat.one_pos,by omega⟩)

theorem wide_time (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (M : ι → ℕ) (he : Tendsto e l (𝓝[>] 0)) (hd : ∀ᶠ x in l, 2 ≤ Fintype.card (D x))
    (hr : ∀ᶠ x in l, allowed perfect (u₁ x)) (hl : ∀ᶠ x in l, 0 < M x) :
    (fun x => uncharged perfect (D x) (Fintype.card (D x)) (M x) (e x) (u₁ x)) =Θ[l]
      (fun x => dim (D x) / e x * log (1/u₁ x)) ↔
    (fun x => 1 / e x) =O[l] (fun x => (M x:ℝ)) := by
  refine (time_required D (fun x => Fintype.card (D x)) M he hd hr hl
    (hd.mono fun _ h => ⟨by omega,le_rfl⟩)).trans ?_
  apply IsTheta.isBigO_congr_left
  apply EventuallyEq.isTheta
  filter_upwards [hd] with x h
  have h₀ : (0:ℝ) < Fintype.card (D x) := Nat.cast_pos.mpr (by omega)
  unfold dim
  field_simp

end Lifetime
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
