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

public import Papers.quantum_learning_and_measurement.StopBridgeLifetimeLift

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


theorem lift (he : Tendsto e l (𝓝[>] 0)) (hs : ∀ᶠ x in l, 0 ≤ s₁ x)
    (hd : ∀ᶠ x in l, 0 < g x) (hv : ∀ᶠ x in l, 0 < u₁ x)
    (h : ∀ᶠ x in l, costBand (Resources.cost (g x) (s₁ x) (e x) * u₁ x) (z x))
    (h₀ : ∀ᶠ x in l, costBand (Resources.cost (g x) 0 (e x) * u₁ x) (z₀ x)) :
    ((fun x => sInf (z x)) =o[l] (fun x => sInf (z₀ x)) ↔
      Tendsto (fun x => s₁ x / g x) l atTop) ∧
    ((fun x => sInf (z x)) =Θ[l] (fun x => g x / e x * u₁ x) ↔
      (fun x => g x / e x) =O[l] s₁) := by
  have hp : ∀ᶠ x in l, 0 < e x := (tendsto_nhdsWithin_iff.mp he).2
  have hm (s : ι → ℝ) : ∀ᶠ x in l, 0 < Resources.cost (g x) (s x) (e x) * u₁ x := by
    filter_upwards [hp,hd,hv] with x hp' hd' hv'
    exact mul_pos (Resources.cost_pos _ hd' hp' _) hv'
  have ht := cost_theta (hm s₁) h
  have hb := cost_theta (hm (fun _ => 0)) h₀
  constructor
  · rw [ht.isLittleO_congr_left,hb.isLittleO_congr_right,factor_little hv]
    exact improvement he hs hd
  rw [ht.isTheta_congr_left,factor_theta hv]
  exact linear_order he hs hd

theorem log_pos (hr : allowed perfect η) : 0 < log (1/η) :=
  Real.log_pos ((one_lt_div hr.1).mpr (hr.half.trans_lt (by norm_num)))

theorem hard_order (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (B K M : ι → ℕ) (he : Tendsto e l (𝓝[>] 0)) (hs : ∀ᶠ x in l, 0 ≤ s₁ x)
    (hd : ∀ᶠ x in l, 2 ≤ Fintype.card (D x)) (hr : ∀ᶠ x in l, allowed perfect (u₁ x))
    (hb : ∀ᶠ x in l, 0 < M x ∧ K x ≤ Fintype.card (D x) ∧ K x + 1 ≤ B x ∧
      s₁ x ≤ ((M x - 1 : ℕ) : ℝ) * K x) :
    let tests := fun x S => hardLevels perfect (ChannelFault (D x) (e x)) (B x) (K x)
      (M x) S (u₁ x)
    ((fun x => sInf (tests x (s₁ x))) =o[l] (fun x => sInf (tests x 0)) ↔
      Tendsto (fun x => s₁ x / dim (D x)) l atTop) ∧
    ((fun x => sInf (tests x (s₁ x))) =Θ[l]
      (fun x => dim (D x) / e x * log (1/u₁ x)) ↔ (fun x => dim (D x) / e x) =O[l] s₁) := by
  have hd₀ : ∀ᶠ x in l, 0 < dim (D x) := by
    filter_upwards [hd] with x h
    unfold dim
    exact_mod_cast (show 0 < Fintype.card (D x) by omega)
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp he
  apply lift he hs hd₀ (hr.mono fun _ => log_pos)
  · filter_upwards [hd,hp,ht.eventually_le_const zero_lt_one,hr,hb,hs]
      with x h e₀ e₁ r b s
    exact optimal_hard (Standard.channels h e₀ e₁) (fun _ a => a)
      b.1 b.2.1 b.2.2.1 s b.2.2.2 r
  filter_upwards [hd,hp,ht.eventually_le_const zero_lt_one,hr,hb]
    with x h e₀ e₁ r b
  exact optimal_hard (Standard.channels h e₀ e₁) (fun _ a => a)
    b.1 b.2.1 b.2.2.1 le_rfl (by positivity) r

end Lifetime
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
