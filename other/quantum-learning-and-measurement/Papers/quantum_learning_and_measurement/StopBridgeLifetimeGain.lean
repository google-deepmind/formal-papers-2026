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

public import Papers.quantum_learning_and_measurement.StopBridgeLifetimeScale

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


theorem vanishing_iff (he : Tendsto e l (𝓝[>] 0)) (hs : ∀ᶠ x in l, 0 ≤ s₁ x) :
    Tendsto (fun x => max (e x) (1+s₁ x)⁻¹) l (𝓝 0) ↔ Tendsto s₁ l atTop := by
  constructor
  · intro h
    apply Filter.tendsto_atTop.mpr
    intro a
    let b := max a 0 + 1
    have hb : 0 < b := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
    filter_upwards [h.eventually_le_const (inv_pos.mpr hb),hs] with x hv hs'
    have hh := (le_max_right _ _).trans hv
    have h' := (inv_le_inv₀ (by positivity : 0 < 1+s₁ x) hb).mp hh
    unfold b at h'
    linarith [le_max_left a 0]
  intro h
  have ht : Tendsto (fun x => (1+s₁ x)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_mono (fun _ =>
      le_add_of_nonneg_left zero_le_one) h)
  simpa only [max_self] using (tendsto_nhdsWithin_iff.mp he).1.max ht

theorem improvement (he : Tendsto e l (𝓝[>] 0)) (hs : ∀ᶠ x in l, 0 ≤ s₁ x)
    (hd : ∀ᶠ x in l, 0 < g x) :
    (fun x => Resources.cost (g x) (s₁ x) (e x)) =o[l]
      (fun x => Resources.cost (g x) 0 (e x)) ↔
      Tendsto (fun x => s₁ x / g x) l atTop := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp he
  have h₀ : ∀ᶠ x in l, 0 < e x := hp
  have h₁ : ∀ᶠ x in l, 0 < Resources.cost (g x) 0 (e x) := by
    filter_upwards [h₀,hd] with x he' hd'
    exact Resources.cost_pos _ hd' he' _
  rw [isLittleO_iff_tendsto' (h₁.mono fun _ h₁' h' => False.elim (h₁'.ne' h')),
    ← vanishing_iff he (show ∀ᶠ x in l, 0 ≤ s₁ x/g x by
      filter_upwards [hs,hd] with x hs' hd' using div_nonneg hs' hd'.le)]
  apply tendsto_congr'
  filter_upwards [hd,hs,h₀,ht.eventually_le_const zero_lt_one] with x hd' hs' he' hu
  exact ratio hd' hs' he' hu

end Lifetime
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
