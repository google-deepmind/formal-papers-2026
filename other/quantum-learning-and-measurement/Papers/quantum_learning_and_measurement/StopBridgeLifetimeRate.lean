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

public import Papers.quantum_learning_and_measurement.StopBridgeLifetimeGain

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


theorem enough (hd : 0 < d) (hs : 0 ≤ S) (he : 0 < ε) (hc : 0 < c)
    (h : d / ε ≤ c * S) : Resources.cost d S ε ≤ max 1 c * (d/ε) := by
  rw [← div_le_iff₀ (by positivity : 0 < d/ε),relative hd hs he]
  apply max_le_max le_rfl
  rw [← one_div,div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ he] at h
  field_simp
  nlinarith only [h,mul_pos (mul_pos hc hd) he]

theorem linear_order (he : Tendsto e l (𝓝[>] 0)) (hs : ∀ᶠ x in l, 0 ≤ s₁ x)
    (hd : ∀ᶠ x in l, 0 < g x) :
    (fun x => Resources.cost (g x) (s₁ x) (e x)) =Θ[l] (fun x => g x / e x) ↔
      (fun x => g x / e x) =O[l] s₁ := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp he
  have h₀ : ∀ᶠ x in l, 0 < e x := hp
  have hc₀ : ∀ᶠ x in l, 0 < Resources.cost (g x) (s₁ x) (e x) := by
    filter_upwards [h₀,hd] with x he' hd'
    exact Resources.cost_pos _ hd' he' _
  constructor
  · intro h
    obtain ⟨c,hc,hb⟩ := isBigO_iff'.mp h.1
    have hc' : Tendsto (fun x => c * e x) l (𝓝 0) := by simpa using ht.const_mul c
    apply IsBigO.of_bound (2*c)
    filter_upwards [hb,hc₀,hd,hs,h₀,hc'.eventually_le_const (by norm_num : (0:ℝ)<1/2)]
      with x hb' hcost hd' hs' he' hx
    rw [Real.norm_of_nonneg hcost.le,Real.norm_of_nonneg (by positivity : 0 ≤ g x/e x)] at hb'
    rw [Real.norm_of_nonneg hs',Real.norm_of_nonneg (by positivity : 0 ≤ g x/e x),
      div_le_iff₀ he']
    have hh := (div_le_iff₀ (by positivity : 0 < 2*c*e x)).mp
      (near_necessary hd' hs' he' hc hx hb')
    exact hh.trans_eq (by ring)
  intro h
  obtain ⟨c,hc,hb⟩ := isBigO_iff'.mp h
  constructor
  · apply IsBigO.of_bound (max 1 c)
    filter_upwards [hb,hc₀,hd,hs,h₀] with x hb' hcost hd' hs' he'
    rw [Real.norm_of_nonneg hs',Real.norm_of_nonneg (by positivity : 0 ≤ g x/e x)] at hb'
    rw [Real.norm_of_nonneg hcost.le,Real.norm_of_nonneg (by positivity : 0 ≤ g x/e x)]
    exact enough hd' hs' he' hc hb'
  apply IsBigO.of_bound 1
  filter_upwards [hc₀,hd,h₀] with x hcost hd' he'
  rw [Real.norm_of_nonneg hcost.le,Real.norm_of_nonneg (by positivity : 0 ≤ g x/e x),one_mul]
  exact le_max_left _ _

end Lifetime
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
