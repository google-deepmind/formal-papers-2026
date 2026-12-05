/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierScalarWindowProbability
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Interior effective colors and uniform pivot bounds on a compact interval
strictly above the additive Bernoulli edge. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarExteriorUniform
open FourierBinaryBranch FourierScalarRevealPencil FourierScalarExteriorBatch
  FourierScalarWindowProbability

theorem effective_interior {ρ t : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) (ht : 1 + edge ρ < t) :
    0 < upperEffective ρ t ∧ upperEffective ρ t < 1 := by
  have hs := (parameter_correct hρ half ht).1
  have hp := (Real.sqrt_nonneg _).trans_lt hs
  have hv := (regular_parameters hρ half hs).1
  have hρ' : 0 < 1-ρ := by linarith
  have hlt : ρ < parameter ρ t := by unfold V at hv; linarith
  change 0 < ρ+variance ρ/parameter ρ t ∧ ρ+variance ρ/parameter ρ t < 1
  have hpos : 0<variance ρ := mul_pos hρ hρ'
  have small : variance ρ/parameter ρ t < 1-ρ := by
    apply (div_lt_iff₀ hp).mpr
    unfold variance
    nlinarith [mul_lt_mul_of_pos_right hlt hρ']
  exact ⟨add_pos hρ (div_pos hpos hp),by linarith⟩

/-- On a closed interval of exterior shifts a single positive constant bounds
all inverse pivots for both of the true colors. -/
theorem coefficient_uniform {ρ lo hi : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) (hlo : 1 + edge ρ < lo) :
    ∃ C : ℝ, 0<C ∧ ∀ t ∈ Set.Icc lo hi, ∀ b : Bool, |coefficient ρ t b| ≤ C := by
  let D := Set.Icc lo hi
  let p (x : D) := parameter ρ x
  let v (x : D) := V ρ (p x)
  let m (x : D) := cauchy ρ (v x)
  have above (x : D) : 1+edge ρ < (x:ℝ) := hlo.trans_le x.property.1
  have hp : Continuous p := by unfold p parameter; fun_prop
  have hv : Continuous v := by unfold v V; fun_prop
  have large (x : D) : 1 < v x :=
      (regular_parameters hρ half (parameter_correct hρ half (above x)).1).1
  have hm : Continuous m := by
    unfold m cauchy
    exact (continuous_const.div hv (fun x => by linarith [large x])).add
      (continuous_const.div (hv.sub continuous_const) (fun x => by linarith [large x]))
  have positive (x : D) : 0 < m x :=
    (regular_parameters hρ half (parameter_correct hρ half (above x)).1).2.1
  have continuous_coeff (b : Bool) : Continuous (fun x : D => coefficient ρ x b) := by
    let f (x : D) := (m x - (v x-atom b)⁻¹)/(m x)^2
    have equality : (fun x : D => coefficient ρ x b) = f := funext fun x =>
      coefficient_resolvent hρ half (above x) b
    rw [equality]
    apply Continuous.div
    · exact hm.sub ((hv.sub continuous_const).inv₀ (fun x => by
        have : atom b ≤ 1 := by cases b <;> norm_num [atom]
        change v x - atom b ≠ 0
        linarith [large x]))
    · exact hm.pow 2
    · intro x
      exact pow_ne_zero _ (positive x).ne'
  have bound (b : Bool) : ∃ C : ℝ, ∀ x : D, |coefficient ρ x b| ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_range (continuous_coeff b).abs).bddAbove
    exact ⟨C,fun x => hC (Set.mem_range_self x)⟩
  obtain ⟨L,hL⟩ := bound false
  obtain ⟨R,hR⟩ := bound true
  refine ⟨max 1 (max L R),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro t ht b
  cases b
  · exact (hL ⟨t,ht⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hR ⟨t,ht⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

end FourierScalarExteriorUniform

end

end Papers.fourier_ten_percent
