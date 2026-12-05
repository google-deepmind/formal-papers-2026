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

public import Papers.fourier_ten_percent.FourierProjectionPair
public import Papers.fourier_ten_percent.FourierAnalyticSubordination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The additive matching edge and the finite transfer to an actual Fourier principal selector. -/

namespace Papers.fourier_ten_percent

public noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator
open ContinuousLinearMap

namespace FourierAnalyticSubordination

/-- In the matching model the additive projection edge is one plus the product edge. -/
theorem matching_sum_norm (l r : Matching) :
    ‖l.projection+r.projection‖ = 1 + ‖l.projection.comp r.projection‖ := by
  letI : Nontrivial Line := ⟨⟨lp.single 2 0 (1 : ℂ), 0, by
    intro he
    have h := congrArg (fun v : Line => v 0) he
    simp at h⟩⟩
  apply FourierProjectionPair.norm_add_eq_one_add_norm_comp
    l.inclusion.toContinuousLinearMap r.inclusion.toContinuousLinearMap
    l.inclusion.norm_map r.inclusion.norm_map

/-- The computed cyclic matching operator has additive upper edge 1+2√(ρ(1−ρ)). -/
theorem low_density_additive_projection_edge (ρ : ℝ) (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1/2) :
    let s := Real.sqrt ρ
    let t := Real.sqrt (1-ρ)
    let h : s^2+t^2=1 := by
      dsimp [s,t]; rw [Real.sq_sqrt hρ,Real.sq_sqrt (by linarith : 0 ≤ 1-ρ)]; ring
    ‖(leftMatching s t h).projection + (rightMatching s t h).projection‖ =
      1 + 2 * Real.sqrt (ρ*(1-ρ)) := by
  dsimp only
  rw [matching_sum_norm, low_density_projection_edge ρ hρ hhalf]

/-- At density one tenth the additive norm of these two projections is exactly 8/5. -/
theorem one_tenth_additive_projection_edge :
    let s := Real.sqrt (1/10)
    let t := Real.sqrt (1-1/10)
    let h : s^2+t^2=1 := by
      dsimp [s,t]; rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]; norm_num
    ‖(leftMatching s t h).projection + (rightMatching s t h).projection‖ = 8/5 := by
  dsimp only
  rw [low_density_additive_projection_edge (1/10) (by norm_num) (by norm_num)]
  rw [show (1/10:ℝ)*(1-1/10)=(3/10:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num

end FourierAnalyticSubordination

namespace RandomDenseCompression
open Matrix MeasureTheory Filter
open scoped Topology
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- The additive edge controls deviations at every selector, including the empty selector. -/
theorem principalNorm_edge_error_le (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (s : Finset ι) (b : ℝ) (hb : 0 ≤ b) :
    |principalNorm F s - b| ≤ |‖coordP s + Fᴴ * coordP s * F‖ - (1+b)| := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hp : coordP (∅ : Finset ι) = 0 := by ext i j; simp [coordP_apply]
    have hz : principalNorm F ∅ = 0 := by
      unfold principalNorm
      rw [Subsingleton.elim (F.submatrix (Subtype.val : (∅ : Finset ι) → ι) Subtype.val) 0,
          norm_zero]
    rw [hz,hp]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,norm_zero,zero_sub,abs_neg]
    rw [abs_of_nonneg hb,abs_of_nonneg (by linarith : 0 ≤ 1+b)]
    linarith
  · rw [principalNorm_projection_sum F hF s hs, add_sub_add_left_eq_sub]

/-- A probability comparison for any selector law, retaining both sides of the target edge. -/
theorem principalNorm_deviation_measure_le [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → Finset ι) (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (b : ℝ) (hb : 0 ≤ b) (ε : ℝ) :
    μ {ω | ε < |principalNorm F (S ω) - b|} ≤
      μ {ω | ε < |‖coordP (S ω) + Fᴴ * coordP (S ω) * F‖ - (1+b)|} :=
  measure_mono (fun ω h => lt_of_lt_of_le h (principalNorm_edge_error_le F hF (S ω) b hb))

/-- Across varying finite spaces and arbitrary selector laws, convergence in probability of
the additive norm at 1+b implies convergence in probability of the principal norm at b. -/
theorem principalNorm_probability_of_additive
    {I X : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] [∀ n, MeasurableSpace (X n)]
    (μ : (n : ℕ) → Measure (X n)) (S : (n : ℕ) → X n → Finset (I n))
    (F : (n : ℕ) → Matrix (I n) (I n) ℂ) (hF : ∀ n, F n ∈ unitary (Matrix (I n) (I n) ℂ))
    (b : ℝ) (hb : 0 ≤ b)
    (hadd : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω |
      ε < |‖coordP (S n ω) + (F n)ᴴ * coordP (S n ω) * F n‖ - (1+b)|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |principalNorm (F n) (S n ω)-b|})
      atTop (𝓝 0) := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hadd ε hε)
    (fun _ => zero_le _)
        (fun n => principalNorm_deviation_measure_le (μ n) (S n) (F n) (hF n) b hb ε)

end RandomDenseCompression

end

end Papers.fourier_ten_percent
