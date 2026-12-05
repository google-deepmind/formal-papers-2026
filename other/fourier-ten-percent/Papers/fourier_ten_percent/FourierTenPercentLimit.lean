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

public import Papers.fourier_ten_percent.FourierTenPercentLower
import Mathlib.Tactic.Linarith

/-! Combine exact lower and upper tail estimates on the same finite
Bernoulli law, with the usual two-sided deviation event. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentLimit

open Filter FourierTenPercentLower FourierTenPercentUpper FourierScalarRevealGrid
open FourierRevealGridProbability RandomDenseCompression
open scoped Topology Matrix Matrix.Norms.L2Operator

/-- The exact random principal DFT norm in dimension n+1. -/
@[expose] def sampleNorm (n : ℕ) (σ : ZMod (n + 1) → Bool) : ℝ :=
  principalNorm (fourierMatrix (n+1)) (selected σ)

theorem limit_of_upper
    (upper : ∀ ε : ℝ, 0<ε → Tendsto (fun n : ℕ =>
      prob (tenthLaw (n+1)) (fun σ => 3/5+ε < sampleNorm n σ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → Tendsto (fun n : ℕ =>
      prob (tenthLaw (n+1)) (fun σ => ε < |sampleNorm n σ-3/5|)) atTop (𝓝 0) := by
  intro ε hε
  have lower := lower_tail (b:=3/5-ε) (by linarith)
  have both := (upper ε hε).add lower
  refine squeeze_zero (fun n => prob_nonneg _ _) ?_ (by simpa using both)
  intro n
  let q := tenthLaw (n+1)
  let hi := fun σ => 3/5+ε < sampleNorm n σ
  let lo := fun σ => sampleNorm n σ ≤ 3/5-ε
  refine le_trans (show prob q (fun σ => ε < |sampleNorm n σ-3/5|) ≤
    prob q (fun σ => hi σ ∨ lo σ) from ?_) (prob_union q hi lo)
  apply prob_mono
  intro σ h
  rcases lt_abs.mp h with h | h
  · exact Or.inl (by dsimp [hi]; linarith)
  · exact Or.inr (by dsimp [lo]; linarith)

theorem limit_of_eventual_upper_tail
    (upper : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      prob (tenthLaw (n+1)) (fun σ => 3/5+ε < sampleNorm n σ) ≤ 1/((n:ℝ)+1)) :
    ∀ ε : ℝ, 0<ε → Tendsto (fun n : ℕ =>
      prob (tenthLaw (n+1)) (fun σ => ε < |sampleNorm n σ-3/5|)) atTop (𝓝 0) := by
  apply limit_of_upper
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall (fun n => prob_nonneg _ _)) (upper ε hε)

end FourierTenPercentLimit

end

end Papers.fourier_ten_percent
