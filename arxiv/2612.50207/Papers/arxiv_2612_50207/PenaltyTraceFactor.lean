/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeDataWhitenedSample

/-! # Sensitivity of the whitened sample to the ridge penalty -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped Matrix.Norms.L2Operator

/-- With the observations fixed, two penalties above a common positive floor
give whitened samples at operator distance at most their difference divided by twice the floor. -/
theorem ridgeWhitenedSample_penalty_sub_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {ℓ x x' : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hx' : ℓ ≤ x') :
    ‖ridgeWhitenedSample X x - ridgeWhitenedSample X x'‖ ≤ |x-x'|/(2*ℓ) := by
  rw [ridgeWhitenedSample_eq, ridgeWhitenedSample_eq]
  simpa only [ridgeDataWhitening, div_eq_mul_inv, one_mul, mul_comm (2*ℓ)⁻¹] using
    ridgeDataFactor_penalty_sub_le ((Real.sqrt n)⁻¹ • X) hℓ hx hx'

end Papers.arxiv_2612_50207
