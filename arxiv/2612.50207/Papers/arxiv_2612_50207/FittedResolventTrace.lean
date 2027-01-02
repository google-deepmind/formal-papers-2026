/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ComplexPencilResolventBound

/-! # The normalized weighted resolvent trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207

/-- The normalized trace of the resolvent at `s + η i` times a real matrix weight.
For `η > 0`, its real part is the smoothed inverse statistic. -/
noncomputable def fittedWeightedResolventTrace {d : Type*} [Fintype d] [DecidableEq d]
    (n : ℕ) (H W : Matrix d d ℝ) (s η : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ((H.map Complex.ofReal - ((s : ℂ) + (η : ℂ)*Complex.I) • 1)⁻¹ *
    W.map Complex.ofReal).trace

end Papers.arxiv_2612_50207
