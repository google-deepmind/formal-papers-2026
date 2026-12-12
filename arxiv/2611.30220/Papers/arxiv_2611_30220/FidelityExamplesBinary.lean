/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.BipartiteConditionalContinuity

/-! The binary Qiu comparison in Section 6.1. -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Fidelity

open Matrix Measurement Helstrom SpectralContinuity
open scoped MatrixOrder ComplexOrder

/-- For two signals the trace-norm bound equals the optimal error for all prior-weighted blocks. -/
theorem qiu_binary_exact {D : Type*} [Fintype D] [DecidableEq D] (A : Fin 2 → Matrix D D ℂ)
    (hA : ∀ i, (A i).PosSemidef) (ht : (∑ i, A i).trace = 1) :
    (1 - (CFC.abs (A 0 - A 1)).trace.re) / 2 = 1 - guessingProbability A := by
  rw [trace_abs_hermitian ((hA 0).isHermitian.sub (hA 1).isHermitian), binary_helstrom A hA ht]
  ring

end Papers.arxiv_2611_30220.Fidelity
